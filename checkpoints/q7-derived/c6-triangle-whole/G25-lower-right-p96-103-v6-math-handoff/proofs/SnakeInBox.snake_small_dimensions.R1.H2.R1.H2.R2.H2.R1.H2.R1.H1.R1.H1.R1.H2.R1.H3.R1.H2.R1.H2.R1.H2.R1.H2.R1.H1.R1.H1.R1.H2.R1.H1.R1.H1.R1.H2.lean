import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x44a92c690be4258f389ad3e164248f352dc1e307cf3d306054174f2c4454f3741150443c6a41890263e18f323b18f823b00d502b33e7cf9c0ac0f9b8f7e3af090c189061ce520618e518f223ad27482a28eb017a10f041c05882830d3433c0cd833509ec27608b8228089c15b0560154 else 0x5f50983263898258f498b260498a58ed6375a8d70b18956335a8169f9110409112165a5c2a4438ed835b0d695c00d655bc0d6164f092424856d424606395dd045011256fc10f56d95b490e2430909a41b90323e48f3e3b431ecc7c328cc7e470542f51dd12544ad12244d52da44913cd) else (if page < 3 then 0x7099c17704dc126e6dbb06e79b9c6b31ad96b25ac85509543552184f551554a614554e61518f1925244990fe3d68ef13e94fd2492911e3d48ee92e64bbd7c5627a48791c245d911a42a90824108fa23b945897395ced06e41e56b43d98f705914f6c590d89891164298f9e3b82c50b1d else (if page < 4 then 0x565d599858959c563159656621bd7e6df937e79f948631f997e921387e55f9a84c5f9d84d53b27c8d29a74b5d11743dd1f7479d0a748a0ae74320fe74720a07399ca972a1cc072fdca07341ccf7b21ca37cedcb87a95c2179cdf157c45f1079a5e7679ade6a7391aca6e81abe6e55c11 else 0x9422408ce62428cee36a891236c8de62058d8e32a87d2321864a30885b2144850e2dd847a2c783260cf8a61faf7eb9f617da22bc8aee31a7bde2907bd630074fdd3e8b35d3874ee2b08abdc0e5d8974f5d7d7615d81bc06efdbbe8969bbd8a6dae96ba1ae689a15d35745fbf546d51c))) else (if page < 8 then (if page < 6 then 0x21a885a21206ff1bec6f61bc06e11b706d41ae46ae1a8469219cc55c155854a14f852a14844fd13b04dd13304a8123845e54d2249569d95f654994a64e1935646191363e58cf630d8ab61658135ff97de5eb977c5add64652914464cfd20745a8f723744b2027a09931f7c636112c35f else (if page < 7 then 0x49d526d498524248d50f543b90e443190ae428103940c502d409d01d4024ffe3fc8fe33f60fc63c04ef03b70ed33b0ceb63a64bf22f9cbe32f40bc22edcb9e2e34b7f2db0b5b2d1ca122b00ab62ab0a9f2a30a7d29bca61294ca4628d4a2023d08eb23988d723248bf22d88a3223887f else 0x4ef897c25b932325ecf584b0c9763d552c11dc07661da8e173859217383875b1af0676199827c060017e0568157041c0e703724d2648d906638d8dd636183d60c182c60996cf5a616915a3568759ed627588961a584960857f54f553ad4e553794ce52e14b04e193814de93714d7927b)) else (if page < 9 then 0x808d6318dd602f80ba02d80b22a58c7631b8c65e867a09e4d898a2618981d7d8c0a2f48bc19b47d6a10d880a1d37bba0c07b861bf7bb60bf86220bb861de3179461c479261bc807a014802600878eddbd6ce9a6167d0fb062cce6a62655c727957e81f786f85ef8b072c310642c29060 else (if page < 10 then 0x300cc0261357875ee97042b2c8fb623d89661ed7e35e7169c00b18ef62c162a63ed8fc54ce22353096fd65424d393324cb932a4c8931e4c693164c4930e4c293064c092fda2a7601d7f7575d7c26c551e322cc7731ce286443919f3389d5b0bb0cde4c48ce0536919355320357965e67 else 0x65c20f48c8a19d7ea41e97384dee54d52fe659905860e582013c5d7e8aca1f7501db7a66d99637e3e119897e0ca5ac49af93419b93c55acd65c5d09057e0623289b516e05964647905746b460f6d5946b4595b6e93395090035b7f73d9b0a198c01f004c7414ad510540fcf0c54c13b6)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x691bd86a061f386aa1ea6fa9e648b781ce848e1fc7a1da127171aa26a85b82716e0877175c586e4e30b86d9f0b8cae1fb87f5e996a257ca7cc5be969cdbff7001ab76a2da9469f1a726d4a15a857615b86cd9616a39c49714a211884dbed6f9dbf56589aa089fe0938251b838109973 else (if page < 13 then 0xc7e19a88d61e36dfa1846bfa1cb687d9ac73e81a131e8af52554b094f0871f6fac5b31c2113f1f6871e05b4b030a6072f87e020f4c4d60b601146c0f880473384cdf375cdf00c501f207bc3194c3c32e0675461518d1a15d991a446943ee06d419c855c2c9072870b071c7250bb981f else 0x72744990858ed200c0214616120644791ff803d88d23f10413c3979e54c93b84add10758b0e85606d34d45a1cf708f601a158d96780cd7837e35a9e2f561f580c87057ad02f44c1418d8ac551d3c4c2a90750e2e1c8c1f525e0dd605207b33361eca4aba0c5295a1de87721e1074e1f9)) else (if page < 15 then 0x2bddd520dc429205c8e3103ac703642417131f44205d0984a51c805b5c80f0b2ffe0117e193255c61ecb04bda9f21f5ed515097412f50ba45d0d94e0e51f3d3b181bc01b41cb8085f88068e0207a260312fd156355191eb865cf6e64aa1d473c600e71355650661fd4559033755502a8 else (if page < 16 then 0x80a97ab0b8405d0dc0c8545b4c6937a83d10b09c6315ac3903d7cccc32e829537d8f1d4ec518615dc9475c85840611096b15d51383204c715d1095031d8f600a682ab464a1a90fa81a771917913990fad5e1944e18360405e381de57fd60060fc918600c95c07182eb0ba83091670696 else 0x2534f5c250ce2871a43822531bf419301cc1e40f3e0608bdb2378aaa60910ec24a0d3b378028e249924a0c59cb12eb01813f110ac7e70ef948151ea4a912a57139f893c781fc6a8c10323fc50f11e0bae2084a00201a0a2440d0c83c2171204c1caa802d928805a2c1548c10c4411929))) else (if page < 20 then (if page < 18 then 0x11281788afdfc13ed553871a1f8574c463c7b2547f321948662241198bee01915f9f670dbc1d182416eb3304c702e31187499187475cc3214624cca325d10c3f98cc832e549651cce6d31a01096fe547451edec65cccf3f1ddd9b24e2897431bc9590e2cf1832102da3260095265412e else (if page < 19 then 0x3ae132e6a74b6f21c51c461d8b8f51e5cf31f8988e72ed57946715fe4a99cf4444572e7eed848192513401e409773ca2fd51d927c618854131e49140b5d91d420227b1edc9205ec5504622dd0018b811852461da525548c4f4948e4f4d1f380d8ca132e036e5c383055ec031e66cc2d9 else 0x182805f80c1f2a73bd72f54657157a3e01b6125cf91468991335d1293c651200169cac74c9cab5d294d380d174b0b540786f454887c1d48973d557d69ddbd2807156f6a6948a5ee1c486d3d17773c132673f1bd34cd532752095900f49ecc3788de4015804c0458648452a20d4e39f8a)) else (if page < 21 then 0x558943950e12bb318cc8973f4c62321cc654cd201580293ae79749ba7ee03bb51211ec7dad56755a202731915665d51561714ded878f08a679945127c19f57804e0294cbcc8c7cb037a7c31fb54a5d7b75fd970c80907247ca5eb37ed93ac4e817b551517485189ed7336d1183dc4096 else (if page < 22 then 0x3c6df8b5289bce7cf143f7ef1cfb79e157880adcd47349cd331719333d2076f4525f2b80a201878c03420e202740554cbd17d837c3371505445134946091a7514dc980e4c4050ffe01d541950742852c43cad4fe0f9dccb32ecb1155f094e72dd7d732c553755e957b72d587550c4cb2 else 0x24dd6f3dcdd733969a54095146fe9cdb45c917126f110a0828fcb4cb5cca5ab9b5951e1b9f5ab55537331cf8737172273540004ccdcd15d948cb224df8c073d67f51a117f511d19934adfa07a9152479a1e8d)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x90f243c437e43c90f243c90f243c7e0a43c90f140d4b1a43c7e1643c453643c90f14c490f113990f00f3454587d7da08983a81f8740a52fa17bd43a45152eb5715e9e0d70f3d6c8d2f35105e5045191551429b0e7dc1ea04b9dec6017517d90f0000458d17c15742d316b54cf719c5ee else 0x90f243c90f243c90f243c90f032690f243c90f243c90f243c44fe43c90f243c90f243c90f243c90f243c1c7643c018643c90f243c90f243c90f243c90f243c501243c90f243c90f243c90f243c90f243c90f1b7b90f243c70a643c1a6243c90f06ff90f243c90f243c90f243c90f243c) else (if page < 3 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else (if page < 4 then 0x90f243c90f243c90f20b690f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f163d90f243c90f243c90f243c90f243c90f243c90f243c90f243c else 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c))) else (if page < 8 then (if page < 6 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else (if page < 7 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f13fb90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c)) else (if page < 9 then 0x90f243c90f243c90f243c90f243c90f243c669a43c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else (if page < 10 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else (if page < 13 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c)) else (if page < 15 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else (if page < 16 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c))) else (if page < 20 then (if page < 18 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c6c1e43c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else (if page < 19 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c)) else (if page < 21 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else (if page < 22 then 0x90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c else 0x243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c90f243c)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x8203f01d80be080fc0760379d84de7612f9d8466740ba01f00f0076032015006a740ba03d00f807803b01900aa6e12f9b8467f81dc07e0379b02d807c03801b80c804c016fc06e02700bf102080c4053c406202d008f102080c405b0406202d014f102080c405fc406202f014f101880bc05b0406202f016e202f01680a65e12d9784a65e11d9784665e1119684765a111da02d0158037b01780ac017ac07602d015eb01780b4057780b405600bec05e02d015ca423b29088e9014809c013b80bc04e007dc052027003e701780a404f780a404e007dc05e029013c742331d088db01d80740376c03a01b005c64223b806402e007de04f017803e780bc02200f9e011007801e7804401e00b9a02d00e8036680b402200d9a01d0088036d00e804401b3403a00d005cd008803401724052011004c900c80440134806402200992029004801e900c802400f48044012007,0xa7c0a4e0a200a0a09f409de097a0916090008ea08bc0858082b07fd07cf07a107730745071706e906bb068e06780662064c06360620060a05f405c60599056b053d051004e304cd04b70489045c042f040103d403a70391037b034d031f030902dc02ae02800252022401f601c8019a016d013f011100e300b50088005a002d0000) else (0x2040f206102cf902c8124033e40c205900ce102c8124033e40c2059024f902c815c033640ae04900ce102c815c033840b2057024f10308144093c40c2051026f1030814409f4409e049008f1028813c093c40a204f026e1028813c09b4f0a0d380dc05e028013c09404600767817c09e00fcf02f813c0979e05f028813e9a141a684476813408a00dba04d02280376817409a045a204d0228036e814409a0459a04b0228036d813c09a04bd20490228026c812408a009d205902481164811c08a0099e049023801eb813c092047c502a811400b8a04d0228017140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c0082800c0040010407803801800830408203f018e0810407e03d8103f810407ffc07e037017ff01f80ec05ff80ec06e02ffe04101f80bff810407e0378203f01b80bff810407e03b,0xb920b630b350b070ad90aab0a7d0a4f0a2109f309c509970969093b090d08df08b1089b0837080807d907aa0794077e0750072206f406c60698066a063c060e05e005b205840556052804f904ca049b046c043d040e03f803e203cc03b603a0038a0374035e02fa0296023201ce019f01700141011300e500b8008a005c002e0000)) else (if page < 3 then (0x33c15e09f047e782bc12208fcf04f824411f5e09f048823e8413a091046e682b413a08dcd04e824411b5a09d0488236c4152091044e482a4132089c904c8244113520990488226040e2061020c081e40c20418103c81c4083020790388186040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f2071bf85c6fe141bf84eefe119bf8447f81ec0b603bfe07b03580eef2171bc8506f2119bc8447f81dc0ae037fe07903b80dff81e40ee057fe07903b819ee2161b8853ee2149b88506e212fb884b6e2129b88476e2111fe07103780bf881bc0ce04fe206f035813f881b409a02de206d03580b7881b40d604de206902480a7c81c40d2029f20710348127881a40ce029e20690338127c81c40d2067b08506c212fb08476c2111c205d0268077081740b601d,0x9860957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c05660550053a0524050e04e004b2049c04860470045a042c03fe03d003a2038c03760360034a0334031e030802f202dc02ae02800252022401f601c8019a016c013e011000e200b4009e00880072005c002e0000) else (if page < 4 then (0x4041820b1020c041820b9020c041820b9058c041820bf020e082fc142041c105f82c4083820bf05c8106020c105f82e7fc17e0b704fdf82dc15e09fff05f82ec13f7e0bb057827ffc17e0bb05bdf82ec16e09fff06082fc13ffe0c105f82bf0417e0af04fe082fc16e09fc105f82dc15f820bf05d827f0417e0bb057fd02f81780bb05902a8075f60bf05d826fd817c0b7059029812c036f106082c4123e20b10548247041620a9048f882c415a091c105882b4123620ad0548247041620af048f882c415e0a9b105782a4123e20b105782b6c415e0ad048d882bc15a0a9e10608284123c20a104c824704142099048f0828413a091c105082741234209d04c82478414209f048e0828413e091e1050827c1334209f04c82478414209f04ed0827c13a091a104f82741337e09f04d823efc14209f04bdf828413e09bdb04f82741377609f04e826e8413e09904beb82dc13e097d704f826412f6e09f04c825f041620a1048d88284122089b1050824411b4209104682268412208f046d0827c12208f,0xc130be30bb30b830b530b240af50ac60a960a670a380a0909da09ab097c094d091e08ef08c008910862083307dd07ae0758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1120098083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1fa0c18083fc1fa0f18083fc1fa0f9fd07d83b417bfa0fb07a83b6020fd07d8377fc1fa0fb05dff83f41f60dbf907b835c16ffe0f907b835fc41de0e9058ff83bc19e0aff1077833c15ffe0f1077833ff41e20ed056fe83c41da0cdf90748324153f20f107482a7e41e20e9064ff837c19e09fe106f833c13ffa0dd0668277f41c20dd04efe83841ba0cdfd06e836c19bfa0e106e836fe41b20c904cfc83841b20c9d906b8324133f20e106c835fc41a20cf048f0834419e091f1070834419fa20cf06482474419e0cd048f8834419e0cde1068833c19bdc0de068033c1940c604777837c19e04fcf065823c09fde0cf065813fbc1a20cf027ef834419e04fed066831411bba0cd06282374419a0c5046f6834419a0c5cd065831411bb60cf066832fa41920c5044ec832418a089c90638314113ae0cf064831f5419a0c5022ea832418a04580030417c0bc05c02c0141820be05e02e01600a00204001820bc05c02c0140040,0xc4d0c380c080bd80ba80b780b480b180ae80ab80a890a5a0a2a09fb09cc099d096e093f091008e108b208830854082507f607c707980769073a070b06dc06ad067e064f062005f105c2059305640535050604d704a80479042303f403c5039603670338030902da02ab027c024d021e01ef01c0019101620133010400ad00570000)))) else (if page < 8 then (if page < 6 then (0x2b81460980170062b01460980160062a01460980140063f814607e009fc028c0f0013f005181c0027c00a3030004f3014604c009e4028c090013c005181000275c0a3017004eb014602c009d4028c050013a304f00780274609800c004ff814609003f0043e014609003c0043c01460900380043801460900300043301460900260043201460900240042e814609001d0042b81460900170042b01460900160042a014609001400428c13c09000f00428c13809000e00428c12001300867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f481a7840c3be05fdd02eec8167540aba2051cd026e48126fc07f7a03db901cd880c6bc05f52029a3011ce80766c037320199700bc880463c01f1a00d,0x91208d6089a085e082f080007d107a207730744071506e606b706880659062a05ee05b20576053a04fe04c20486044a040e03d20396035a032b02e202cc02b602a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 7 then (0x1f00b605181e006de00b605181c006dc00b6051818006d900b6051812006d800b6051810006d5c0a303980bbc015c0a303800bb8015c0a303000bb3015c0a302600bb0015c0a302000bae815c0a301d00bbf81580a303f00b3e01580a303c00b2b01460730167802b01460700167002b01460600166602b014604c0166402b01460480166002b01460400165d02b014603a0165b02b01460360165702b014602e0167c02a01460780147002a01460600146602a014604c0146402a01460480146002a01460400145d02a014603a0145702a014602e0147f028c13c07e00f7c028c13c07800f5182780e601ee005182780c001ece051827809c01ecc051827809801ec0051827808001eba051827807401eb6051827806c01eae051827805c01eac051827805801ea8051827805001eac054027005802800e7f028c13807e00e7c028c13807800e78028c13807000e70028c13806000e66028c13804c00e64028c13804800e60028c13804000e5d028c13803a00e5b028c13803600e57028c13802e00e56028c13802c00e54028c13802800e7f028c13007e00c7c028c13007800c5182600e6018e005182600c0018ce051826009c018cc0518260098018c80518260090018c00518260080018ba0518260074018b6051826006c018,0xed90e9d0e610e250de90dad0d7e0d420d060cca0c8e0c520c160bda0bab0b6f0b330af70abb0a7f0a430a0709cb098f0953091708db089f0863082707eb07af07800744070806cc06900654061805dc05a00564051b04df04a30467042b03ef03b30377033b02ff02c30287024b020f01d301a40168012c00f000b40078003c0000) else (0x4101e80efc80e4033c80a4033e40820398203900cc101c80a7c80e406fc80dc033c80dc05304072037ea0159402bc80579012e6025ec06e033b4052025e806402b9804f6013b804eb006802e3805c00f3805c00f3802400f7004801e2809400b1401a0058a009002eec36cff03e014607e03c7f028c0fc073fe078028c0fc070f8078028c0f0070f005181cc0e1fc0e005181f80c1f00e005181e00c1c00a30398183c01c00a30380183c019c0a3038013bf81980a303f0133e01980a303c0133301460730267803301460700267003301460600267f032014607e0247c032014607802478032014607002470032014606002467032014604e02466032014604c0247f030014607e0207c030014607802060028c0e6040f0060028c0e0040e0060028c0c0040cc060028c098040c8060028c090040fe05d028c0fc03af805d028c0f003af005d028c0e003ae005d028c0c003acc05d028c09803afe05b028c0fc036,0xb0f0aee0acd0aad0a8c0a6b0a4a0a290a0909e909c809b409a1098e097b096809480928090908f608e408d208b20891087108510832081107f007cf07b7077b074c071006d406a50669062d05fe05c20586054a050e04df04a30467042b03ef03b30377033b02ff02c302870258021c01e001a40168012c00f000b40078003c0000))) else (if page < 9 then (0xd506282f01700a3e28134093fa0f907af9828fac147ce0a3e5051fd836c197f60df06dfd83741b7be0dd06dfb835c12fae0c704bea831412bea0d5062ee835418bb20d5062f903681ac0d40496d835f6c1abae0d5e406a03301900c50427e82f413bfa0bd056fe830417bfa0bd05dfc82e4133f20b9054dc82a4133f20c105ce082e4133820b9054fc82e416f720b7054e082e416fe80bc05c02c8148094f504afa82e6e412b7a0b9b3051d5828e9c1474a0a39d04c82568c1274608ba3043d18217681ac057ec0da06bee067013f7034819f6819408b740b601bf605d02df702b805f9804ed815fd0168076080f403b0407a02df407601df407602d,0x7e007a40781075f074a07350720070b06e906c706a506830661063f061d05fb05d905b7057b05660551053c04f304d104af048d046b04490427040503e303c1039f037d035b033902f002db02c602b1029c02870272025d02480226021101fc01e701d201b10190016f014e012d010c00eb00ca00b600a200820061004000200000) else (if page < 10 then (0xba45a904f007ae8169c13c01ee046ed07001836d1abc1ac0d402b01536c1b0c1ac056d60687067013ad415fc13801cb5057f04c0063a01c541d40e6035019b961c5c1cc066e2c6ed0720193811b641b405adb06af06a0153581a1c19804cb0009204502181080120050018009d58e820f003875639683a80d5a20cba0c802476a3a083c80e5d5c1e4072e28338081c506703038a04e02071418004eed60fe03f70236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8dd02d4da82c0da62bff303581900c70437c83c81c20da06c824bf41e40e106e8358125fe0f206f835013e092ff079037c1a80cf0494e80f403e01e00ec05401a80030417c0bc05b828008140060020008203e0180082800c004001040780380178083881b80d806102f01600a004101680838a0cd064dc0100071034013c092030017dc00f207103701a00c205001858010006102f01700a0020f206f835019e09f0494001840b805802800f004001d00a0032c006102f01700b00500105e00f207603a01c40b0038b001e40e206102f01600a0020f0060022810c0840380102e008003881b80d804f02680c3e01820a303c0107a01c5c147bc0be050027c134096d605b028c130097,0xe500e1e0dec0dba0d6e0d3c0d0a0cd80ca60c5a0c280bf60bc40b920b600aed0abb0a890a570a250a0009dd09ba09970974094f0937091f090708ef08d708bf08a7088f0877085f0847082f081707ff07c3077a073106e8069f064805f1059a053604ba0497043303cf0378032f02b2025b020401a0014a00e600aa0085003c0000) else (0x56027012008d0450213c01da0ea07203301590007e83e81d80dc8003e41d00d506282e3fc1c20dc06c030413f1803a81600400190044001e20e106e036014009196013407803001680a8049e20c805b828c10206002401078a0b701bd7e049022810c084b801c40d6068028013c06002d8003fc1f20f207703a81c20de06d03501a00cd05d02480fc060e284001fc0fd07c83c41c20c905b02400f00700305b024006c010ff07903841be0d40497e83e41e20ee074033c19b0007e83e81e80cd06282f38a0bb01dfa837014009d0467e83d41980c80628213201500980448218109e20cf05f02bc1540a604fc001fa0f4078837015b0007083781aa0d0062c001e20ee0760340153c50328136740ba01f00ec07202a00d702358f883901a80d106783141092e03700f806e03001780a8053c80d40660314152091044e6027012008d04502133c17c0b705782a81520919700f806e03001780a801c007cf05f02c015e0aa05350018007102080f80780380106482c01400910470232f01600ad0550290119900c105c822410c084ed610106081f00f17004001c40dc04f02680c005be00e806002e015c0ac0548298148030b802000e206e0358134060011dc05e02741320910465f810007f03981b807dd58e2e0ea07301c40de02fc104e826813208cdd86af80030417c0bc05c0244081c80e206d03300b40440120050018009fa0cd056828c1199a0c1056828c123d40da066032c1158103901680ac05400956404401200500180090d01100480140060025040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403a,0x131712ce1285124811fe11b5116b111410bd105a10370ff80f940ec80e230df40dab0d550cfe0cdb0c9f0c560c0d0bb70b6d0b230ad90ab60a5f0a4709f1098d093708ee0898083407eb0787073e06f506ac066d0609058c052804df0495043c040003e80391031502d9029d0261021701cd0183012c00fa00c80096006400320000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x8801400600200088030011da0cd06282c01400910475b82bc1520a40488222000fd07d03d01d80bb8003e41ec0f406482e2000fd07a03b01b80bbe105f027c1340960477b03781b00d7063025a000e106f03701b00d08c016004001900b0023f81de0ea073033815d0007e83d01d80dc05e70030014209e04e02633815c09e047822810de00c005882b8150090e805c02a414c0a40447402c01520a60520223b01600ad0550290119e00c005882b0150090f006002c415c0ac0547803001620ae0560243001620ae05602a0121d80dc068033419408c8003e41ec0f40740362000f907b03d01b00b8fa06f03701b60ca04d4001fe0fa07b03b81bdfa0fa07a03b01b80bc8003f41f40f406e02f3e01b20d606a0320131700a004c8258128088bc02000f20760340163801ba0da06a0330139bc0be04f826812c08ed0058024411c08c0445f02c015e0aa053023bb81600af055029811dd00d8068032418c088d805c026412c0940446c02e014009904b0223401600a00488238111a00a00488238118088d0058028012208e0464001e20ec07403401610007883b81d80d00584001e20ee07403401610007c83d01d00d805c6402601200890430213601700a004c8250111800a104f0270130090e0060028413c09c0484001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023b7814009f04d025811dbc0be050027c13408ec805402401120860425c02c01520a60520223e01e00e90730390191e00e907303901900a8f807483981c80c80547602f015a0aa0520233b01780b005682a8149980ac04e0234114084,0x126c121511bf1176112c10e21098104f10060fbc0f720f290edf0e960e4d0e040dbb0d720d290ce00c970c4e0c050bbc0b720b280adf0a950a4c0a0209b90970092608dd0894084b080207b90770072706de0695064c060305b9056f052504db04920449040003b7036d032302da0291024801ff01b6016d012400db009200490000) else (if page < 13 then (0x9600ec05e02d0148033fc1fa0f907402dff41f20e806c0307fc1fa0f906682efb01780ad0518233f81f00f707302db6817409c04d822bf81f60ea06d02eb5816c09804b821b5013809804a8213c419e0af0518247000a004101f00f007003001000440180088003f81e80dc05e02080f80780380180082c008003881840bc04d0100076c0080030817809e0490100066740ba03f816c07c03b0190076fc07f03b01b80b604f01f00ee30069024811407002000c8053781b40a3050027c1380960474b008202d015009003a0118c012407002000c80580297003881a00c204f02080bef008003c81d00ae03800bc600c205701b80800320148c00dc04001900a004400f2c02680ec05e02d01480763805c01e008003a014005c700f605b01e008003a0148003f41e80f106e03341794803401600a00490230022f008003c81d80e805801c5600f006002c81580a8048bf02000fe07a03b01b80bd7e04001fc0f407603700fa5c06e01f00c005e02600743009802c00e0034014004b002000c205e02c01400416004001840b805802800825006801c00c00520260124b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc02000f207403401600714c03601700a004d025003220050010004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d7003881b80d806802800c2e008003881b80d80680285c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20050018008002200e00444006002000880380180088003f41e20ee06783341611002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c02e00f004001d00d00523805c01e008003a01400660010207e03e01e00e0060,0x1558150e14d21496145a141e13e213a6136a132e12f212b6122c11a2113e10da107610120fae0f4b0ef40e9d0e460def0d980d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x38419e0be04f8258123620ad051827805001e0087c828c0320110050026e883e414608802400a28c13801c00500180096001460190090044014009fe0780300146081030f8030015c0a805180c7001500a303880c405f5c0ac054028c0e2031f807802e01600a9051eae0e28196c082600317e015802cbf00a80146c206a01532e030008197017403ac680b601b63405700bb4303200917e81580a801600a38b03901c006403065e06002e808003aeac71705181fc0de02ffd06682b4146091bf00a80518240032009fe07802f81600af051d800518240021550114086042703051f0235781680ac054fd06d82f81760a304ffc03201700a90518223c01500a304f01e40d201efe07e83e81f00f407003701800bce806ed051eec009fa030414609d04cc7007802000e806803200cbc02000f207602a81140713605b01d807c03801b80c800f0007e83841bc0d80678336000c105f02c014004096013407802f01680a80534101d80c005a02000e802e30079030810403a0190044b809e03e01800bc0540268e013407802000e80680292801b80c005a0290130022f007f03c81c409203700cca009203801800a404c02497811804c016007002000f7103b01780b0057023005ac007f03881840b004f0104001c20d0062828c13e099fe07c02f81700b705180da000f907a03601920a9ba457f05b027006c01cfd07a03c41c20cd05dc001fa0fa06a83141770007f83f41e80cd05dc600b004100e8064011fe0fd07a03841b60bc,0x113e10f5109f1056100a0fc10f680f1f0ed60e8d0e440dfb0dd60db10d8c0d670d420d1d0cf80cd30cae0c890c4a0c0b0bcc0b800b440af80aaf0a7d0a4b0a3309f409ab0962090c089c0877085f082307cc0775071106ba0670061905c2056b051404bd0466040f03b80361030a02b3025c020601bc0170012700dd009300490000))) else (if page < 15 then (0xb002000fe06102d816004001df907903681b209904944009e04901800800320110074400a004f01800b4040011005c4009e049018008002200797013c07c03b01800bc05a026880140060020008803800bc08d5e013e046af039c400a004f01800a4040011003d0018007f02080f007003001057028c09e011007ff028c0e206f027f003301900a30304001fe0f907703501800a302000ffab1c5cb0012e05181fc09e03e01800bc0520120070013811abc0fe05f02a013f301900a805180a3301900a304f007be41e20b0054828fc419e0b0057828c13fe20a304c0220082039e046af030817c0a804ff907883841a00a304f8266c0028c056012006801bc41700a90518223f817c0b8051827c0fc03600c7883241520a304cd182400ca010ae05181c40de04fa304f019403d4609e026012003dd58e2e0a303881bc09fd041fc0a303f756376960025c0ae05181c40dc03b01b80c005e0120077f82ec14609f04ed4028c098048014580088028c0a004f0180080024011004580051813c024011007801357846014605a01c00800320140047f83e417c0b7051ff833c15e0a304fc4009e0300100044018008f605f02e016e0a3f405e02e014609c04c710147f00f0070028c13c08100f7c03c01c00a30408107e01e00a30408184083e00ac054028c082031ff07e83e41b00b7e800a303881a80d2029e820f805181e3fc1fa0f907b037817c0bbe805b82a4146091f807802dc1600a9051c001c20de06c034018009e04c0243f81f00e00518204083e00c004001d00d005002200e0060023f41c20de06c0340141fc0f0070028c102041d5c0fd051807402200df8078028c10207f020d601b809e03e01e00ec06002f016808003a00b,0x13bc1358130f12ab124711f0118c1135111010eb108710230fe70fab0f6f0efe0e4a0dfe0dc20d860d4a0d010cb80c6c0c160bca0b8e0b2b0aef0ac00a840a550a1909cd099b08e708ab086f07ef0796072306e706ab0654061805cf05b90563051a04d10488044c040003ce0378033c02f30282023901be0175012c00e000970000) else (if page < 16 then (0x1c20d4068833c147f00a303c01573c18008003f81e80a004f02080f807003001000440192e05701c80dc06401f00dc06002f016804801c004c004801600a004902080f806002000c804401dfc0f006001fc0e206b02f014008203e01800830010007103701b00a004101f00f0070030f207103601840a004101f00f00520209782000e206e024811407003001480930010006e02080f806002f013008001d4007803001000740340140088038019a80cf06082f813e09604902463805b026808003a01a00a00465c06e02080f805e02a008803ae008003881b80a004902080a6c008003f81840b004f0248083f81d80e206102c013c07c0209600ec06002d01200440172c03881ac0760300168093701b007603701780b4053b60be05e02ec1640aa01d5c010007103701b0092045018460220049022810406002d0100074032011f005402000e206e024811408203e01e00c005202000ceec03f817c0a804f8003e41e40e106683041600a004f02741240910304001f20f2070833c19a0a004901825007102480e006002d01480667812408a03801800b405202000e80640238d01fe0f9051810407e02fc004001c40dc06c027813408203e018008300100071037013c09a04101c00c005a020eac71707503980e206f027e002000c205e027812408203e01e00800338008003881a009e04902080f806002f0105c01e008003881b80c204902080a63803b016808003a019005cb0076030016809003a00bb802000e206e0338184092030fd07c83a01c20c905c4b80e206e01f00dc05e0290075001c00c004001900b005002200e0044001f20f207083341700990490247811a1c19c07f02f81531a02b8150037013e3405702b007602bdb46af070836413205602a5f810007f033815c09e03eb802000e206e0338124060011cd05e02c015a0aa05270235781fc0c205f02a4600ae04901b8080032008d6065d0e28130091ab838a04c02470235783b01ac0d40678334118060c003f81c40dc050024811408203001000740337e04001fc0e606e02f58010007f030815c0a002000cc6007002000c804c0111c030813407802000e80500190006102f014009a03c010007402800ca081b00b804101780b404001d0066001fc0c204f0248104060019008cd816c03e01c00dc04c013,0x1a491a0d19de192d188817f1175a16d0165415d6155914dd147a141613b2134e12ea1288123111da1185112f10cb10400f8f0f500eab0e3a0dd60d4d0cf40c6a0be00b870afd0a730a0209ab095408f008a7084307c70756070a06cb068c063305dc0578052f04e3048c044d041b03a8031102c70263021901b5013800c700570000) else (0x10007903081780a004901480800338007903881b80a004101f00f00535008003c812406002901200800337f04001e40ec07101c00c00520268003e41e40e1066827c12409188013c092041014808002200e8003c81c40920300148080033e40d406782f814009f04d023be01e00ea06402d01580a8012c002080f806001d00c80580113605b0104076037013005ae0080038819c0a002f014ca006e0300148090032007aaa0f2078027812407000f5d22aa83c01300920380062e915541e009c04901c00395541e40f007002480e0060c6c55507802b812407001758010006102a814003a019aaa0fe06402480fc0480114a009203701800bc0520248e00ec04001d00a00440171c04e01840b603b00e80671b15541980b6049013006d2c036010405e02d0120033f419a0a004e826812355419009e049012003d1802b8124040019003d5505702b012402e01655506002b81240400177c835c19e0c905b827efd169c1e00a803800a3c01800ac054028c0635c0ac054028c082031be05b828c13e09901b7f82dc14609f04c80dbe41600a90518260121f20d705f02dc14609f9401a006e02f01680a65003701780b4052008f906482a414c0a40444b006002d015007400b1c02e010403a01a00ce5e0600240080010ba4098048006002169c19009e024007aaa827813001e00c5d204f027003c01cba409c04c00700319a0bb05782b41535541fc0ae03f00baaa833015c04c01755507f02a00fc028a304801c40a204fb000a300d803400d600a90518264123fa0f105682a4147aa0c105e028c0f1fa0f105802b4147fa0fa078838419b980c8060028c0815c0a301700175415c0a30177c0354146078,0x135112e1127112011190112c10c8106510020fa00f3d0ee60e8f0e380ddf0d860d2d0cd40c7b0c240bcb0b740b1d0ac60a6d0a1609cd0981093708eb089f0856080a07c10778072f06e6069d0654060a05c00577052d04e304a40465042603e703a80369032d02ee02af0270023401f501b9017d0141010500c9008d005e002f0000)))) else (if page < 20 then (if page < 18 then (0x714180051007c600b003801000640280078003f41f40ec0708337fc1fa0c105f02e01600a0cb80ba05702b0057900a304f824411e04c020fc83c81c20cd060827c124091fd07d83e41e00e006a03201820a8051827ff41e20e8066830412360025e0a3045021807803801b80c005e02d014809804001d00c804b0416e0a304f82671a02b814609f04c810407f7104001e40d005802080f8060020c6810006082f01600ae050010407f3e091047819757071400bac0cba1c506ae782f81600af051c600b00490208074032011ff07e83e41c20db04ee002400b004f024810407c030010006402200ec002c010407c0300100074032008e284001f20f006a82e01510007f83e41dc0de06783341900be051823809dc08d5e1600a7033810006e030815009e0490228082000e206e028013408203e01c00c005a0208003fc1f20f2077035019e0af051824807401eeac6ed0b8028c100071036018409e04501879039016c0ae05181c40de06401b79039019c0ae05181c40de0648003fc1f20f2077035019e0bb057824a5806c01e00c005a0290065c0100071037019408a030b002000c205e02a81140417f04001c40dc06102f012408a0300106af0b803f8100071036014008a030017ff02d815c0ac03f010407e02cb002000c20550280114041c08d5e17e0b002000fe06e03081500a004902280f80418d016c0ae02080fff819c0b605701f809c04101fe3405b02b8150027f004001c40dc061024810407c03c01480825004501c00c0052026002ec835c17c0a004f823bf81c00b6057018008203fc6c0b605701fc08203f8003f81f20e1066032018a0b8050027c133abc1fc071037819009f4105b01fc0e206701f00e006e030014d040d004901c00c005202000c805a000f907803901980c806282e0150084e283e41e40d405f02f01760b705702b013e09204500eb0010006102f013c09204101e00bc0337408003d010407603701800bc05a020e046af0b002000c205e0280134040019a082000e206e0248114060020008803bf81a009e03b01c00dc06002f01680a7000fe07103381780a004101f00c004180090028010407c03c014806402200ca082000e206e030817809a0450180083901900b405602a00b005002500900138817009a03c01680a404001d00d58008e028c05a02000e804801a006,0x1aa31a731a1c19d2197c193d18e7188417fa17b116d6169a164115d0155d152e150914d7149b144413fb136412f4129d1205115e10d4103c0faf0f3f0edc0e5e0e070db00d590cdb0c5b0bf80ba10aed0aae0a4b0a0c0982092b08e2088c084007b5076906eb067a05fc054a04cd045003d0035202d6025901dc015e00e200730000) else (if page < 19 then (0x1fc0ae054028c08203f0146602c01520a304c0104073e00c805802a4146088f0056028c13c041018807bc01580a304c0104062018f006402b014604802080c75783041600af05181c40de064fe07803781460a004701c008203f00f634051827c13207f02080ffe01e00c1054828c1237c0b8051827006c01e00e00632e828c0d4066db066830413e09d048f803841b40cd060828c14009f04c0244083ab838a17004001c40dc06c02780c35414604c02463405f028c13e09901b7c83a01520a3048dc01c00a304001c40dc06c02780c005fc00a303f817c09ffe0f9070834019e0a30504001f20e106a033c1460a0030740097028c09e03e01800bc052012f9078028c0e004101f80bec0028c09e02f009003c00960025c0a3037013c07c03001780a8024004e806082a4146091d5c1c506af8030415c0a3038010407ffc0f805f02e014607e01b6af05181a80cc064a304801a80cc06400850018004101f00f006e0300104600c2049014808003a0199e04901e00c004001d00d006402200ced60ec06e03040f8078c6c5d10b802ec10007103701ac0a004902280c005dac0cba1c506603231a02d815c0a804001fc0f205e027805a000c205e028013405a01d00ceae0e28156000c105e02a41400910206b032e87140cbfa0f105e02b41540a4048eb032e87140a204f008eb032e871400bbe0b6057010407ffe0fd07a03701820bbc6c5f905b02b808203fde05d02d815c04101fe082e816c0ae02080fc0779781740b6057010407f8d816c0ae02080fc0778d015c0ac02080c72418a0b805802a414c0a4c004001fc0ec06e02f010407c03c01c00830010007f03c81d80dc06802f010407c0208801c40a0029010006402200ed6065d0e281840a204f8e017004001d00d003358197438a055dc03e01e00dc05e02d01500a40190007e83b01c80cc0640314178084880140082030014806402200c,0x15b5155f150914c0146a141413be135812db1282123911d611a4115b10d1105e102f0fe30fa70f290eed0e970e330dc00d6a0d110c840c480c230bcd0b770b380aef0a8b0a3409b8096c08c50886080607a3077e072706f5069f0653062105e5059c0550050704b10465041903da038402fa0270020c01c00176014400d500640000) else (0x1d58e825f805180c405e011d5e580097028c0dc06401f00ec06002f0090038009f80a3c105f02ec14609e04e7f833c15e0a90518247f81c00a302f813e000f9070828c140040f005182400a204f8003fc1f20f407803801a80c805c02a0146098ff06783041600af051ff83c419e0cc064028c0c1fe0cf06082bc146091f006403041460790348120021c00c805181e40b2019b002000c205c02c013c041800a304c810007e03b017ca009203701800bc05a029c005182640fe04001f80d805f5c07f03901b80c804901b80bc05a0290090038009e20a90518264123fe0f1076033c182091c1054828c132091f0057028c0de04ffe05182440de040e280a3e2a0fe078028c0de04fb00110051814009e030016808002401100657028c12004f017804801e004d006682c013e09d048823bf81740ae051810407ff40bc05d828c1357e41fe0f9057028c08203ff907882a4146091f807883501900c105c828c122041f106803041400910460223c41a80cd060828c13a0910477f83c41820af051ea034019e0ca06403041460a004f827011c041d706482e014009f04c8223f81740b6051810407f9741b60a302b6a82e01500a30500264128090f106a03041600a304f824411c08ccb814105d02b81580a303d01b808203e01e00c3c41920b0054828c1237e01600a30488104073e20d4068828c1230007883b81a80d0058028c1400910475d107882c014604101cdf8078830414609102080e6e815c0a304f010407fb60c105f02ec146041b605702b014608002080f006002c014808001d0007883841a80a304f82675784a014606a02480e006002f01480935707142500b602600c005e029012580088028c0a004901800b4040012008803800960025c0a3037013c07c03001780a402400a0025181a80cc005b0012e096028c0dc04f01f00f006002f01680a8048012cba0a3037813c05ffe0f907883b81bc0d705f7f83b81a00cf05f02ec16e0a304f8244075fe0d705f02dc14609f,0x16bd166415bd15a8155f151614da1490145413bc1373131d12d41271122811d1117b112410c1101d0fe10f980f5c0f200ee40ecc0e800df30d900d3a0cf10cb50c5c0c200bb00b5a0af70abb0a2409ce0985095308f0088007e6079d075107150697064b05f205a9056004c9047203f2037f02e5024b021c0168012900d300490000))) else (if page < 21 then (0x3c01c00c105602a0146081020ff830414609102080f7041740a3048810407b97427413605d02d814606f01f00f007603801bc001840bc04d022810407c03001680a4041820bb05882a014609104001c00bc04101f00c0041c80d406603141820a905302901236009602000c205e026811407803001680a4041920c105d828c122071030817808203e0180082fc05001820a304881c40c204101f00c0052020b6054028c0820398003e81e80f005e02b0147820ad054828ffc1820bb05180eaf81700b7051825a740b605702b014607a01f00f007601acba0e106f03401820a30507f03c016c0ae054028c13807901f007001d9742fc0a303f81e40bc04f02080fb1a03c415c0a302080c6000fe07c03c41c20d4064030014609efe07c03c0146081020f4107c03c0146081020c001f00f1077035019e0c8051fc030014607802080f806002f01480837683e01c00a30408106000e1067828c14004ff907803201780a80518264102041f006603001780ae05682a014609c0484001fe0f906d03501460998003e41c20d406782b814609e04c8257c01c00a304c0204082018f907b03781ae0cf064825bf81e00a30480204082010be05e02ec14609a8003f41e80f106682f013b0007c83241520a38003e41c20dc06a033c1920a38003e41e20b80518260082039a003e41e00c005e028c13c09c040810407c0300104001e80f105e02b414609c88014008202d010007402200efd07d03781b60cf066826be41c20c00518283fc1f20b7051825806d9741ac0a302b78033014609c03801840bbe00cc05181840a204ffe07c83c419a0bc05d028e000c205e02e014007802000e80680297c0bc05d828c13c09cf405c028c13a099ff07083001460a0ff05f02f01760a301d65c07f828c13403add81c502d015b2e85f814608003f81e40bc04f01f65d05181fc0de04fcba17e05182000fe079037017807d0007083781a00cf066828c1339742c00f805182000c205e0278082f01500a3048810406202fe586ed05181c40d2029d5e580051819005e02d015809c024004,0x17ae174b170216b9161f159514f1148113e9135212b8127c122511f611ba117e110010a7101d0faa0f5e0ee00e970e4b0de70d6a0d1e0cd40c640be70b900b120abc0a660a1009d4097d094008dc087807d3077c071806c20686063d060b05b5056c051604990450041403d8038f0350031e02ab026c01f90195012200cc00800000) else (if page < 22 then (0x6e026811407c03b01b80bc05a029fe07c030416e0a304fe3405b02b80fe03fed06082c41460a004c025c12208ec105d828c13e09dba051827008203de106c035019e0a30507083601aa0cf0518247681b20a304be803341900a3050027c13a0980488107841be0cf051f883bc1800bf05d02d814609f048e082f815e0a304f8247c415e0a304f82468c03ffc0f0070028c102079b802000f20710370140060029e0051827013006000aff02b814606f02780be000f407803801a80cc05e02b014609c8003fc1f00f106a033c1900a38003d019a0ad051fc8304146094bf00a3018804401b4e088030014605e02000c00400110074401800a302000c0040011006802f001720a30200044012007b003fc1f40c005f028c0f206102f0168080020c0058028c0800310148046200c0051810006002000e804401dc08d5e16004001ec0ee06102f01500a0020ff07c83c41800b00518244081fe0f906002c014609102000c405ffe0c005f028c08003ab803001460a003c81c4080030cba17005182000f207103701400619742fc0a303f81e40e205e02780fbf419a0a004e8250123974b0012e05181b809e03e01800bc0520120074b81e20c0058828c12204001f003b2e828c10007f03881b80bc05001f00c005e00e8083f81820b7058828fe41820b00518244081c20c10518244081fe0c1057028c07402ecba17e05182000fe071037017807c03b01be5d0b8028c100071037014009e03001680a6000c105e02c01320910207002b014607903881b809e03e01b80c005e0290074001f40f407803041760a304f02472e83e014607f03c81b80c205e02780f8041c00d7066028c0ba04c00ef883501900c105c828c122041fe07a83801820a3034012408203e01e00e006002000cf883341820a304f0274123c00c805182600f206102cf802b01500a304001840a204902080f8078020e8060828c0c20590248107c01900c105d028c13c09d0488107c01980c8060828c13a091020f803041520a304e0247f815c0a303881bc0c9c00c105182440c004101ef803801980c105602a014606002080f8078020,0x182717b8176f173016c01684164815ff15b61587150a14db146b142213e613d11388132412db1292121411b0117311441105108710160fc00f280ed20e610dd40d710d010cb80c540be10b6e0b250a8b0a1a0980093608ed08b1086807db074e06f7065305e2055504ff049c03eb0395033f02a8025201e2017f013600ed00970000) else (0xbf40fe078038019c0c905d02d815c0ac054028c13e091040013408203c018008003a00ef0064828c140099048823bfc1f00f0064828c140091f807803b01a80c105b828c14009f048fc03c01920a30500244099e00c90518280122040f806082dc1460a004f8103c01bc0d0067833018c0c105d82b814609f0476483001460a0048f8030016c0ae054028c10006c026810407c0380187803801980c005d028c0dc06c026010407c0380184701e00e0066028c13809803801040354007f03801a80c005b82b81580a304f810407803801800bf801920c005702b01500a304c01fc09803000478030014609804602000dc06102f014009a04001800b2a014609802080e7241460a004f0247c41800a304f02440fe061026e082b41460910465f907f03c01820a304881fc08203fc9051828012208dc0051827812208d03f818409b0006a033c1460a004f02040fe041ff07883241800a304f0247fc19e0be057828c1239741fe0e106a03041460a0048e5d0b003e0146080030815009fc20c9060828c13e091fe078038019c0c905d02b81580a304f8244019820a8051827c082039ee05802bc14609f048d801e00e0066028c13809804001e40c205e0285801e00e0066028c1380980400178031740ae051826008203f00c7f82f01760a304fc600f2061010006402c008cc05d02d815c0ac054028c0dc06c0267003301740b605702b01500a3037018007d2e07c02b81500a303c013c07c030fe07c03801800a3037013c08003ef007003301800ac051826010006e030013c06146021fd06f03701b60ca05d827ff41b60a004f8274133be0c00518103f81f00d6060828c130097de06e836c17c0b6051828013e098,0x1378125c120611b0113310dd1094103e0fa70f6b0ec70e230da50ce60c4f0b9e0b620b260ac30a870a1409d80975090408ae086507ff0799075006b906700627058f051104bb047f042803ab032102b0024001a90194013e00f500c600700000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1455 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9437 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004001000100004200044051088002000100000000000020021001000120004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9438 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9438 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9438 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9438 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9438 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9438 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9438 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9438 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9438 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9438 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9438 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9438 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9438 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9438 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9438 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9438 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9438 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9438 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9438 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9438 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9438 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9438 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 47, refAt (1408+i.val)<9438 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1455) : refAt i<9438 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9438, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1455) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9438, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1455
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf81068033e041e00cf80b58033e042200cf81418033e02f600cf84718033e0cf600cf82d48033e0b4a00cf826b8033e090e00cf81578033e056200cf82f58033e164600cf841e8033e095600cf853e8033e03c600cf858c8033e11f200cf821d8033e123200cf858a8033e162600cf805a8033e02ca00cf804d8033e013e00cf80538033e028600cf80658033e01f600cf858b8033e0aea00cf81438033e0c8600cf815b8033e0b2e00cf82f88033e04ca045c8065c0b8c0197030f0065c0bfc019703010065c1fe405f90091859e80246169a0091806480246166a0091859c80246164e009184fd80246089e009183928024605860091816280246040e0091824e8024608f20091823b8024608e600918212802460afa009180488032e04f200cb823d8032e088a00cb85348032e15b200cb82f48032e0bee00cb82368032e15ee00cb822e8032e04c206708064c077c15cd009185ac8024616aa009185a980246169a0091824380246167a0091859380246085600918239802460e4a0091824e80246058a0091816180246040e009182148024614e60091859a80246012200c980fa8032603b200c980fc803260a6a00c984cb80326033a00c982908032a01230b590048c1c94012302c30048c0b14012302070048c2cf401230b4d0048c11dc012304730048c127401230b350048c2ce40123057d0048c2d5c01230b550048c2d4c012304870048c10ac012304290048c29cc01230b230048c2c9c012309fb0048c1b0c012305470048c132c012304c70048c130c012304790048c1094012304210048c2664012300cf0048c14d4012301ff0048c032c0123030b0048c15ec0123046b0048c1174012306710048c0ec4012300910064c0cb4019300c90233c229408cf08a30233c040c0655032d820380cb6080a03168064c1c94019302c30064c0324065b00cd0196c152c065b071d0196c29fc065b0b0b0196c2a04065b0a230196c040c065b0a850196c1fc4065b08cd019640ec6166a03b185a680ec6167203b1821580ec608e603b1839280ec6093a03b1816280ec6058603b1810380ec6085203b1853980ec616a603b1838e80ec6167a03b1859380ec614fe03b1858580ec6055203b1849180ec614ea03b1853780ec615060a808048c27ec0123044f0048c28ec0123028b0048c2c2c01230ae30048c1b0c012305470048c132c012304c70048c130c012305950048c119c012303b10048c024408df09710237c228c08df08b70237c25fc08df0883019540ec60e3a03b1853f80ec6164603b1858580ec60762046f854182a020763072501d8c152c07630b0b01d8c1b0c0763054701d8c132c076304c701d8c130c076304bf01d8c12ec0763042101d8c108c0763041f01d8c1b140763042501d8c0ec408df046f0415c218c105702fd0415c2a141199046f8392811be0a96046f8585811be01f6046f831a811be020e046f85a3811be1056046f8542811be119a031681d8c0a8407630a2101d8c03ac07630b4f01d8411ae08b6046b8237811ae0cde05948185c1c94061702c30185c0b14061702070185c1274061705bf0185c11ac160100cb859c8032e0e3a00cb853f8032e164600cb823b8032e08e600cb82be8032e13f600cb82278032e161600cb83618032e0a8e00cb82658032e098e00cb82618032e097e00cb82118032e084200cb820f8032e084a00cb82b58032e096600cb83928032e058600cb857b8032e14f600cb84e28032e150200cb804d8032e014a00cb80858032e061600cb807d8032e115e00cb81538032e0c6a00cb80758032e0196090984208242606e6090981c3824260cfe03628457c15640bd1030b858580c2e0d86030b82a380c2e0996030b826380c2e0986030b825f80c2e0976030b821080c2e0846030b820f80c2e0d8a030b821280c2e10c6030b817d80c2e05fa030b808e80c2e01d607f08067c2664019f0b590067c2d54019f0b530067c2d34019f04870067c2cd4019f0b390067c10ac019f04730067c1c94019f049d0067c0b14019f02c30067c081c019f04290067c29cc019f071d0067c2cf4019f0b270067c29fc019f0b230067c2c2c019f017b0067c22bc019f0af70067c29ec019f09c50067c2c94019f0a810067c026c019f00cb0067c033c0617010b0185c18d4061704970185c03ec061709f50185422be167a08af80bd822be050608af84cc822be16b208af8392822be058608af8162822be040e08af85a6822be08ee08af8239822be093a08af859a822be167208af82be822be16ae08af85aa822be16a608af8243822be164e08af8215822be085208af8539822be14fe08af8591822be13f608af8227822be0d8608af82a3822be099608af8263822be098608af84cb822be147608af8145822be121208af8452822be128e08af8451822be116e08af8457826ce01c609b38189826ce065609b384fa824c21213071d0484c29fc12130b0b0484c2974121304070484c2a041213009b0484c040c121300a10484c24241367082b04d9c005c05f90997859e8265e02f6099781418265e16b2099783928265e0586099781628265e040e099785a68265e08ee099782398265e093a0997859a8265e1672099782be8265e16ae099785aa8265e16a6099782438265e0856099782148265e14e60997838e8265e164e0997853f8265e1616099783618265e0a8e099782658265e098e099782618265e097e0997853d8265e138a099785928265e14ba0997800b8265e132e06d484ccc2d641333072504ccc0b0c133302c504ccc081c13330b3d04ccc2d341333047704ccc11cc1333049d04ccc2cd413330b3904ccc15f413330b5704ccc2d5413330b5304ccc121c1333042b04ccc10a413330a7304ccc1c7413330b2704ccc29fc13330b0b04ccc27ec133306c304ccc151c133304cb04ccc131c133304c304ccc12fc1333047904ccc10941333016b04ccc110c133309b304ccc117413330b0704ccc266416b70af505adc271416b70b5b05aec0a0c16bb017b05aec2d7414b9) (ReplayFast.packedGroup 3 0x79b00b5c1b3c02d70a9b0269403ae15c600eb819f803ae020600eb84fd803ae089e00eb8585803ae084200eb8211803ae083e00eb8362803ae08f200eb8216803ae085200eb8212803ae080600eb8067803ae066200eb8494803ae167200eb8432803ae0e4600eb8140803ae01d604928067c100c019f00170067c1934019f004b0301402460e4a0091816180246058a0091810380246093a009185858024613f600918361802460a8e0091826580246098e0091823c8024608ee0091823a8024608e6009182158024608520091821280246166a0091859e80246169a009182278024614e6009185938024616720091806480246012200cf84d18033e04fa00cf80e78033e137600cf829a8033e04fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c50075c06cc01d708230075c06dc01d7033f0075c0d0c01d700fb0075c1c9401d702c30075c0b1401d700b30075c11e401d703410075c136401d706c30075c151c01d704cb0075c131c01d704c30075c12fc01d704bb0075c06bc01d708210075c0f7401d70b0b0075c03ac02d7033700b5c299402d709f900b5c0d1402d7029b00b5c07dc02d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7430075c11cc01d704230075c108401d7041f0075c109401d7056b0075c12cc01d704fd0075c12e401d704bd0075c130401d704c50075c132401d7051f0075c13ac01d7) (ReplayFast.packedGroup 0 0x1d70ae30075c06a401d7))))))
def a0 : List (Nat × Nat) := [(72,0x64828c140091), (100,0xc1057828c13e091), (101,0x12e05b02b81580a304c01b80c803e018006001c004), (103,0x5c02680ec05e02d014808003a014), (117,0x7c03041460a1048813405e029), (406,0xac051827008203d), (565,0xfb06d82f816c0a004f826011c086), (1111,0x8003f41d80dc05e028013a08c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18380758060e09aa018382688060e01220183824e8060e1616018384fd8060e0d86018382a38060e0996018382638060e085a018382158060e0852018383358060e030601df80d28077e034201df80d58077e0e5a01df84fa8077e03be01e181c880786071e01e1818280786063e01e183798078601c201e184988078607ba01e181ad8078608a201e180dd807860a6601e1829c80786050201e180f4807860f0e01e1820181b4203bf072500efc03ac03bf04d100efc135403bf018300efc1cb403bf009100efc06ac03bf09f500efc068403bf01a500efc19ac03bf02c300efc0b1403bf020700efc127403bf029d00efc2c2c03bf06c300efc133403bf070700efc077c03c303a700f0c1e5403c303a900f0c0c2403c3032300f0c0ebc03c30a2100f0c0fdc03c3040700f0c078403eb010b00fac216c03eb049700fac1e3403eb0a99027c407860e4a01e1826a80786161601e1821680786085601e1804a807860a6e01e1814a807860536053880efc024403bf018300efc06ac03bf072500efc03ac03bf04d500efc19ac03bf072d00efc1c1c03bf04d100efc273c03bf09cd00efc27d403bf01a100efc069403bf0b0b00efc0b0c03bf01df00f0c2cfc03c301e100fac07d403ef08dd00fbc0a5403ef01bb00fbc1f0403ef036100fbc0cb403ef0887004a407d60e4a01f58268807d601c601f5859f807d609aa01f58396807d613ea01f58585807d6058601f5814d807d603d201f5857a807d60a6e01f58050807d6021601f580fa807de00ce01f783f9807de110e01f78068807de019a01f7856e807de0c06032480fac2c2c03eb031500fac199406a101e185858078613f601e18361807860a8e01e1826580786098e01e1826180786097e01e1825d80786084201e1821180786083e01e183628078608f201e1821680786085201e182128078610be01e1843180786064e01e1807080786126201e182038078607ba01e181b1807860f0e01e1822880786037601e18140814ca03bf009100efc060c03bf01ab00efc1c9403bf00eb00efc135403bf066b00efc1cb403bf070700efc134403bf09cf00efc273403bf09f500efc068403bf01a500efc05f403bf023100efc0b0c03bf02c500efc081c03bf049d00efc2c2c03bf042100efc108c03bf041f00efc1b1403bf047900efc11cc03bf042d00efc10ac03bf042900efc109403bf054100efc20bc03bf01bf00efc177c03bf058d00efc14e403bf05bb00efc25f403bf02ad00efc10c403bf029b00efc07a403bf058100efc2bd403bf058300efc025c03bf02af00efc042c03bf012f00efc067403bf085f00efc0ef403bf00e1058f4067601c6061a80c1c1c94030700eb00c1c13540307066b00c1c1344030702c300c1c0b140307020700c1c12740307029d00c1c2c2c03070ae300c1c108c0307042100c1c107c0307042500c1c15ac030704b300c1c1b14030706c300c1c11e40307047300c1c10ac0307042900c1c13f40307074300c1c0d040307074100c1c0ce40307086500c1c12e4030704d900c1c02cc030704bd00c1c1304030704c500c1c13240307051f00c1c1adc030704eb00c1c1cfc0307018300cec0a6c033b019d00efc0cbc03bf09f700efc150403bf082f00efc06fc03bf05fb00efc0d1403bf05df00efc0d0c03bf0a5300efc0cd403bf075f00efc0ab403bf013b04874067601d6019d857180676053a019d83a0806760306019d814d806760e4a019d826880676084a019d826a806760cd6019d8210806760846019d820f806760d8a019d823c8067610ca019d81a08067609b2019d83a18067608e6019d82b5806760966019d827e806760972019d825e806760982019d8262806760992019d828f8067609d6019d839f806760672019d80be806761616019d84fd80676085a019d8215806760852019d803380676033a01df81988077e08a201df80dd8077e0b6e01df82c18077e04ba01df81578077e068a01df80ae81f0a033b0ae300cec03ac033b033900cec019c033b03f500cec1c94033b04d100cec11e4033b034100cec1364033b074300cec11cc033b042300cec1084033b041f00cec1094033b056b00cec12cc033b04fd00cec12e4033b04bd00cec1304033b04c500cec1324033b051f00cec13ac033b073f00cec0a74033b074100cec0244033b0b0b00cec1b0c033b054700cec132c033b04c700cec130c033b04bf00cec12ec033b040500cec1f04033b011d00cec0264033b016700cec0294033b033f00cec2304033b01b100cec005c1041018383928060e09a2018382128060e09aa018383358060e15c6018382108060e08460183820f8060e0d8a0183823c8060e10ca018381a08060e09b2018383a18060e08e6018382b58060e09660183827e8060e09720183825e8060e0982018382628060e09920183828f8060e09d60183839f8060e0672018385858060e11ba018385968060e052a018380df8060e0376018381a28060e065e018381988060e02ba018381fa81f0201d700910075c1c9401d702c30075c0b1401d702070075c127401d7029d0075c2b8c01d706c30075c151c01d704cb0075c131c01d704c30075c12fc01d704bb0075c108c01d704210075c107c01d704250075c15ac01d704b30075c1b1401d704730075c10b401d7042b0075c10a401d70a730075c06dc01d701b30075c06bc01d701a90075c062c01d7032f0075c0cfc01d708230075c208401d7066d0075c13f401d707410075c2b4c01d704b90075c02cc01d703430075c12f401d704c10075c131401d704c90075c03ac0307033300c1c0674030708dd00c1c16e4030704d700c1c0cf40307018300efc059403bf00e100efc1d4c03bf0b3900efc24c40661019d8571806760846019d821080676083e019d8212806760ad6019d8259806760352019d827e806760972019d825e806760982019d81a180676036e019d819f806761616019d8392806760536019d80fb8067603c2019d82698067613a2019d81a28067613ea0a9a80b5c075c13f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1df84228077e130e01df84fd8077e085a01df82148077e126201df81ad8077e08a201df84948077e03be01e1814a80786030e0b4080efc03ac03bf09fb00efc10b403bf072500efc134403bf06df00efc131403bf04c900efc1b0c03bf054700efc241c03bf009100efc2b8c03bf033900efc06ac03bf039100efc1d4c03bf049d00efc0e3c03bf00e100efc069403bf030500efc068403bf031f00efc24c403bf035b00efc114403bf042900efc24a403bf039300efc2c2c03bf089100efc04d403bf042100efc108c03bf041f00efc1b1403bf018300efc109403bf084500efc261c03bf042b00efc14cc03bf058300efc061403bf02af00efc067403bf061700efc0ab403bf05df03774060e0e4a) (ReplayFast.packedGroup 2 0x1df83928077e01d601df82688077e0dbe01df82628077e099201df83618077e0a8e01df84838077e012201df85718077e067201df80d58077e072201df83a98077e093a01df81c78077e01c201df80d08077e063e01df80d28077e060a01df82108077e084601df820f8077e0d8a01df80c18077e084a))))
def a1 : List (Nat × Nat) := [(117,0x648304146091), (181,0x1820bb057828c13c09c), (193,0x6482bc146091), (206,0xb802000e206e03601a009e04d), (239,0xc90518244100040)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e183a08078610ca01e1859980786097201e180b380786068a01e184e081f0a01ab09fb006ac11ec01ab0725006ac134401ab09d3006ac2c2c01ab06c3006ac151c01ab04cb006ac131c01ab04c3006ac12fc01ab04bb006ac108c01ab0421006ac107c01ab0425006ac15ac01ab06c5006ac1c9c01ab0b3f006ac10fc01ab00d500f0c218403c3032300f0c0c6403c3068b00f0c059c03c3008303e1403560e4a00d5826a8035609a200d581618035608f200d582038035601b200d580978035601aa01e181d5807860f2a01e181d48078609b201e1828f8078602ce08c8806ac288401ab02ab006ac040c01a900d9858580366012a00d9804c8036602ce00d984a880dca01ab0407006ac2c2c01ab00a1006ac035401b3010b006cc180c01b30625006cc0f7401b300d900f0c29041639002d8392800b601d6002d8268800b60306002d84e9800b60076002d8048800b6093a002d8585800b613f6002d8162800b60586002d8361800b60856002d8214800b6020e002d80ef800b608f6002d8417800b601c6002d80d2800b60356002d8393800b605e6002d827d800b6074e002d8192800b606a2002d821f800b60a3e002d805a800b6080e002d81bd800b60992002d8041800b6005a01e1849f80786098a01e1805380786098201e1831d80786097a01e184a780786097201e1825b812d201c709fb0071c077c01c7047b0071c1c9401c700eb0071c134401c701830071c274c01c7003b0071c135401c702310071c024401c7029d0071c2c2c01c70ae30071c1b0c01c705470071c132c01c704c70071c130c01c704bf0071c12ec01c704230071c108401c7041f0071c109401c7056b0071c12cc01c706c50071c11e401c704fd0071c1d0401c708650071c208401c7033f0071c0cbc01c704b90071c038c03c3040700f0c06d403c30aeb00f0c08f403c3027700f0c0fd403c3072700f0c208c03c305ef00f0c10fc03c303dd00f0c0a9c03c3091f00f0c180c03c307f300f0c0284146101df80838077e0e4a01df80758077e09a201df80c18077e13a601df801d8077e012201df824e8077e053a01df85858077e15c601df83618077e0a8e01df82658077e098e01df82618077e097e01df825d8077e084201df82118077e083e01df83628077e08f201df82128077e03be01e180d5807860e8201e1843280786104201e181a18078601c601e182038078607f201e180b180786094201e180978185a03bf072500efc134403bf0b0b00efc1c8403bf03a700efc0ecc03bf03b700efc0c9403bf048900efc0fe403bf040700efc04bc094100ff8214803fe085a00ff84fd803fe08a200ff82c1803fe055e00ff8048803fe0a6600ff80bb803fe030a00ff8140803fe125200ff801d803fe030600ff8392803fe01d600ff8268803fe093a00ff8571803fe084200ff8211803fe083e00ff8362803fe08f200ff8215803fe084a00ff8378803fe105e00ff82ef803fe102200ff8156803fe01fe01df80838077e00be01df842f8077e035608648083c060c020f00910083c2b8c020f03330083c06ac06e100ff84e9803fe161600ff8510803fe0e3e00ff8078803fe00be00ff830d803fe06de00ff817f803fe063200ff8093803fe020600ff8203803fe07ba06028078c1c7c01e30b0b0078c1b0c01e305470078c132c01e304c70078c130c01e304bf0078c12ec01e304210078c108c01e3041f0078c1b1401e304250078c218c01e303270078c288c01e303bd0078c101c01e303dd0078c03ec0925003b80c1800ee01d6003b8048800ee15c6003b84fd800ee0842003b8211800ee083e003b8362800ee085a003b8214800ee084a003b819c800ee108a003b80d5800ee0722003b80ef800ee01e2003b801d803fe08a200ff8494803fe03c200ff81c9803fe0de600ff855f803fe02c20396801dc03c4007706c3001dc151c007704cb001dc131c007700eb001dc140c007704bd001dc12e4007704b7001dc12d400770091001dc2b8c00770339001dc069400770305001dc06840077031f001dc0f74007701ab001dc0e44007706df001dc1314007704c9001dc060400770725001dc24ac00770925001dc108400770423001dc107c007706c5001dc060c00770425001dc2114007702ed001dc12740077038f001dc135400770231001dc0b0c007702c5001dc081c00770b0b001dc11cc00770581001dc1b94007705bb001dc102400770017001dc09fc00770541001dc1e24007706e3001dc00ec01ff004b007fc0fec01ff03df007fc1a9c01ff0057007fc28040c5500f180ef803c60e4a00f1824e803c601d600f181c7803c6012200f18571803c6067200f180d0803c6063e00f180d5803c6072200f18081803c609a200f1836f803c6098a00f18264803c60d8600f182a3803c6120e00f183a9803c601c200f180d2803c6060a00f181ee803c6030200f18265803c6098e00f18281803c6097a00f18582803c6030600f1826a803c6046200f18585803c608ee00f18215803c6085200f18211803c6052a00f180c4803c603c200f18372803c6081200f1800b803c60f1200f18083803c6092200f18152803c601fe00f18078807d6072e01f584d7807d6144a01f58417807d60a2a01f58105807d60bb201f58114807d604be05b480f0c077c03c3072500f0c03ac03c304d100f0c1b0c03c3054700f0c1b7c03c3092500f0c108403c3042300f0c107c03c306c500f0c060c03c3042500f0c211403c302ed00f0c132c03c304c700f0c140c03c304bd00f0c12e403c304b700f0c12d403c3094f00f0c024403c30ae300f0c0ce403c301a500f0c0c1403c301a100f0c0c7c03c303dd00f0c131403c304c900f0c147c03c301ab00f0c0e4403c3098700f0c11e403c3039500f0c136403c3090700f0c2c2c03c309fb00f0c10b403c3042900f0c114403c3092900f0c0e4c03c306f300f0c058403c30b1900f0c0e5c03c306d100f0c11ec03c3072700f0c10fc03c3037700f0c1cec03c3005100f0c013c03c3085300f0c19440d81) (ReplayFast.packedGroup 3 0x1f5809a807d6165201f58260807d6097a01f5836c807d6097201f584d2807d6094201f5825b807d6080e04f280f0c1c9403c304d100f0c2c2c03c30ae300f0c1b0c03c3054700f0c132c03c304c700f0c130c03c304bf00f0c12ec03c3042100f0c108c03c3041f00f0c1b1403c3047900f0c109403c3086500f0c208403c3034300f0c122403c3040700f0c0fe403c3012f004a40356050200d5804880356030a00d580bb80356005a00d583928035601d600d5826880356030600d584e980356007600d5824e80356053a00d585858035615c600d5821180356084200d5820f80356084a00d582b580356096600d583628035608f200d5821580356085200d584178035601aa01e180d28078609fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e1814080786012201e180c28078602ee01e182c180786055e01e1807f80786005a01e1801d8078601aa01e1838f807860e4a01e180758078609a201e1824e80786144201e180c18078613a601e1858580786058a01e1816180786084601e1821080786083e01e18212807860ad601e180598078603c201f580d2807d601e201f58244807d6025e) (ReplayFast.packedGroup 0 0x1e184fd8078608a201e1821680786085201e18494807860a66))))
def a2 : List (Nat × Nat) := [(22,0x3c01920bc0518270122088036018006000c), (29,0x64828c122040), (106,0xf907803241780a304882340d8030), (108,0x5001f20f006002b814606102080f0070030), (113,0x7803241780a80518278138091036018006000c), (120,0x3e01e00cc0518270130070030814008200c), (127,0x1920b0056828c122031), (131,0xc905182440c002e), (239,0xf8078032414609c04881b00c0030), (240,0x1920b0056828c12204d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3800b8038e023a00e384118038e03be00e381ee8038e08f600e3811e8038e04ee00e3851a8038e0d1a00e381538038e065e00e38071807fe019e01ff822680cda03f30ae300fcc06c403f301a1019f407de030601f7806a807de007601f784d3807de107a01f78392807de058601f78162807de009601f7807f807de016a01f78083807de01d601f78268807de161601f78571807de0d8601f782a3807de099601f78263807de098601f7825f807de097601f78211807de084201f7820f807de084a01f782b5807de096601f78196807de03ee01f9827e807e605ca01f9827f807e6165e01f98197807e6097201f984cf807e6096a01f981a2807e615b601f9825e807e6129e01f983b5807e6010e01f98260807e6014e0ab280fbc035403ef003b00fbc0cb403ef042300fbc107c03ef072500fbc127403ef058100fbc060c03ef09a700fbc20f403ef004b00fbc03fc03ef054b00fbc03ac03ef04d500fbc08c403ef009100fbc2c2c03ef09fb00fbc0b1403ef02c300fbc11e403ef047300fbc069403ef01ab00fbc060403ef0b3f00fbc0ed403ef0add00fbc0c9403ef036100fbc0d4403ef06d300fbc16ec03ef001700fbc121403ef021100fbc136c03ef01f500fbc133c03ef076b00fbc028403ef00a500fbc180c03ef00cd0460403fe012200ff8392803fe093a00ff8571803fe067600ff80d580e9a009700d50025c00ec009701830025c1c94009700eb0025c1354009702310025c02440097049d0025c27ec009702c50025c108c0097041f0025c0aac009700ff0025c269c0097083d0025c05dc009701a50025c0684009701810025c1604009705bb0025c09fc009702110025c07d40097004b00fbc2d0c075d01f58138807d604b205a48025c1c94009704d10025c03840097032d0025c2cfc0097083d0025c0aac00970b0b0025c0b0c009709f50025c012c03eb015f00fac1dac03eb010b00fac125c03eb010300fac0c6403eb031700fac0c5403eb0087053b4012e1616004b82108012e0846004b820f8012e0d8a004b81b48012e0626004b840b8012e0656004b800b8012e07ba004b84988012e0f12004b81608012e009601f582d4807d6055e08c080bbc03ac02ef029d00bbc2b8c02ef074100bbc2cbc02ef0b3b01a2403fe01aa00ff801d803fe030600ff8392803fe01d600ff8268803fe012200ff814e803fe161600ff8571803fe084200ff8211803fe083e00ff8362803fe08f200ff8212803fe13a600ff807f805de0342017780d6805de0e8201778432805de0662017784bc805de1046017780b3805de07ee07c0807fc035401ff0725007fc127401ff029d007fc2b8c01ff0421007fc108c01ff041f007fc1b1401ff0479007fc109401ff0581007fc049c01ff00ff00bbc05dc03eb074100fac219403eb011d0198405de0e4a01778161805de08460177820f805de01aa0177824e805de0b0201778093805de01fe0177820a805de007601778196805de01d601778268805de1442017780c1805de09aa01778118805de012201778162805de040e0177814e805de161601778210805de0d8a01778239805de034a017780c0805de0b760177813f805de0a8201778108805de167e017780f0805de012a01778097805de02ee01f583ca807d6075201f5840c807d606be01f581a7807d610d201f5808d8250a02ef032d00bbc2cfc02ef01e100bbc1c9402ef02c300bbc034402ef00cd00bb40786055601e183928078609a201e18361807860a8e01e1826580786098e01e1826180786097e01e1821180786084201e1820f80786084a01e182b580786096601e1823c8078602ce01e1839080786077601e1817a8078606e601e184208078601b201e184a88078609b201e180538078609c2095280bbc1c9402ef02c300bbc0b1402ef00b300bbc2cfc02ef032d00bbc134402ef0a2100bbc274c02ef02ab00bbc2c2c02ef09fb00bbc1b0c02ef009500bbc028c02ef010b00bbc125c02ef09f500bbc1d4c02ef04c900bbc131402ef04c100bbc12f402ef06d900bbc1b9402ef06e300bbc20c402ef07c100bbc0df402ef067d00784049e01aa0127801d8049e0306012783928049e01d60127826a8049e0462012780488049e0586012781628049e040e0127824e8049e15c6012782398049e12f20127841e8049e0302012782a0816ea01ff00d5007fc00ec01ff032d007fc03fc024f07250093c03ac024f04d10093c060c024f09d30093c05dc024f01670093405de007601778196805de01fe01778392805de01d601778268805de093a01778510805de030601778048805de161601778571805de0d86017782a3805de099601778263805de09860177825f805de097601778210805de08460177820f805de0d8a0177823c805de084a01778432805de06e601778193805de1446017781b1805de034a0177800b805de01e201778431805de0f0a017781fb80362024f032d0093c1c94024f04d10093c2c2c024f0ae30093c1b0c024f05470093c132c024f04c70093c130c024f04bf0093c0b14024f042b0093c10a4024f04890093c1f0c024f012700bbc04bc02ef029b00bbc025402ef029700bbc0f9c02ef03ed00bbc0fdc02ef03f500bbc244c02ef096b00bbc1e2402ef0017036a403fe0e4a00ff8075803fe09a200ff80c1803fe13a600ff8155803fe007600ff8048803fe093a00ff8585803fe15c600ff8210803fe084600ff820f803fe0d8a00ff819d803fe075200ff840c803fe06be00ff80d2803fe02ce00ff802d803fe12b600ff8184803fe025e00ff81fb8128201ab003b006ac060c01ab0725006ac03ac01ab04d1006ac024401ab049d006ac2c2c01ab09fb006ac108401ab0423006ac107c01ab06c5006ac10b401ab0429006ac114401ab0929006ac14cc01ab0583006ac274c01ab0281006ac061401ab0177006ac0abc01ab00ff006ac00b401ab02ab006ac035403c3071f00f0c078403eb03a900fac206403eb032300fac0eb403eb095b00fac101c03eb03f900fac04bc0129) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1870007c0a54001f003b0007c060c001f00eb0007c27ec001f07250007c0b14001f02c30007c1b0c001f04250007c108c001f04210007c107c001f00ff0007c0bcc001f04fb0007c0c34001f03250007c02d4001f051f0007c1324001f04c50007c1304001f04bd0007c12e4001f04b70007c12d4001f00d50007c1144001f01c50007c19dc001f03510007c0abc001f01df0007c00b4001f047b0007c003c004307270010c138c0043043f0010c000c0043037b0010c22c4004300210436403560e4a00d582688035613a600d5814a80356093a00d5821580356085200d58586803560bb200d5841781c820097003b0025c060c009707250025c03ac009704d50025c08c4009704d10025c0244009702c30025c0b14009702070025c1274009709fb0025c108c0097041f0025c03540097004b0071c07e401c705810071c07dc01c701270071c274c01c700e300c0c0694030301ab00c0c060403ff0b0d00ffc16ec03ff02c100ffc1c8403ff020f00ffc084403ff047b00ffc168c03ff0431056c4038e012200e380258038e03f200e380fb8038e084600e3820f8038e01aa00e383928038e093a00e382c08038e024e00e3807f8038e020e00e380758038e09aa00e381618038e058a00e381038038e161600e385718038e13f600e383618038e0a8e00e382658038e098e00e382618038e097e00e3825d8038e084200e383628038e08f200e382128038e10ca00e384108038e067e00e381988038e036a) (ReplayFast.packedGroup 0 0x1f00910007c06ac001f01a10007c0694001f004b0007c0624001f))))
def a3 : List (Nat × Nat) := [(7,0x1e00c9051827c122060), (37,0x6482c0146091), (127,0xc905182440c004c), (187,0x1e20c90518278122061), (240,0x3c01800ae054028c10206102080f0070030), (250,0x3fc1fa0f1074034019e0b0), (252,0xa30508274122060)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4230063c107c018f06c50063c2064018f0b0b0063c1b0c018f05470063c132c018f04c70063c130c018f04250063c181c018f0b430063c20c4018f02870063c0ebc018f0a270428400f601be003d804f800f60142003d8196800f61616003d8361800f60a8e003d8265800f6098e003d8261800f6097e003d8392800f6058a003d8161800f6016a003d8059800f601f6003d801e8031e0daa00c7817e8031e0dca00c782838031e05d200c7818b8031e06c200c781ee8031e097a00c7825b8031e01c200c783c48031e0d3e00c782608031e096a00c7806380376102600dd826280376130e00dd84a780376000600dd8264803760c0e00dd83a98037607a600dc801ec1c94007b02c3001ec0b14007b00b5001ec0294007b00a3001ec1b0c007b0547001ec132c007b04c7001ec130c007b04bf001ec12ec007b003d007fc207c01ff0315007fc0f7c01ff06a7007fc00fc01ff06f7007fc00bc01ff00030315400f6014a003d84fd800f6002e003d807f800f607d2003d81ee800f60ae2003d8427800f6007a010781578041e0606010782fa8041e0bf201078236816fa01ff0017007fc028401ff0b0b007fc035401ff0789007fc0f7c06a100fb8585803ee06e200fb81aa803ee05fe00fb818c803ee020600fb81ee803ee002e06028071c27ec01c702750071c1c9401c704d50071c109401c704790071c125401c70b0b0071c108401c704230071c107c01c706c50071c026401c7076b0071c0a6c01c700d90071c206c01c702590071c19f401c705990071c099c123900d9858580366013200d9814d803660ed600d984fd803660d8600d982a380366099600d98263803660e4a00d9823c80366084a00d982118036600fe00d980418036601b200e382808038e089a00e3858c8038e112e0380806cc2c2c01b30099006cc22c401b307c505a2400860122002180d08008600760021802580086001e002180e480086065a002180d2800860312002183aa80086039a002180d580086052a002180c1800860e4a002180758008609aa0021811880086053a002185858008608460021821080086083e00218212800860ad600218010803660e1a00d985268036604b200d9828f80366099200d983ca80366098a00d9826080366097a00d9836c80366097200d98371803660dca00d9825b8036607be00d982798036609e200d981ee8036601aa00d9804c80366053600d984588036600fe00d984c181b7201ab0017006ac2c2c01ab0725006ac0b0c01ab00a1006ac029401ab0603006ac0334109d002180488008603420021801d800860096002180078008603920021819680086034a002180c4800860eaa002180e68008603560021814a800860306002183928008601d60021826880086093a0021814e8008616160021816180086012a0021805080086014a0021801080356020e00d5807f8035615ba00d581928035606c200d581a880356002e00d581ef803560c0600d580668213a0043010b0010c02940043032d0010c2c2c004309fb0010c1c94004302c50010c0b0c00430021006ac02cc01ab0b29006ac130401ab04bd006ac1b6401ab06e3006ac1b9401ab06a7006ac29c401ab08f7006ac27d401ab044d058c40086014a0021804f800860142002181968008616160021839280086058600218361800860a8e002182108008608460021820f800860d8a002182128008605e2002183cb800861032002181918008606be002181a7800860612002181d6800860982002181ef8008607ba0021807d800860d460021825e8008611fa002181e38008609720021825b80086096a002182718008611020021801f818ba001f00910007c06ac001f01a10007c0694001f004b0007c0624001f02950007c00ec001f01830007c1c94001f00eb0007c1344001f049d0007c0a74001f0b0b0007c0b0c001f06c30007c10ac001f04290007c274c001f000f0010c288400430021006ac0cb401ab05d9006ac20bc01ab071f006ac00b401ab0095006ac042c01ab00d5006cc22d401b30795006cc0eb401b30753058f40356065a00d5838f80356161600d5801680356012a00d58085803560e4a00d5826880356144200d5816280356058600d5821180356084200d5820f80356084a00d582b580356016600d5859480356098200d5825e80356097200d5837280356096e00d583e08035609e600d5800b803c2005b03f90016c0fdc0621002183928008601d60021826880086093a00218007800861442002180c18008613a60021826a80086084a0021823c8008605860021816280086040e0021824a800860122002180d080086034a0021802580086030e0021814a800860076002185858008613f600218361800860a8e0021826580086098e0021826180086097e0021825d8008608420021821180086083e002183628008608a2002180e2800860cee0021859f80086055e0021801680086004200d5838f8035601aa00d9843080366063200d983e180366053600d980438036600fe00d9819580366142a031c806ac1c7c01ab0725006ac134401ab0b0b006ac1b0c01ab0547006ac132c01ab04c7006ac130c01ab04bf006ac12ec01ab0421006ac108c01ab041f006ac1b1401ab0425006ac101c01ab0103006ac025401ab010b006ac04bc01ab09e3006ac185c01ab0863006ac03ec07790021859f8008613f60021823d80086004200d5821f81c9a005b07250016c1344005b0a210016c2c2c005b03a90016c0c8c005b01670016c185c005b04070016c04bc0129002183928008609a2002184e980086161600218361800860a8e0021826580086098e0021826180086097e0021825d8008608420021821180086083e0021836280086084a00218010800b6080e002d8430800b60632002d818d800b602ce002d804181f0a004307250010c1344004309d30010c1b0c004305470010c132c004304c70010c130c004301e10010c036400430b4b0010c04bc0043029b0010c228c004309170010c2474004306170010c2854077d) (ReplayFast.packedGroup 3 0x3801d8000e0306000383928000e01d6000382688000e0586000381628000e040e0003824e8000e053a000385858000e13f6000383618000e0a8e000382108000e08460003820f8000e0d8a000382128000e034a000380d08000e0356000380078000e0392000380e68000e0eaa000381968000e00420003823d8000e04ea000381278000e01c6000380508000e013e000380518000e014a0003801e8000e05e2000383cb8000e1032000381918000e06be000381a78000e0612000382608000e07be000381ee8000e097a0003825c8000e096e0003825a8000e018e0003800180376110200dd831780376078e00dd801f8138a018f07250063c1274018f03090063c0d3c018f035f0063c1084018f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3330007c108c001f04210007c107c001f04250007c15ac001f04b30007c13f4001f00910007c012c001f01890007c0a54001f00eb0007c2c2c001f07250007c0b0c001f06c50007c208c001f05e70007c0f74001f02ab0007c0354001f06030007c0f7c001f00cd0007c0cbc001f06f90007c073403bd000380488000e0096000380c48000e052a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xae30007c0a74001f00030007c1d04001f06c30007c151c001f04cb0007c131c001f04c30007c12fc001f04bb0007c2084001f00170007c00ec001f04070007c060c001f) (ReplayFast.packedGroup 0 0x7c0284001f))))))
def a4 : List (Nat × Nat) := [(1,0x64828c13e091), (7,0x5041920a304e026012202d), (22,0xf80518260082039), (108,0x2800f907003501800ae056028c13e04101e00e006002f), (113,0x5001f20f107403801a80c005702b014609f02080f0070030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75f0059c1fd40167088b04b4402460e4a009182688024615c6009182118024608420091820f80246084a009182b58024609660091827e8024609720091825e8024609820091826280246099200918202802460d86009182a3802460996009182638024609860091825f8024609760091827f80246096a009183a18024605ca00918585802460666009184c380246129e0091801e802460132009180538005a007b0ae3001ec0ccc007b09fb001ec0a6c007b099b001ec021c007b007f001ec1134007b0a1501a24005e0c760017850081852001f07250007c1344001f0ae30007c108c001f04210007c107c001f04250007c15ac001f04b30007c13f4001f04b90007c12f4001f04c10007c1314001f04c90007c27ec001f00030007c1d6c001f06cd0007c0cc4001f04050007c0b0c001f02c50007c2094001f00b10007c1b0c001f05470007c132c001f04c70007c130c001f04bf0007c12ec001f04ff0007c12d4001f07430007c0b94001f0b0b0007c003c002f003d000bc0ccc002f00170048c261c0123094f0048c0264012300a70048c18ec01230a01030a400f615c6003d8361800f60a8e003d8265800f6098e003d8261800f6097e003d825d800f6001e003d8410800f60e4a003d826a800f609a2003d83a1800f608e6003d8211800f60842003d820f800f6084a003d82b5800f60966003d827e800f60972003d825e800f60982003d8262800f60992003d828f800f609d6003d835b800f613f6003d8001800f60eb6003d8366800f60662003d8202800f608f2003d81a0800f609b2003d8412800f609fe003d8585800f60d8a003d8335800f6037e003d8432800f6065e003d8072800f60e7e003d801e8024609e2009180258024609f6009180da80246142e0091851480246068a009181a18024614a6009183b580246025e0ade8025c059c009700950025c04bc0f71003d8392800f609a2003d8571800f60e86003d8239800f60846003d8210800f6083e003d8212800f60ad6003d8259800f609fa003d825c800f6097a003d8260800f6098a003d8264800f60a3e003d8275800f608f2003d81a0800f609b2003d8362800f609aa003d8335800f610ca003d839f800f60006003d8412800f601ca003d84fd800f60eb6003d8366800f60662003d8202800f61616003d8161800f60f22003d83e4800f6068a003d8051800f6165a003d814d80262001f00030007c2b8c001f075b0007c1c94001f04d50007c08bc001f04d10007c1d0c001f04730007c108c001f04210007c107c001f04250007c15ac001f04b30007c13f4001f04b90007c12f4001f04c10007c1314001f04c90007c147c001f04eb0007c27ec001f06cd0007c0cc4001f04790007c0d04001f04d90007c2094001f06c50007c114c001f02490007c05cc001f05270007c208c001f003b0007c003c007b066b001ec05f4007b01bf001ec2194007b05ad001ec0cbc007b00e5001ec1cfc007b01f9001ec045c007b07c9001ec059c007b0129030c400ee0006003b8210800ee083e003b80b781552001f09fb0007c000c001f0ae30007c1d6c001f03330007c003c00770ab5001dc10cc00770423001dc10840077041f001dc10940077056b001dc12cc007704fd001dc12e4007704bd001dc130400770725001dc134400770987001dc1b1400770453001dc05cc00770249001dc149c00770823001dc13540077022f001dc1314007704c9001dc1b3400770331001dc0b14007702c3001dc2094007700ad001dc2c2c007706c3001dc11e4007705ad001dc0894007705d3001dc0abc00770255001dc2194007705d9001dc0394007706bd001dc28a40077033f001dc1d4c007700f9024f4003e0842000f82118003e083e000f83628003e15c6000f84fd8003e08a6000f80018003e0eb6000f80b98003e0492000f82938003e1046000f83928003e09a2000f82128003e0ad6000f82598003e09fa000f825c8003e097a000f82608003e098a000f82648003e0a3e000f83668003e0662000f82028003e058a000f81618003e104a000f80568003e0d86000f823c8003e0362000f80fc8003e0ea6000f844a8003e0582000f85268003e02ce000f823d8003e0c8e08648001c2c2c00070ae30001c27ec000704230001c10840007041f0001c10940007056b0001c12cc000707250001c0b14000702c30001c1b14000706c30001c11e40007029d0001c0244000700eb0001c1344000701830001c00ec0007004b0001c0a54000701870001c0624000700030007c13f4001f03410007c1d04001f03330007c12e4001f04d90007c02cc001f04bd0007c1304001f04c50007c261c001f04c90007c147c001f00210007c003c007b0453001ec06b4007b01f9001ec208c007b00e1001ec05dc007b0753001ec2194007b0167001ec2244007b07c1001ec04d4007b0331001ec2324007b02af033b4003e053a000f801d8003e0122000f80258003e0312000f85718003e0846000f82108003e083e000f82128003e0ad6000f82598003e0006000f827e8003e0042000f80c18003e0666000f83928003e01d6000f82688003e0972000f825e8003e0982000f84c38003e0d86000f82a38003e0996000f82638003e0986000f825f8003e0976000f827f8003e096a000f81728003e0586000f81628003e0e82000f805a8003e129e000f814a8003e050a000f85858003e1042000f82038003e002e000f804c8003e014e000f8007800f61566003d837e80cc2004304b90010c12f4004304c10010c1314004304c90010c147c004306b70010c0fe4004303f50010c1be40e2d001784fd8005e0536001784cd8005e089a0a1a8007c2b8c001f029d0007c000c001f07410007c1b0c001f05470007c132c001f04c70007c130c001f04bf0007c12ec001f08210007c005c001f01830007c0ccc001f003b0007c0244001f0b0b0007c1084001f04230007c107c001f06c50007c11e4001f04250007c003c004301b50010c0cfc004301030010c05dc004307850010c047410c9) (ReplayFast.packedGroup 3 0x9181f68024607f2009181fb8024607ea0091819a802460e2e0091827880246065e009183898024602d2009184ec802460bf6009181568024610ca0091819980246007a009183dd802460582009180b3802460f5604fa8007c1c94001f04d50007c1344001f0ae30007c108c001f04210007c107c001f04250007c15ac001f04b30007c13f4001f04b90007c12f4001f04c10007c1314001f04c90007c27ec001f00030007c1d6c001f06cd0007c0cc4001f02c50007c0b0c001f08250007c02b4001f00b10007c2c2c001f06c50007c1b0c001f04790007c10b4001f042b0007c003c012300910059c19ac0167017d0059c14e4016705b70059c21940167029b0059c0974016700e50059c0d140167))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf82108003e083e000f82128003e0ad6000f82598003e09fa000f825c8003e097a000f82608003e098a000f82648003e0a3e000f835b8003e0006000f84128003e0eb6000f83618003e0a8e000f82658003e098e000f82618003e097e000f825d8003e09fe000f85858003e0d8a000f83928003e08f2000f82148003e09a2000f800780246052e) (ReplayFast.packedGroup 0 0xf85718003e0846))))
def a5 : List (Nat × Nat) := [(1,0x324146091), (7,0x1800a304f0244082030), (11,0x6af2c004b814606e03200f806002f016804801c004), (16,0xba20a30440120082039), (29,0xb10518260122089), (30,0xae051827808203f), (37,0x7803000e206e030812408203c01c00c0052020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91827e8024609720091825e80246098200918262802460992009183a1802460386009184b980246012200cd84fd803360eb600cd836680336066200cd839280336058600cd816280336016200cd8104803360d8600cd82a380336099600cd826380336098600cd825f80336097600cd827f80336096a00cd81728033602d600cd841080336066e00cd80668035613da00d5819e8035601ca00d5806a803760fc600dd853f80376036e0b2a806ac0f7c01ab0425006ac108c01ab0421006ac107c01ab0129006ac04ac01ab0633006ac18b401ab07b5006ac0f3c09c500cd82128033615c600cd821080336084600cd820f803360d8a00cd823c80336001e00cd802a80336016600cd80638033610ca00cd84fd80336000600cd83ad803360d9a00cd819880336065e00cd81ef80336038600cd8048803360ad600cd82598033609fa00cd825c80336097a00cd826080336098a00cd826480336080a00cd83a180336161600cd81a2803360d9200cd859b8033602ba00cd80ed80336013600cd819a80336014a00cd844e803360fb609428063c27ec018f044f0063c000c018f0ae30063c1d6c018f04750063c11cc018f08ef0063c26dc018f0a930063c161c018f016b050f402ce001e00b3802a802ce038600b38048802ce13f600b38227802ce000600b38571802ce084600b38210802ce083e00b38212802ce0ad600b38259802ce104a00b383ad802ce0d8600b382a3802ce099600b38263802ce098600b3825f802ce097600b38362802ce085600b38214802ce088200b384ea802ce129600b38063802ce0b1a00b38411802ce055a00b384db802ce0eb200b38549802ce04fe00b381a2802ce090e00b38410802ce0e4e00b380ac802ce01fa00b3815a802ce0d0600b380a08189a00ab000f002ac024400ab09fb002ac113c00ab0ae3002ac000c00ab075b002ac1b3400ab0331002ac101400ab0423002ac108400ab041f002ac109400ab056b002ac12cc00ab04fd002ac12e400ab04bd002ac130400ab0825002ac2c2c00ab06c5002ac00f400ab00550059c0cf40167022f0059c02cc019b04410066c2754019b094b0066c208c019b02ad0066c031c019b02550066c275c019b0a930066c1c9c019b0a950066c06dc019b0aeb052f4031e039600c782208031e13f600c782278031e000600c785718031e0eb600c785438031e12da00c780d78031e151600c7813c8031e08f600c784268031e040a00c780e982a7201670ae30059c01540167033d0059c003c016704230059c10840167041f0059c10940167056b0059c12cc016704fd0059c12e4016704bd0059c1304016704c50059c13240167051f0059c1adc016709fb0059c000c0167075b0059c1b34016707250059c0b14016702c30059c0824016706c50059c11e4016700b30063c2194018f00c70066c0b04019b0a530066c29fc019b01670066c06dc12a900c7823c8031e15c600c781a08031e09b200c7823b8031e08ea00c783a18031e08e600c782118031e084200c7820f8031e084a00c782b58031e096600c7827e8031e097200c7825e8031e098200c782628031e099200c7828f8031e09d600c781998031e0d8a00c780598031e10ca00c782918031e065e00c780018031e0eb600c7802a8031e067a00c781178031e007a00c780078031e13f600c783668031e066200c782028031e104a00c783618031e0a8e00c782658031e098e00c782618031e097e00c7825d8031e09fe00c785858031e0e4a00c781618031e0fa200c784558031e09e200c7827d8031e036600c785758297a016700030059c2b8c0167075b0059c01540167033d0059c08bc0167003d0059c003c016700910059c27ec0167044f0059c108c016704210059c107c016704250059c15ac016704b30059c13f4016704b90059c12f4016704c10059c1314016704c90059c1b34016703310059c1014016707250059c0b14016702c30059c2094016700ad0059c082401670b0b0059c1b0c016704750059c11cc016708ef0059c09540167027d0059c073c016709d70059c2a5c01670a930059c169c016705870059c0d14016702b10059c11ec01670ad30059c1574016707270059c290c016702bb0059c06cc0167033f0059c2cc40167079b033340156007a0055857180156066600558007801560122005582118015608420055820f80156084a005582b58015609660055827e8015609720055825e80156098200558262801560992005584fd801560006005583ad801560d9a0055819880156080a005583928015605860055816280156104a0055805880156041200558361801560a8e0055826580156098e0055826180156097e0055825d8015609fe0055825a801560e8600558172801561616005583628015608f20055816380156130e005584a7801560bca0055800b8015600a2005580538015600a60055802a802ce013600b380598031e065e00c781ef8031e132600c7834c8031e008200c780178031e0c5e00c783188031e110200c7808d8031e104200c784dc82192016702c10059c2b8c016704230059c10840167041f0059c10940167056b0059c12cc016704fd0059c12e4016704bd0059c1304016704c50059c13240167051f0059c1c94016702c50059c0b0c016700030059c1d6c016702090059c27ec016706c50059c11e4016704770059c11d4016701cb0059c02cc018f08650063c268c018f02550063c1d64018f05a70063c2934018f05eb0063c06dc165500b380e5802ce058200b38571802ce084600b38210802ce083e00b38212802ce0ad600b38259802ce09fa00b3825c802ce097a00b38260802ce098a00b38264802ce0a3e00b3835b802ce000600b383ad802ce0d8600b3823c802ce056600b380b3802ce14a600b38543802ce03f200b383e6813ea01230ae30048c1b0c012305470048c132c012304c70048c130c012304bf0048c12ec012304ff0048c108c012304210048c107c012304250048c15ac012303f70048c0fd4012304f10048c2754065d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf82608003e098a000f800780156052a005584bc8015600b20055803080156066600558197801560cd600558408801560eb20055826a80156067a0055841180156090e005584de8015601260055854980156136e0055807e801560b1a0055841080156068a0055813f801560f520055834180156029a0a5a8007c000c001f0ae30007c1d6c001f09fb0007c003c00ab00550048c070c012300b30048c031c012300910066c06bc019b0a8b0066c0924019b01730066c1564019b01d70066c24840d910091857180246016600918197802460006009182118024608420091820f80246084a009182b580246096600918412802460d8a0091823c80246001e0091802a80246018e0091843280246022e) (ReplayFast.packedGroup 2 0x3e0006000f85718003e13f6000f83618003e0a8e000f82658003e098e000f82618003e097e000f825d8003e0846000f82108003e083e000f82128003e0ad6000f82598003e0e4a000f81628003e0586000f83628003e0856000f82148003e09fa000f83ad8003e104a000f825c8003e0412000f83668003e015a000f825e8003e0662))))
def a6 : List (Nat × Nat) := [(7,0x518278122041)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d10037c283400df04d50037c1b0c00df04c50037c132400df07710037c151c00df092b0037c249400df002b0037c2c2c00df03f70037c1dac00df00a70037c01bc00ef06d9003bc253c002d006f823c801be0d86006f8262801be0992006f83b7801be09b2006f828f801be0d6e006f8001801be0a8e006f8265801be09ba006f8015801be1616006f8392801be0586006f8216801be0856006f8335801be0a72006f8270801be037e006f80ae801be0fa206e28030c12f400c304b90030c12dc00c307250030c135400c304790030c1b0c00c304c50030c132400c3076f0030c136400c3051f0030c1adc00c300030030c151c00c304cb0030c137400c3002b0030c003c00c30b0b0030c108c00c304210030c107c00c304250030c15ac00c3042d0030c0a6c00c300870030c021400c3096f0030c1b6400c306db0030c13c400c3066b0030c10fc00c3053d0030c0fdc00c304e10030c298c00c306e30030c1dac00c301170030c0a1c1135005983928016609aa0059823c801660d8600598262801660992005983b78016609b20059828f801660d6e00598001801660a8e005982658016609ba0059801580166001e005985858016608460059821080166083e00598212801660ad600598216801660e2e005980ac8016600be0059814d80166010e005980428016600b2006184af80186097a0061836c801860db60061825c801860cd60061829e80186096e00618270801860dc600618439813c200bf0159002fc131400bf04c9002fc1c9400bf04d1002fc1b0c00bf0547002fc241c00bf075f002fc2c2c00bf0a0f002fc05440945005982628016609920059828f801660d6e0059838b8016602b2005981fc801660e4a00598268801660d86005982a380166120e005983af8016609aa005980078016600060059849a80166053e0059847a8016611be00598015801661616005984fd801660996005982638016608f20059821280166053600598040801660a02005982268016614760059835f80166032a0059822e80166065a005983b5801660216005985038016609f6005980d580166114e0af28015c003c005700030015c27ec005706c30015c151c005704cb0015c131c005704c30015c1c94005702950015c0164005704d50015c05ec005700610015c20440057002b002fc017c00df080b0037c08dc00df0a590037c1d6400df04c10037c00b400df04c50037c237c00df09350037c132400df09c70037c147c00df032d0037c1adc00df07170037c018c00df073d0037c019c00df029b0037c228c00df00850037c10f40d1d006780ac8019e098a006782648019e0e4a006782688019e0d86006782a38019e120e006783af8019e1616006785078019e02a200968031c27ec00c70271056b4017e0056005f80018017e13f6005f83928017e058a005f83618017e08f2005f82398017e083e005f80318017e0d9a005f822a8017e1292005f84018017e0a3e005f83b78017e00be0067835b8019e09b204e08031c108400c704230031c107c00c706c50031c1b0c00c704790031c109400c709150031c130400c704c50031c132400c7051f0031c1dbc00c706b70031c136400c704e10031c018c00cf005f0423400ae052a002b8030800ae1022002b8148800ae001e002b8392800ae00b2002b826a800ae02f6002b8268800ae0006002b8585800ae058a002b8161800ae08f2002b8216800ae0856002b8212800ae0846002b8210800ae083e002b8590800ae0cd6002b8396800ae0a72002b8110800ae044e002b84bd800ae0536002b80f4800ae03da002b813f800ae00ce002b84ba800ae12ee002b823e800ae0162002b8056800ae07ee002b8048800ae0412002b84e3800ae0dc2002b8049800ae0776002b817a800ae06c6002b8193800ae077e002b81c3800ae06fa002b826c800ae07c2002b8270800ae0d6e002b8242800ae078a002b828f800ae0992002b8262800ae0982002b825e800ae0972002b825b800ae096a002b8059800ae0056006f8037801de00ee00c783db8031e0cc200c782718031e142200c7809e81ab2016703dd0059c0fdc016707250059c0b14016702c30059c02bc0167000f0059c2c2c016704730059c1a0c016707990059c195c016700f90059c13dc016702870059c1b4c0167045b0059c06ac0cb5009381968024e07ee009383928024e058a009381618024e015a009380588024e015e009385858024e13f60093815e8024e00c60093829b8024e05d2009381b28024e062e009381b48024e06b2009381ab8024e013e009380558024e0286009381ee8024e0d36009381f08024e0f32009383308024e110a00938437814320123035f0048c018c0751006780018019e13f6006783928019e058a006782398019e085a006782148019e08420067820f8019e08a2006783668019e0a660067822a8019e02e2006780c28019e08ae0067822c8019e0cde065a8030c1c9400c300590030c135400c300030030c27ec00c300610033c19ac00cf071d0033c1b3400cf075d0033c019c012303a90048c11f407410061814a8018613f600618378801861016083c802cc003c00b30003002cc27ec00b30725002cc0b1400b30473002cc107c00b3044f002cc032400b300590030c20f400c30a050030c145c00c30803022a40166001e00598064801660352005984fd80166089e0059814a8016600060059815e801660e4a00598162801660d860059823c8016608e60059820f8016614ce0059822080166122a0059823f8016609820059822a80166098a0059814f8016609920059847a801660a3e005983b7801660bfa0059835b8016609b60059802a801661372005981248016612da0059815c824e200ab000f002ac000c00ab041f002ac11cc00ab0725002ac0b1400ab09fb002ac113c00ab0441002ac11fc00ab0455002ac0a7c00ab08f5002ac032400ab01a9002ac11dc00ab0475002ac2a1c00ab09a3002ac26ac00ab027d002ac268400ab0215002ac081400ab09b5002ac078c0bd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x778212801de09f6007780d5801de04ee07ca8037c1c9400df04d10037c283400df04c50037c132400df06c30037c151c00df09070037c2c2c00df02c30037c242c00df015f0037c128c00df010b0037c05441165006182028018600c2006f825e801be0972006f825b801be0e4a006f8268801be141a006f8262801be0992006f828f801be0006006f8361801be0a8e006f8265801be09ba006f8483801be0056006f8007801be1616006f8161801be0846006f8210801be083e006f8212801be0ad6006f8037801de09e2007780d2801de12be00778514801de127e0077827d801de0216007780a8801de1216007780af822ca00df04bd0037c12e400df04b70037c12d400df04050037c1c9400df) (ReplayFast.packedGroup 2 0x30c00ac00c300030030c1b0c00c305470030c132c00c304dd0030c003c00c307250030c135400c300590030c01dc00c3006f0030c0a6c00c304bd0030c01840dc900778262801de09920077828f801de0e4a00778001801de0d86007782a3801de126a007784fd801de08f2))))
def a7 : List (Nat × Nat) := [(21,0x518244082031), (42,0x3041600a90518270122041), (44,0x32e83e01800ac05182440fe041), (47,0x32e830014607f03c810407c030), (48,0x32e98d01800ac05182440fe041), (49,0x3fc1f00f106a033c1900a3), (51,0x65d060028c0fe07902080f8078038), (55,0x65d060028c0fe061024810407c030), (59,0x19741f20cf051827c122060)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76f0059c11e40167051f0059c1adc016704db0059c0164016700550059c031c01670b0b0059c026c0167012f0059c003c016701a90059c132c016704dd0059c27ec016702bd0059c0b0c016707d50059c0abc016709390059c0ae4016700b3006ac01840e7900cd800780336019200cd80d48033608f200cd836180336099200cd83b78033609b200cd828f803360d6e00cd800180336053e00cd847a80336161600cd84fd803360e4a00cd8161803360a8e00cd823980336137200cd81248033602e600cd84b3803360ab200cd83598033609c200cd84b28033615da00cd827d80336045e00cd827a80336118a08ce802ac003c00ab01a9002ac27ec00ab044f002ac000c00ab029f002ac23d400ab02bd002ac1c9400ab02c5002ac0fe400ab0b23002ac14bc00ab01cb002ac0154019b05fd0066c0924019b017304574031e001e00c7853d8031e15ee032c8059c044c016704c50059c13240167051f0059c1b0c0167012f0059c0544016706190059c282c016702a10059c03b4016702a90059c297c09f5009780078025e00060097814f8025e11ea009784fd8025e08ea009782398025e039e009784778025e13720097802a8161a00c3000f0030c016400c301a90030c27ec00c3044f0030c1c9400c306c30030c151c00c308df0030c000c00c302730030c078c00c30061004bc073c012f0a9701024018600b20061824380186000600618361801860a8e006182658018609ba006182628018609920061828f801860e4a0061846f80186001e006180d48018616560061827d8018601ee006185268018613f6006182278018616320061853e8018607f2006180648018608f2006183b78018609b2006184958018608e600618275801860d6e0061849a80186053e0061847a801860056006185858018612da00618270801860226006180768018600c2009780488025e12360097804d8025e11ce009780548025e01560097830c8025e14f208c68048c06a4012304790048c1094012304ab0048c078c012305950048c27ec012308eb0048c10ec01230b570048c2be411f1006184fd80186089e0061858c80186161600618361801860a8e0061826580186098e0061823b8018608ea00618553801860a02006181ac801860692006182918018607be006184558018610f60061847482c6a00b30479002cc1b0c00b304c5002cc132400b3076f002cc136400b3051f002cc1adc00b30003002cc151c00b304cb002cc137400b30725002cc237c00b3002b002cc003c00b30b0b002cc134400b304d5002cc016400c3073d0030c1cb400c300610048c018c012307170048c274c012304e10048c294c012303f90048c0394012301130048c18640123012f0048c128c012300950048c0a6c012302990048c0ffc012304050048c285406b1006183928018609aa0061800780186098a00618264801860a3e0061835b8018600b20061839e801860e5a006182688018608f200618361801860ede0061826c801860ee200618001801860a8e0061849a80186125600618492801860056006185858018613f60061826580186098e0061803b801860cf2006180308024606d6009182808024606b2009184c380246097a009183e280246080a0091825c80246096e0091825a80246129e0091800b80246014e00918251802460132009180b38024607ea009184d28024609c2009180e680d2200c307250030c134400c304c50030c132400c306c30030c151c00c309070030c003c00c304d50030c01dc00c307530030c242c00c309fb0030c147c00c306b70030c016400c3073d0030c000c00c309350030c19e400c3026f0030c1cb400c304250030c11e400c308df0030c125400c3076f0030c136400c3029f0030c23d400c304e70030c132c00c304dd0030c00ac00c30b0b0030c0b0c00c303ff0030c024400c3029b0030c07bc00c300930030c117400c30a450030c13a400c302610030c0184012f0167004bc1384012f09bf004bc2ba4012f0b3f004bc172c012f0099004bc0aec012f00a3004bc02ac012f010b004bc2984012f0413004bc1244012f00f9004bc0304012f02fd004bc0bfc012f0301004bc20c405f5009383928024e09aa009383968024e045e009384fd8024e058a009381328024e0486009381098024e0af6009382e68024e04aa0093810e8024e0332009382d68024e0b56009380b781762012303ff0048c1c94012304d10048c1314012304c90048c1b0c012305470048c241c012307530048c242c012309fb0048c09bc012304d50048c11e40123076f0048c13640123051f0048c1adc012308df0048c2c2c012304cb0048c131c012304c30048c1cbc012309170048c01bc012304e10048c059c012304a30048c01840123010b0048c2914012306370048c03bc135d006f84fd801be04de006f823c801be084a006f812c801be130a006f82cc801be04ca045c8030c1c9400c304d10030c131400c304c90030c1b0c00c305470030c241c00c307530030c1dc400c3092b0030c249400c30b0b0030c128c00c307bd0030c029c00c306e70030c0bf400c302ff0030c261c00c3094f000b40166001e005982128016608f200598392801660d86005982a38016611be0059826a80166092a0059826880166098a00598264801660ede0059826c801660a3e0059835b8016600060059849a80166053e0059847a80166120e005982738016609960059826e801660056005985858016613f600598263801660986005981618016608460059821080166083e005982b580166141a005983af8016600b20061803b801861216006180af8018600de0061814d801860102006180428018600c20091828080246089a0091835f8024608ba0091827480246106a00918451802460a1600918335802460972009180488024e1476009380ca8024e0636009382708024e096e009380d28024e0f2204f08048c2c2c012305950048c16440123028b0048c06540123032d0048c063c012303010048c0c6c012303dd0048c04041439) (ReplayFast.packedGroup 3 0x55802a802ce018e00b38585802ce013600b3806f802ce021600b38066802ce09b200b384fd802ce08ea00b38239802ce09c200b38543802ce016600dd82c480376054e00dd81228037609f600dd854780376151a0634806ac073c135500b38007802ce00b200b38064802ce08f200b38361802ce098a00b38264802ce0ede00b3826c802ce0a8e00b38392802ce125600b38239802ce0a3e00b38275802ce000600b3849a802ce053e00b3847a802ce11be00b384fd802ce08ee00b3823a802ce084a00b3805980356056200d5846280356150a00d583df80356092a00d581398035603c600d58468801820167002b0059c1c94016700030059c1b0c016705470059c24d4016704c50059c13240167))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0059c000c0167029f0059c23d4016709fb0059c0af4016707250059c0b14016702550059c025c016700d50059c0ae40167021b049c40156098a00558392801560d86005582a38015611be0055849580156120e0055800180156126a005582658015609ba0055802c80156005600558264801560ede0055823c801560a3e0055835b8015609b6) (ReplayFast.packedGroup 0 0x167))))
def a8 : List (Nat × Nat) := [(42,0x32e83c01580a3048820008203e), (44,0xcba0c0056028c122041), (48,0x19741fe0f8056028c122041), (55,0x7f83e41e20de06a033c17c0a3), (72,0x1fe0f807803501820b7051827c12208e), (73,0x8003fc1bc0db066830017e0ac051827c12208e), (75,0x7c03c41a80cd060828c122041), (89,0x3b583c41a80cd060828c122041)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b825e801ee0972007b825b801ee096a007b8372801ee080a007b8015801ee1616007b84fd801ee0586007b8211801ee0842007b82b5801ee00f6009b83238026e1472009b80308026e054e009b81228026e09e6009b801d8026e052e009b80d28026e09e2009b81ee8026e013600a984df802a6087e00a9806c802a60dc600a9836d802a6116200a98456802a6014200a98051802a6015200b381ef802ce10ce00b38454802ce0f0200b383258138a013703dd004dc109401370479004dc1c94013704d5004dc1254013704d1004dc2c2c013702c3004dc294401370ad7004dc1c34013702b1004dc0254013700a1004dc027c01370605004dc180c01370091004dc0a2c013703d9004dc0f2401370813004dc0a1c013705bd004dc253c013703d1004dc0a6c0fd9007b820f801ee08e6007b8001801ee0e4a007b8162801ee08aa007b814f801ee00b2007b826a801ee09a2007b802a801ee0982007b825e801ee0dca007b8202801ee0972007b825b801ee0056007b8007801ee1616007b84fd801ee0586007b8211801ee0842007b8212801ee0ad6007b815a801ee08f6007b856b801ee00f6009b80d28026e0342009b80d58026e005a009b82788026e09e6009b83868026e13ea009b804a8026e07ba009b804f8026e0216009b80a18026e0122009b804b8026e0cc6009b832e8026e076e009b807e8189a012f0b0b004bc1c94012f02c3004bc1b0c012f039f004bc0e8c012f03a5004bc1e54012f0a91004bc22f4012f0653004bc1dfc0d8100918585802460cae009183048024613ca03a2803dc1c9400f70059003dc134400f704d5003dc000c00f709fb003dc11ec00f70a51003dc088c00f702b1003dc2b5c00f70437003dc107c00f70473003dc0b1400f70455003dc095400f7000f003dc109400f70479003dc125400f70237003dc2b9400f7017b003dc015400f704c1003dc12f400f706e5003dc101400f704b9003dc12dc00f7002b003dc2c2c00f70423003dc108400f7056b003dc292c00f70ab5003dc1c3400f709f5003dc13cc00f7003b003dc15ec00f705d3003dc0aec00f70281003dc01ec012308e90048c128c012309a90048c2c240123045d0048c063c0cb5007b8212801ee08f2007b8392801ee09aa007b824a801ee1616007b8211801ee0842007b820f801ee0ad6007b8362801ee051e007b8016801ee09e2007b804a801ee07ba007b8050801ee013e007b8358801ee0516007b8438801ee0b26007b814d801ee050e007b8333801ee0cae0858801dc107c00770473001dc000c00770725001dc0b1400770455001dc27ec00770479001dc109400770243001dc086c0077045d001dc196c007705ab001dc16b40077018f001d40186083e006182398018600060061839280186058a0061822a8018613f60061823c80186085e0061821480186084a0061821c801860c8e0061851c801860cda0061812180186034a0061822e80186031e065a802cc003c00b30003002cc27ec00b30725002cc0b1400b30473002cc107c00b3044f002cc06a400b300590030c073c00c3027d0030c018400f70455003dc2a5c00f70097003dc081400f701e3003dc0764143d006184fd80186089e006180078018601920061802c80186039e006180d48018600aa006182608018604fa0061847280186097a006184ce8018609720061825b80186096a0061837280186080a0061801580186000600618585801860e4a00618162801860586006182118018608420061820f80186084a006182b5801860d8600618239801860412006182308018608be006182328018612920061823f801861206006182b98018615a60061828f801860ee2006182218018608820061821d80186055e006185268018609e200618371801860db60061804d8018607be0061805180186014a006183148018610ce006183a7818c200b309fb002cc113c00b30003002cc1c9400b302c5002cc0b0c00b30477002cc11cc00b3041f002cc016400c302090030c11fc00c3057d0030c07f412050059802a801660982005980078016601920059836c8016613f60059822780166097a00598372801660056005980018016616160059839280166058a0059823c8016608e60059821280166083e0059822a8016600b20061813c8018608f60061847980186019a006185348018603c6006180ee8018603b20061815d801860e0e0061836d80186112606dc802cc016400c3000f0030c01ec00c301e30030401ee00aa007b8260801ee097a007b8372801ee12da007b8371801ee07be007b8243801ee07f2007b8007801ee0192007b836c801ee080a007b8015801ee0006007b8142801ee1616007b857e801ee14aa007b836d801ee115a007b804d801ee0146007b8319801ee13be09e68030c25b400c300590030c003c00c300030030c107c00c304730030c1c9400c302c50030c115400c3029f0030c23d400c300c90030c06a400c309fb0030c113c00c300550030c130400c304bd0030c1b9400c304050030c11e400c304250030c12ac00c30b190030c024400c305950030c164400c306dd0030c23dc00c306db0030c22b400c302870030c0a2c00c303e10030c21ac00c3007b003a40166001e0059800180166083e00598239801660e4a005981628016608aa0059814f8016611ea005980648016600aa005982608016605360059845880166019a0059804882bf200ab000f002ac000c00ab06c3002ac151c00ab04cb002ac131c00ab04c3002ac1c9400ab0479002ac131400ab08df002ac24d400ab04c9002ac147c00ab076f002ac1adc00ab04d9002ac136c00ab0059002ac032400ab00b3002ac138400ab00c7002ac015400c3029b0030c033400c30061006ac1cf401ab0afd045140336035200cd84fd80336089e00cd80018033608f200cd82128033604f200cd823d80336088a00cd84798033614d200cd810280336039608f08063c1adc018f000f0063c1b0c018f04790063c1094018f02c10063c294c018f01670063c21dc09f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9f004bc0284012f09fb004bc1b0c012f03dd004bc0244012f03d7004bc026c012f040f004bc1924012f05c9004bc2844012f02b5004bc13ec012f0895004b402a613ea00a98585802a6084200a98211802a6083e00a98362802a6051e00a98212802a610b200a9833180ee2013700a7004dc0284013704c1004dc1b64013704bd004dc12e4013704b7004dc12d401370b0b004dc27ec01370725004dc0b0c013702a7004dc09a401370605004dc180c0137028b004dc0f24013709c3004dc23dc1299007b8007801ee084a007b823c801ee0e4a007b802c801ee09aa007b824a801ee083e007b8239801ee0006007b8162801ee08aa007b802a801ee0982007b8572801ee0db2007b811b801ee02f6) (ReplayFast.packedGroup 2 0x4bc0b04012f04c1004bc12f4012f06e5004bc1014012f0b0b004bc00b4012f0095004bc0544012f0725004bc1344012f09f5004bc1b64012f04b9004bc12dc012f0423004bc1084012f041f004bc1094012f056b004bc13c4012f010b004bc02a4012f0087004bc2b6c012f061f004bc0aec012f0911004bc050c012f))))
def a9 : List (Nat × Nat) := [(29,0x1bc0dd06a03401460a004f827012208e), (42,0x65d056028c122041), (44,0xc1056028c122041), (48,0x4001e80f106f03501780b8051827c12208e), (61,0x8003c41a80bc056028c122041), (72,0x11807c03801900a301c006402c014), (75,0x65c08083f81f00ec07003201800bc05702b0146098026010406001d), (84,0x16007f03801900a304001f809e019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59001ac1344006b001f001ac0a4c006b09d3001ac02cc006b0151001ac04bc006b00a7001ac0294006b04d5001ac0154006b04c1001ac12f4006b04b9001ac12dc006b04b5001ac1b94006b002b001ac000c006b0b0b001ac0b0c006b06c3001ac11e4006b00c7001ac0104006b00cd001ac00d4007f051f001fc1dbc007f06b7001fc1364007f073d001fc1384007f015d001fc22fc007f0943001fc00fc016f08ff005bc036c1115003f8392800fe058a003f8161800fe0d86003f800b800fe0c76003f805b800fe0832003f83af81882006b0003001ac00ac006b0725001ac0164006b04d1001ac007c006b00b3001ac04bc006b0293001ac274c006b0055001ac1304006b04bd001ac1b94006b04b9001ac12dc006b04b5001ac0294006b00a7001ac031c006b0041001ac0334006b003f001ac27ec006b0405001ac01ec006b044d001ac156c006b000f001ac11e4006b0475001ac11cc006b0425001ac108c006b0421001ac107c006b08e1001ac2524006b094f001ac138c006b098d001ac18ec006b0035006ac1b8c01ab06db006ac1c4c01ab01e5006ac225c0b1500cd8392803360d8600cd823c8033608ee00cd823a8033608e600cd8206803360d6a00cd83b88033605f200cd81778033605ea00cd826c803360dd200cd80728033602ba00cd826f8033609d600cd830c80336021e04ec8063c1c94018f04d10063c0a4c018f09d30063c1354018f04050063c2c2c018f06c30063c11e4018f04770063c11d4018f04730063c0374018f06150063c1034018f06b50063c1dc4018f02f90063c0bd4018f08ff0063c036c018f04d90063c1ba4018f088b0063c1fd4018f04df0063c13b409d5007b8149801ee0982007b825e801ee0972007b825b801ee096a007b8372801ee0dba007b847b801ea0167001f0059c1c94016700590059c1354016700550059c1304016704bd0059c1b94016704050059c12e4016704b70059c00ac0167000f0059c000c01670b0b0059c0b14016704230059c10840167041f0059c10940167056b0059c11e4016700990059c128c0167003b0059c0a5c016703f70059c0b0401670a550059c1c1c016706f30059c13c4016701ab0059c1f2c1141007b8052801ee014e007b8055801ee012e00dc801dc12f4007704b9001dc12dc00770b0b001dc108c00770421001dc107c00770425001dc15ac00770099001dc24fc007703f7001dc1b6c0077083902784007e0e4a001f802c8007e09aa001f82688007e00aa001f82608007e097a001f825c8007e096e001f825a8007e0dca001f82028007e0056001f80078007e1616001f84fd8007e0846001f82108007e083e001f82128007e0ad6001f85728007e046e001f836c8007e018e001f80528007e014e001f80558007e019a001f801d8007e089a001f82298007e0dba001f847b8007e09e6001f804b8007e01ba001f803d8007e0d4a001f84168007e0562001f856d8007e003e00b380598035609c600d581268035604da00d5829d803560b3200d580f781b6a007700cd001dc031c00770151001dc029c007700a5001dc0154007704c1001dc003c00770ae5001dc1b6400770725001dc0164007704d5001dc08dc0077017b001dc1344007704bd001dc12e4007704b7001dc12d4007706e5001dc10140077002b001dc000c007702c5001dc0b0c007706c3001dc11dc00770475001dc108c00770421001dc00ec01ab0457006ac116401ab0209006ac117c01ab0949006ac2bc401ab04b1006ac145401ab0771006ac1d9401ab00d5006fc23dc01bf00dd006fc0ac401bf0adb006fc0934045100dd839280376058600dd84c4803760796094c806ac1c9401ab04d1006ac252401ab06c3006ac0a8c01ab0753006ac147c01ab06b7006ac0b1401ab0463006ac118401ab09fb006ac2c6401ab0adb006ac1cf401ab015f006ac187c01ab02bb006ac1a1c01ab0275035c4033600aa00cd826080336001e00cd8572803360db200cd80018033613f600cd839280336058a00cd816180336084200cd821180336083e00cd836280336051e00cd821280336010e00cd803f803360dba00cd822680336163200cd801d8033610b200cd81048033608fa03ae8063c0154018f04c10063c12f4018f00c70066c003c019b0ae50066c1b64019b00590066c1b94019b04050066c00ac019b00030066c2c2c019b09fb0066c1c94019b02c50066c0b0c019b04210066c108c019b041f0066c1b14019b028f0066c1094019b00990066c1dac019b007f0066c1b74019b044d0066c2c64019b003b0066c2164019b02090066c11f4075d00c781fa8031e134a00c780e681b8a016704b90059c12dc016704b50059c2c2c016704250059c108c016704210059c107c016700a50059c029c016700ab0059c1a940167082d0059c1dd4016700970059c2534016704e30059c0ac40167002f0059c15340dc5009781ec8025e07b60074803dc01fc00f70725003dc134400f70405003dc2c2c00f709fb003dc0b0400f70271003dc128c00f70adb003dc029400f700a7003dc02ac00f7082d003dc253400f703d9003dc0f6c00e9003b84fd800ee083e003b8239800ee0006003b8392800ee058a003b822a800ee04aa003b8007800ee084a003b823c800ee00b2003b826a800ee092a003b802a800ee0982003b8572800ee0db2003b811b800ee02f6003b825e800ee0dca003b8015800ee1616003b803d800ee0582003b804b800ee034a003b8474800ee13b2003b8251800ee0dc6003b8052800ee0136003b801d802ce014200b38109802ce0ba600b38584802ce050200b3833f81b72014304790050c10940143045d0050c063c0cb5009b81248026e02e60526804bc27ec012f0271004bc09d4012f027b004bc0954012f029f004bc1c94012f0059004bc1354012f0237004bc003c012f0ae5004bc0154012f04c1004bc12f4012f04b9004bc12dc012f002b004bc000c012f0423004bc1084012f041f004bc1094012f056b004bc025c013704f3004dc068415d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3f836c800fe0e5a003f84e6800fe0166003f80a8800fe025e003f8051800fe097a003f825c800fe096e003f8372800fe0056003f8001800fe13f6003f8162800fe08f2003f8239800fe085e003f8216800fe0856003f8212800fe083e003f82ad800fe089a003f80f4800fe03aa003f829c800fe0576003f80df800fe0dc6003f801f801060992004184978010612920041836b8010608aa00418020802de077600b781df802de09b200b78270802de0d6e00b783e7802de0c3e00b78160802de14aa00b7843b81c1a008303f50020c273c008309cd0020c108c008304210020c107c008304250020c15ac008300e50020c1f24008307e30020c13c400830a49052a400fe00aa003f8260800fe097a003f801a800fe0db2003f8216800fe0856003f8392800fe00b2003f826a800fe001e003f80f4800fe0a72003f80df800fe0dc6003f81fa800fe13f6003f8226800fe0ab6003f8217800fe03aa003f815d800fe09a2003f84e7800fe003e003f8396800fe139a003f8372800fe080a003f8015800fe1616003f8361800fe08f2003f828f800fe0ede003f835b800fe09b2003f839e800fe09c2003f80ae800fe0cce003f84fa800fe01ae003f83af800fe0356003f843e800fe145207fc801ac02cc006b001f001ac1c94006b0059001ac1344006b0055001ac1304006b04bd001ac1b94006b0405001ac00ac006b000f001ac27ec006b0293001ac274c006b007b001ac1134006b0b19001ac1c94006b) (ReplayFast.packedGroup 1 0x3f8392800fe00b2003f8268800fe139e003f800f800fe09aa003f8007800fe00aa003f8260800fe006a))))
def a10 : List (Nat × Nat) := [(15,0xf1056028c122041), (26,0x1580a3048810407c02f), (29,0xc6814007f830014609f02080f8078030), (31,0x1760ac051824408203e), (61,0x19702820ba056028c0dc04f01f00f006002f), (75,0x4e817403e01e00ec054013), (77,0x1fa0cd05e0274132091), (80,0xde06d03501460a004f827013208e), (89,0x2800ac051824408203e), (102,0x5c01fc0f0064028c0dc06a0278104060013)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73d001fc0574007f0547001fc24d4007f04c1001fc117c007f02a3001fc155c007f002b001fc2c2c007f06d9001fc021c007f0123001fc00fc008304d10020c1354008304a30020c1d7c00830af10020c042c008301510020c1884008307650020c187c008300e90561400fe0db2003f8091800fe010e003f80ae800fe097a003f84fd800fe08a2003f8392800fe058a003f823f800fe052e003f8230800fe14ce003f8406800fe0876003f80fe800fe0dc6003f836d800fe115a003f82e3800fe0276003f815d800fe10f2063c801ac1c94006b0003001ac1b0c006b0547001ac27ec006b001f001ac1b34006b0935001ac1304006b04bd001ac12e4006b04b7001ac11e4006b041f001ac11cc006b02c5001ac1154006b0949001ac1dbc006b04d9001ac10b4006b0429001ac1144006b0929001ac147c006b06b7001ac1384006b047f001ac117c006b0461001ac1164006b0457001ac00ac006b000f001ac2c2c006b0423001ac1084006b0425001ac15ac006b0b19001ac1b74006b0035001fc00fc008306d90020c0104009701a90025c299c00970a890025c2034009704430025c10ec009701f30025c15dc009706e30025c19cc009701630025c13c4009704810025c1d9400970a6d0025c0454009704830025c21cc0097012f0025c19540097024d01ce401060e4a00418001801060d86004182a38010613f60041800f801060d9a0041849a8010609820041800780106007e0041836c8010608a20041858c801060dba0041801a8010607fe0041823c80106083e0041823980106058a0041822a801061292004183b78010609b20041821680106085200418494801060a3e0041835b8010609c20041823f80106052e0041822f80106054600418015801061616004181618010609a20041826a801060a6e004183a28010615e20041808580106025e004183b28010601d2004180b3801060ea60041832a801060c6e0041844380106017e039a801fc1c94007f00c9001fc1cb409a900358392800d6000600358361800d60a8e003584fd800d6003e00358366800d6126a00358260800d6001e00358216800d608560035814d800d600fe0035836c800d602f2003580dd816e2003f000f000fc27ec003f0725000fc0154003f04c1000fc0164003f04d5000fc00d4003f001f001fc1cb4007f06d9001fc01fc007f06dd001fc11341631001f801a8007e0536001f800f800fe0e4a003f802c800fe09aa003f8268800fe00aa003f8260800fe097a003f8372800fe080a003f825c800fe096e003f8015800fe001e003f8001800fe1616003f84fd800fe139e003f8211800fe0842003f820f800fe084a003f82b5800fe0d8a003f8147800fe085e003f8216800fe0856003f84e6800fe007e004180208012e0146004b82ad8012e089a004b80ea8012e1476004b80ca8012e0576004b82798012e014a004b82788012e11d2004b84b78012e12be004b829c8012e077e004b842c8012e0772004b81f68012e037e004b802581b8a014b07250052c1344014b09f50052c0a6c014b0b0b0052c10bc014b042b0052c0fdc014b03dd0052c0254014b009f0052c042c014b01510052c02a4014b063f0052c0214014b02b70052c1b6c014b07290052c0744014b043f0052c0a1c012100a380208028e0e4a00a3802c8028e09a200a384e78028e003e00a384e68028e006a00a3814d8028e09aa00a3802a8028e098200a3825e8028e0dca00a382028028e005600a380078028e000600a385858028e084200a382118028e083e00a383628028e051e00a382168028e084a00a3836e8028e138a00a384d88028e00fa00a380408028e0a7a00a384af8028e077e00a3842c8028e077200a383718028e167e004a8020c00d40083029b0020c003c008307250020c0164008304d50020c05ec008300030020c27ec008302c50020c06ac008302350020c092c008307090020c1bfc00830a290020c117c008308a70020c2bbc008305c50020c1afc0083018d04d8400fe003e003f8392800fe00b2003f826a800fe09a2003f8007800fe0582003f8383800fe03560a4a801ac007c006b0725001ac0164006b04d5001ac1344006b0055001ac1304006b000f001ac00d4007f06d9001fc1cb4007f003f0020c0b04008307070020c06ac1495003f8020800fe00aa003f801f8028e0dba00a383928028e00b200a382688028e139e00a3800f8028e09aa00a380078028e098200a3801a8028e0db200a383968028e139a00a380598028e02a200a380a18028e025e00a380558028e014a00a3825e8028e0dca00a382028028e005600a380018028e058600a3845f8028e0a5a00a380518031e0f2a00c781d28031e008600c781cd8031e018e09428021c1f6c00870043006ac051c01ab03e300394031e000600c781d28031e0e4a00c782688031e005600c780078031e161600c7805b8031e074600c7806380356073e00d584fa8035601d2088a8063c27ec018f04790063c1094018f0277043b402de0e4a00b78161802de0d8600b781fc802de026e00b78357802de0ebe06208051c0104014707250051c0164014704d10051c273c0147001f0051c13540147000f0051c0154014704c10051c00d4014706d90051c1cb4014709cd0051c02cc0147012f0051c12f4014706e50051c00ac014702c30051c11dc014704750051c0394014707d50051c1f8c014706190051c046c014706e30051c0ab4014701130051c043c0147095d0051c1c5c09dd0041802a80106007e0041836e801060e4a0041802c8010609a2004184e780106003e0041826a80106001e0041826080106006a0041836c801060e5a004184e6801060166004180a8801060006004181628010605860041823c8010608ee0041823a801060776004181d080106077e0041826c8010608fa004180568010609c2004181d4801060d6e004183e780106008200a3830f8028e029200a380a38028e142200a383d0813ba0083000f0020c11e4008304250020c0b0400830a550020c21dc0e0d) (ReplayFast.packedGroup 3 0xf81628003e0d86000f823c8003e08e6000f82168003e0856000f82148003e083e000f80078007e0056001f800f800d608a200358366800d612520035822a800d608be003584a4800d608fe0035828f800d60ede0035814b800d60d6e0035826c800d609c20035801a800fe0e7a003f80ae800fe007e004180648010602f2004180dd8010609a20041826a801060b72004182c180106139a00418578801060536004180f480106055e004183e182d22007f0479001fc1b0c007f0725001fc107c007f0473001fc000c007f02c5001fc27ec007f001f001fc1b34007f0455001fc2524007f076f001fc1364007f042d001fc10a4007f0451001fc24a4007f051f001fc1adc007f04e1001fc00d4007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b819c800ae09ae002b800f800ae0722002b803b800ae0356002b81cb800ae1576002b80a98282a003f06c3000fc151c003f0725000fc241c003f04c5000fc1324003f075f000fc147c003f00e5000fc2c2c003f02c3000fc22ec003f08b3000fc04d4003f08c9000fc1ecc003f011b04b44003e0006000f85858003e13f6000f84e78003e0e4a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b8264800ae0ebe002b84fd800ae0006002b8403800ae0d9a002b8265800ae098e002b8281800ae097a002b8372800ae08f2002b81ca800ae09b2002b81c6800ae15c6) (ReplayFast.packedGroup 0 0x2b8392800ae001e002b8269800ae0d86002b82a3800ae0dbe002b8483800ae098a))))))
def a11 : List (Nat × Nat) := [(7,0x28c122041), (15,0x75632e828c10007f03881b80c204f02480f806002d), (21,0xc0051824410007f03881b807c030), (33,0x4e82580ba03f81c40d603e01e00ec06002d), (91,0x35785f82f00a304001fc0f206e033813c08203e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf000fc2aa4003f09fb000fc113c003f0725000fc134c003f0003000fc2b8c003f06c3000fc151c003f04cb000fc0b14003f0479000fc2564003f004b000fc1314003f08df000fc24d4003f04dd000fc1324003f06cd000fc147c003f076f000fc1adc003f04fb000fc1364003f0069000fc09e4003f047b000fc2aac003f055d000fc0a54003f01cf000fc072c003f04e1000fc23c4003f015b000fc007c066100698262801a609920069828f801a60d6e00698585801a6153607168025c0afc009709fb0025c113c009707250025c003c009704d30025c135c009700030025c2b8c009704230025c10840097041f0025c10940097056b0025c12cc009702c50025c11cc009704c10025c12f4009704b90025c13f40097017b0025c06a40097004b0034c01a400d70aab0035c080c00d704430035c14c400d705af0035c08bc00d7021f0035c115400d705950035c115c160500698025801a615c600698211801a608420069820f801a6084a006982b5801a6096600698260801a6097a0069825c801a609fa006980d4801a6096e0069801f801a60db200698392801a6001e00698269801a61552006984ac801a6057e006984fd801a6089e0069826b801a6000600698162801a605860069814a801a6039e006980e3801a6039600698372801a60dc6006981ef801a600b20069836d801a6115a006981f7801a600d2006b8160801ae04f2006b80fd801ae08fe006b83f4801ae050e006b8499801ae0746006b81de801ae0fde0b108034c0f7c00d301a90034c1c9400d3000f0034c135c00d3017b0034c12d400d302bf0034c2aa400d309fb0034c113c00d3003f0034c134c00d300030034c2c2c00d304230034c108400d3041f0034c109400d3056b0034c11dc00d3051d0034c10d400d304430034c111400d30a690034c13c400d3046b0034c19c400d30af70034c13cc00d300690035c2c4400d7013b0035c2b8400d7087b0035c279400d703a10035c1f7c073d00698204801a607de00698585801a6084600698210801a600e2006983c0823b200b309fb002cc113c00b30aad02524015608020055825e801560dc60055825c80156096e0055825a801560db200558392801560ada005583d38015607de005581f0801560a86005584828015600a6005580388015600f2005584188015600d60055803a80156079a08128025c2b8c009704230025c10840097041f0025c10940097056b0025c12cc009704c10025c12f4009704b90025c13f40097003f0025c1b64009702bf0025c1c940097000f0025c134c009700030025c0b0c009701dd0025c0764009706db0025c1b74009703e10025c012c00ab0295002ac073c00ab01c7002ac072c00ab08f7002ac1b9400ab06e3002ac22b400ab06a1002ac2bfc00ab0401002ac0f7c00ab07d9002ac0fbc00ab0053002ac01e400ab0073002ac215c00ab0415002ac106c00ab088d002ac264400ab03a1002ac04441285004b85718012e0846004b82108012e083e004b82128012e0ad6004b82598012e0982004b825e8012e0972004b827e8012e03b2004b836e8012e03ba004b836d8012e0352004b83928012e001e004b826b8012e02f6004b801f8012e0db2004b84fd8012e089e004b80018012e058a004b82398012e1556004b80208012e0dc6004b80258015603e20055823f8015608aa0055836680156045e0055847b801560dca005582d58015608020055814082412009701a90025c003c00970aab0025c0104009707250025c135c0097017b0025c27ec0097044f0025c000c009702c50025c11dc009704730025c10840097041f0025c2a84009702010025c1554009704350025c16bc0097022f0025c1154009704590025c11840097067102e34010613f60041822780106001e004184968010604fa096c801fc1c94007f000f001fc134c007f04d7001fc2c2c007f0ae3001fc108c007f0421001fc107c007f0425001fc15ac007f04b3001fc10b4007f042b001fc05f4007f003f0020c0324008301c30020c2aa4008309e90020c13f400830aab0020c16e40083033f0020c27d4008303450020c2744008304b90020c0d0c0083029b0020c12f400830a9b0260400fe0e4a003f8007800fe09ae003f80be800fe0cd6003f8269800fe0006003f8571800fe13f6003f8361800fe0a8e003f8265800fe098e003f8216800fe0856003f836f800fe0a06003f819c800fe071a003f8403800fe0726003f8262800fe1256003f825e800fe0e5a003f8072800fe0d9a003f8264800fe113e003f8372800fe0732003f801a800fe007e0041814d801060b720041814a80106037e004181a5801061546004180208012e07de004b81fd8012e12be03048020c04d4008301290020c000c0083000f0020c0e34008301170020c27ec008308070020c1b34008306c30020c151c008304cb0020c131c008305030020c12f4008306e50020c0f7c0083029b0020c1c94008304d30020c1b7c008309070020c1314008304c90020c1d7c008304d70020c08bc00830b050020c2b8c008303390020c2c2c008302c30020c1334008307c90020c1a640083062d0020c0c14008300c10020c02f4008301a50020c257c008307e10020c01b4008300690020c0e44008306950020c1e8c0e11003f8392800fe001e003f826b800fe0cd6003f8571800fe0672003f8396800fe006a003f8269800fe0d86003f82a3800fe0dbe003f8483800fe098a003f8264800fe0732003f83af800fe0726003f8495800fe113e003f8001800fe100e003f8117800fe13f6003f8366800fe02fa003f8585800fe0996003f8263800fe085a003f8215800fe0056003f814a800fe107e003f82dc800fe138e003f8408800fe12f6003f80f4800fe03da003f818f800fe060a003f813f800fe0da2003f81bb800fe07ba003f81f0800fe07e2003f8552800fe029a003f80a7800fe0cc20730801ac003c006b0399001ac0e4c006b0ae3001ac0ce4006b06df001ac1c94006b04d7001ac0554006b06f3001ac01dc072d) (ReplayFast.packedGroup 3 0x6c50036c0a3c00db0b510036c1b6c00db00550036c2c6400db03bf0036c216400db02f90036c0f0c00db0a9f0036c02c4129d0055826080156097a00558372801560dba0055847b8015200d701cb0035c073c00d702950035c003c00d70aa90035c1c9400d704d30035c000c00d70b0b0035c1b0c00d705470035c132c00d704790035c131400d708df0035c241c00d709350035c137400d704c90035c147c00d7076f0035c1adc00d704fb0035c136400d7073d0035c242c00d707530035c138400d7004b0035c1c5c00d701130035c03dc00d701610035c186400d70135031b4012e13f6004b81398012e089e004b83928012e058a004b823d8012e088a004b84f78012e0aba004b813282912003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f0036c01ac00db04c10036c12f400db04b90036c12dc00db04b50036c2b8c00db04230036c108400db041f0036c109400db056b0036c12cc00db04fd0036c072c00db06e30036c00fc00db06d90036c071c00db01cf0036c062c00db02950036c003c00db0aa90036c27ec00db044f0036c1c9400db04d30036c000c00db02c50036c0b0c00db) (ReplayFast.packedGroup 0 0xdb))))
def a12 : List (Nat × Nat) := [(15,0x1820a304881fc0dc03e), (26,0x1fc0f0060028c122081), (31,0x2bc146091), (32,0x1f00c1054828c140091), (37,0x1fe0f907803801a80cd06403041500a3), (42,0xcb80ba05702b01500a303700f806e030), (44,0x7f030417c0b7058828c140040), (52,0x65d07c028c0fe06e030817809e03e), (53,0x19741820b105182440fc06e), (54,0x3e01820b105182440dc03e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418483801061616004183a98010601ee0041824c80106026a048c800fc00fc003f000f000fc000c003f09fb000fc113c003f0aa9000fc0104003f001f002ec0a6c00bb005d0035c01b400d700710035c0a5400d7018b0035c071c00d700730035c028c00d704a50035c147400d704350035c110c00d704450035c029400d7006b0054c02a4015704c10055c1a14015706d90055c1b6c01570089036e402a6161600a98210802a6084600a9820f802a60d8a00a98147802a6084a00a981df802a610b200a981dc802a6102e00a981e1802a6062600a980b0821ca014b09fb0052c113c014b00410052c007c014b029b0052c003c014b00a30052c1474014b04450052c110c014b00710052c062c014b04a50052c0a54014b006d0052c2aa4014b003f0052c1c94014b04d30052c000c014b0b0b0052c1b0c014b05470052c132c014b04790052c2bec014b04c10052c1314014b04dd0052c1324014b051f0052c1dbc014b06b70052c13ec014b04d90052c1c5c014b090b0052c2a44014b04e10052c055c014b07e10052c04d4157100a380388028e052a00a380368028e008200a3800f8028e001e00a385548028e007e00a383928028e09a600a384fd8028e0d8600a382a38028e08f200a381608028e04e600a3813c8028e155a00a380518029615f600a5826080296098a00a5848380296099200a5828f802960ede00a5835b8029609f600a5826c802960e2e00a5848580296165200a5827080296026a0ab88051c01c4014701fb0051c27ec014702790051c09cc014702c10051c071c014702950051c01b40147005d0051c01040147001f0051c0a6c0147000f0051c2aa40147003f0051c1c94014704d30051c000c014704210051c108c0147041f0051c1b140147028f0051c1094014709450051c0efc014708590051c206c014703b90051c205c014703c30051c0da4014700e90051c044c01470adf0051c04a41065007384fd801ce089e00738392801ce058a0073823b801ce08e60073820f801ce08aa007382be801ce08fe007380fd8240a00e300410038c007c00e3003f0038c003c00e300030038c2b8c00e309fb0038c1c9400e302c50038c1b0c00e305470038c11cc00e3041f0038c2aac00e300710039c09cc00e700730051c1154014709350051c1d6c014709490051c1304014701a90051c2d440147051f0051c2bec0147073d035b401ce00820073800f801ce0536007384fd801ce089e00738392801ce001e0073826b801ce000600738210801ce083e00738366801ce045e007380398028e02f600a380d48028e0b5e00a382988080a00e709fb0039c01c400e702730039c0b0400e7000f0039c2aac00e7006d0039c017400e70aa90039c00fc00e707250039c134c00e700030039c2c2c00e70ae30039c108c00e704210039c107c00e704250039c15ac00e704b30039c1b1400e704790039c209400e708650039c0ccc00e7033f0039c0d0c00e706bb0039c0d1400e706ed0039c126c00e700f70039c04d40d2500718007801c6155600718036801c600ba00718020801c6003e0071814d801c61552007184fd801c6089e0071801f801c6000600718585801c615c600718211801c608420071820f801c6084a007182b5801c6096600718362801c608f200718550801c60d52007180d4801c60eb600718412801c610ca007181a1801c60e4600718197801c6104600718366801c60dda08728036c017400db00410036c007c00db029b0036c003c00db00030036c2b8c00db09fb0036c11d400db04730036c073c00db027d0036c2aac00db06a90036c161c00db01a90036c23bc0eb5005d802080176003e005d814d8017613f6005d822780176001e005d80018017608ea005d8239801760396005d8220801761296005d8555801760a3a005d813e8162a008309fb0020c113c0083003f0020c1c940083000f0020c134c008304d70020c000c008302c50020c11d4008304730020c0ac4008309d10020c274c008302730020c073c008302370020c169400830aab0020c161c00830ad70020c110408fd001f80078007e1552001f801f8007e0e4a001f82698007e09ae001f80018007e1616001f84fd8007e0d86001f82a38007e0996001f823c8007e003e004180368010615560041802080176098a005d846f80176120e005d849a8017609ba005d8264801760d9a005d828f801760ede005d835b8017609f6005d826c801760e7a005d838b801761216005d83a98017604e6005d856b8017601ee005d84b68017609c2005d83768017602c2005d824680176026a0ab88020c003c0083006d0020c2aac00830aa90020c27ec0083044f0020c00fc008307250020c134c008304d70020c000c00830ae30020c108c008304210020c107c008304250020c15ac008304b30020c0b14008306c30020c11e4008304730020c1304008304bd0020c1b64008304b90020c13f40083017b0020c06a400830041002ec1b8c00bb0071002ec115400bb0765002ec0a8c00bb0949002ec11fc00bb080d002ec1d4c00bb051f002ec1dbc00bb0443002ec14c400bb06b7002ec136400bb0a91002ec16bc00bb0237002ec2c2c00bb0a21002ec138400bb048d002ec017400e701610039c04d415bd00718260801c6097a00718007801c600da00718555801c615c600718211801c608420071820f801c6084a007182b5801c609660071825c801c609fa007180d4801c6008200718371801c616a20071836d801c60e4a0071826b801c602f60071801f801c60db2007184fd801c6089e00718001801c60d9a00718117801c60dca007182d7801c600ae00718298801c600aa007180ec8080a00db001f0036c003c00db0aa90036c27ec00db044f0036c000c00db0ae30036c108c00db04210036c107c00db04250036c15ac00db04b30036c1c9400db02c50036c11cc00db01cf0036c072c00db006b0036c130400db04bd0036c12e400db04fd0036c01b400e302790038c11ec00e304450038c234c00e308990038c23c40ab9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4cb0015c131c005705030015c12f4005706e50015c0e4c0057005b0015c1b7c005707250015c134c005709870015c135c0057022f0015c2b8c005703390015c05ec0057038d0015c2c14005701130015c0104005703910015c06ac00570a170015c1c2400570abb0015c0e64005700350015c0a94005701450015c00ac00bb05c1002ec0a6c00bb0139002ec229c14490041800180106001e0041800f80106071a004180898010608420041821180106083e0041836280106007e0041821280106108a004184fd80106100e00418366801060d86004182a380106099600418263801060a060041825e801060dca0041802d801060e4a004182698010601ca0041836f80106098a0041826480106130e) (ReplayFast.packedGroup 2 0x1060536004182108010608460041820f801060d8a0041800780106007e0041821280106003e00418422801060e5e0041855e80106011203768015c1084005704230015c107c005706c50015c003c0057003f0015c10940057001f0015c2114005709fb0015c000c005708070015c1b34005706c30015c151c0057))))
def a13 : List (Nat × Nat) := [(15,0x304146091), (21,0x78028c122079), (32,0xff07c828c12203f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51f0002c1adc000b04790002c0e54000b04d90002c1b0c000b05470002c132c000b04c70002c140c000b04bd0002c000c000b08290002c1c94000b04d50002c10b4000b042b0002c0a54000b09ff0002c14e406d9000385858000e0d86000382a38000e0996000382638000e0842000382118000e083e000383628000e0e4a000382128000e0006000580078001609a60005801f80016003e0005836f800160a06000581c680016108a0005826280016120e000584c38001609920005801a800160732000583af80016000a002b81cb800ae0056002f81c8800be161e002f8485800be02ae002f814d800be15f6002f8046800be13ba002f8347800be060a002f821e800be10fe034a8015c00ac005f0ae30017c003c005f001f0017c0ce4005f07250017c134c005f04d70017c27ec005f01ab0017c09ec14950005800f80016001e0005801a80016073200058015800160d86000582a3800160e4a0005836f80016124a000582108001608460005820f800160d8a0005801f80016084a000584228001609a60005817680016099600058263800160a060005825e8001609720005825b80016096a000584a78001612560005823980016098a00058264800160a3e000582758001613f60005800180016100e00058366800160dca000584c38001608f2000581ca8001609b20005826b8001615c60005819c8001602f60005846f80016071a000585828001616160005823d8001600ee0005813a80016137e000581a58001607be0005802b8001613b6000581bb80016087e00058030800160532000582268001608a60005836880016063e00058045800160f4a00058380800160ec20005827180016009e000580298001600f2000580178001601760005800280106127a0041834c801060d2e00418182801060a920041814380106034a004181458164a006b002b001ac1b0c006b0547001ac1c94006b000f001ac007c006b06df001ac2494006b0421001ac108c006b041f001ac1b14006b003f001ac1094006b0845001ac134c006b02ed001ac132c006b04c7001ac140c006b04bd001ac12e4006b04b7001ac12d4006b094f001ac27ec006b0003001ac201c006b06cd001ac1b94006b08df001ac2c14006b0ae3001ac0ce4006b04d7001ac018c006b0259001ac2b04006b0041001ac01bc006b055f001ac26fc006b0ab1001ac07bc006b02ad001ac0d2c006b0053001ac20cc06ed002b8361800ae0a8e002b8392800ae001e002b800f800ae0dbe002b8492800ae0842002b8211800ae083e002b8362800ae007e002b8212800ae108a002b8269800ae05da002b8265800ae098e002b8281800ae097a002b825c800ae096e002b825a800ae129e002b8483800ae11be002b8262800ae0992002b8273800ae13f6002b8001800ae100e002b8366800ae0dca002b84c3800ae1256002b81c6800ae15c6002b819c800ae09ae002b8585800ae0726002b8072800ae00b6002b8015800d6072e0035803b800d60ea60035801a801460cf200518020801460da2005184fe801460f4a005182008014602120051803c8014600ba005182488014600a2006b8274801ae0826006b82088129a00a3000f0028c007c00a3006b0028c0c1400a306c30028c151c00a304cb0028c131c00a305030028c12f400a304b90028c12dc00a304b50028c0bb400a304210028c108c00a3041f0028c1b1400a3003f0028c109400a308450028c27ec00a3002b0028c0e5c00a300030028c201c00a300350028c19e400a306d10028c1b7c00a304c50028c132400a307250028c249400a304d30028c261c00a306cd0028c1b9400a303930028c016c00a3094f0028c24ac00a300410028c27f400a3004f0028c014400db04010036c0e3400db0b050036c2b8c00db03390036c135c00db0b0b0036c26bc00db02650036c28ac00db01970036c212400db028b0036c0c7c00db08810358401ae0d86006b82a3801ae0996006b8263801ae001e006b800f801ae0a06006b825e801ae0972006b825b801ae096a006b8176801ae0842006b8211801ae083e006b8362801ae007e006b8212801ae108a006b84fd801ae0056006b81cb801ae0006006b8403801ae006a006b833c801ae0da2006b836f801ae098a006b8264801ae0e4a006b8492801ae09a6006b84c3801ae0d9a006b8372801ae0726006b802d801ae129e006b8495801ae0082006b84fe801ae00f2006b8200801ae0f4a006b8137801ae09ae006b8571801ae0672006b80bd801ae11be006b8582801ae148a006b8132801ae0126006b8515801ae12be006b8145801ae07c20074802ec003c00bb001f002ec00ac00bb0397002ec27ec00bb0035002ec09bc00bb0ae3002ec0ce400bb06df002ec1c9400bb04d7002ec01dc00bb06c3002ec151c00bb08df002ec000c00bb038d002ec03e400bb00ef002ec0c1400bb09af0522400d600ba00358571800d6001e0035800f800d606720035836f800d60e4a0035826b800d60056003581cb800d600ee00358210800d608460035820f800d60d8a0035801f800d6084a00358422800d613f600358001800d6100e00358366800d60d86003582a3800d6099600358263800d60a060035825e800d60dca003581c9800d600b6003581c6800d609a600358072800d6098a00358264800d6130e00358161800d6006a006b845c801ae0f66006b808d825a200bb0725002ec003c00bb04d3002ec007c00bb06df002ec131400bb04c9002ec1b0c00bb0547002ec241c00bb0ae3002ec0ce400bb04d7002ec00ac00bb0397002ec01dc00bb0753002ec108400bb0423002ec107c00bb06c5002ec00fc00bb0425002ec211400bb09fb002ec000c00bb0807002ec1b3400bb04cb002ec131c00bb0503002ec12f400bb06e5002ec0e4c00bb005b002ec249400bb02ed002ec12e400bb04b7002ec12d400bb094f002ec261c00bb092b002ec0e3400bb0b0b002ec04b400bb0135002ec005c00bb0041002ec0e6400bb0035002ec023400bb0663002ec27740609) (ReplayFast.packedGroup 4 0x1f80018007e1052001f826a8007e09a2001f85858007e13f6001f82108007e0846001f820f8007e0d8a001f82168007e0856001f82128007e0052001f800f800ae0582002b80aa800ae02ae002b8245800ae0722002b82a9800ae132a002b8525800ae108a002b857d800ae060a002b80d1800ae0116002b8046800ae063e002b8368800ae0d1e002b81ee800ae089a002b851d800ae0d7e002b821a800ae0516002b8274800ae0d12002b83f380e3a003f0105000fc00a4003f029b000fc0014003f0725000fc1344003f06c3000fc151c003f06df000fc241c003f04c5000fc1324003f0399000fc1d7c003f000f000fc0e5c003f08df000fc139c003f04cb000fc131c003f0003000fc20a4003f0927000fc2b8c003f0339000fc140c003f04d5000fc2c2c003f09fb000fc1084003f0423000fc107c003f06c5000fc10b4003f042b000fc1094003f0ab9000fc281c003f048b000fc0e44003f0553000fc09ec003f0845000fc2bec003f0995000fc292c003f008b000fc0234003f0305000fc068c003f06d1000fc1a3c003f031f000fc1134003f0a3b000fc1afc003f0435000fc0f74003f028b000fc13a4003f0689000fc1f9c071d000f81768003e0d86000f82a38003e0996000f82638003e0006000f84148003e0e4a000f836f8003e124a000f82688003e0a06000f825e8003e0972000f825b8003e096a000f83998003e1616000f80928003e02660ace8002c1b7c000b04c50002c1324000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f814d8007e072e001f83618007e0a8e001f83928007e0dbe001f84838007e11be001f82628007e0992001f82738007e15c6001f819c8007e0996001f82638007e0a06) (ReplayFast.packedGroup 0 0x7e0732))))
def a14 : List (Nat × Nat) := [(1,0x146091), (2,0xc005f028c080031), (7,0x2e20c00518178080030), (15,0x8883f81f00c005181b808003f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x399001ac007c006b0005001ac1c94006b06c3001ac151c006b06df001ac237c006b0ae3001ac0ce4006b04cb001ac131c006b0503001ac27ec006b0479001ac1094006b029b001ac2bec006b008b001ac20d4006b06d1001ac1afc08b9002f800f800be000a002f8176800be0d86002f82a3800be0996002f8263800be0006002f8414800be0e4a002f836f800be124a002f8268800be0a06002f825e800be0972002f825b800be096a002f8399800be098a002f8264800be0a3e002f835b800be08f2002f81ca800be09b2002f8495800be15c6002f819c800be09aa002f8210800be0846002f820f800be0d8a002f8212800be0e5a002f8422800be13fe002f8015800be009a002f8017800d607260035801a800fe13fa003f839d800fe0536003f839780dda006b0ae3001ac0ce4006b06c3001ac151c006b04cb001ac131c006b06d1001ac07ac1579002f836f800be098a002f8264800be0a3e002f835b800be08f2002f81ca800be09b2002f8361800be0a8e002f8265800be098e002f8001800be1052002f8281800be097a002f8210800be0846002f820f800be0d8a002f8212800be0e4a002f826a800be15c6002f819c800be0e5a002f8422800be13fe002f8015800be009a002f800f800be000a002f84fd800be04de002f8176800be124a002f8268800be0972002f825b800be096a002f8399800be1256002f846f800be160a002f812c800be00de002f83b1800be03d6002f84fe81b42003f0ae3000fc0ce4003f06df000fc1c94003f04d5000fc1344003f0987000fc2834003f036d000fc1cb40731000580028007e003e002f81cb800be0dbe002f8262800be0992002f8392800be0d86002f82a3800be11be002f8571800be0672002f8265800be098e002f8001800be1052002f826a800be09a2002f8585800be13f6002f8211800be0842002f820f800be005e003581b6800d60e5a003580f4800d603da003581cc800d6161e00358368800d606ee003581f9800d602760035801a800fe0916003f83ab800fe04f6003f814a800fe0382003f84ca800fe1496003f8015800fe0696003f8182800fe0346003f8011800fe0296003f8003800fe063e003f832f800fe07ba0730801ac1c94006b04d1001ac1b0c006b0547001ac1b7c006b0907001ac1314006b04c9001ac1354006b0ae3001ac0ce4006b002f001ac0db4006b072d001ac0e64006b075f001ac007c006b0397001ac0bb4006b04cb001ac131c006b0003001ac20a4006b0925001ac140c006b04bd001ac12e4006b04b7001ac12d4006b0733001ac249c006b0b0b001ac27ec006b042d001ac10ac006b0429001ac0554006b0ab7001ac052c006b0153001ac00ac006b0295001ac2b1c006b0ad1001ac0194006b034b001ac188c006b035b001ac09fc006b0451001ac1e74006b0583001ac177c006b038f001ac0abc006b02ad00ce400be000a002f800f800be072e002f8176800be0d86002f82a3800be0996002f8263800be0006002f8414800be0e4a002f836f800be124a002f8268800be0a06002f825e800be0972002f825b800be096a002f8399800be098a002f8264800be0a3e002f835b800be08f2002f81ca800be09b2002f8495800be124e002f8571800be0672002f84fd800be13fe002f8015800be009a002f8092800be002e002f84fe800be1566002f81ad800be0da2002f81a5800be101e002f80f5800be0726002f81cc800be02aa0ab88002c007c000b03970002c0bb4000b06c30002c151c000b04cb0002c131c000b00030002c20a4000b07250002c1b7c000b09250002c1344000b05030002c12f4000b04b90002c12dc000b04b50002c1ccc000b04c50002c1324000b09070002c24ac000b09fb0002c1084000b04230002c107c000b06c50002c1094000b00050017c00ac005f014b0017c0134005f002f001ac00d4007f0845001fc005c007f09fd001fc2acc007f035b001fc2af4007f034b001fc203c007f0399001fc0e4c007f075f055b400d6005e00358002800d6005600358092800d60d86003582a3800d60e4a00358268800d60dbe00358265800d6098e00358001800d6105200358493800d615c60035819c800d609aa00358216800d60856003582a9800d60e5a003581c9800d60732003580aa82ae2005f06c30017c151c005f07250017c1b7c005f092b0017c11cc005f04c50017c1324005f051f0017c13ac005f04790017c0e54005f04d90017c2b8c005f03390017c1354005f04d10017c10b4005f042b0017c108c005f04210017c107c005f09870017c1cfc005f036d0017c154c0915001f81cb8007e0dbe001f83928007e09a2001f814d8007e000a001f80158007e005e001f81cc8007e141a001e8017c0a6c005f00050017c00ac005f01050017c1b7c005f04c50017c1324005f06c30017c151c005f07250017c241c005f08df0017c2b8c005f03390017c1354005f04d10017c2c2c005f09fb0017c1084005f04230017c107c005f06c50017c11e4005f04250017c1cb4005f0abd0017c2114005f00890017c2784005f03770017c0c14005f09810017c2894005f045d0017c102c005f00f50017c0994005f002f001ac10c4006b0435001ac1a04006b0391001ac1d4c1591002f81fe800be000a002f8015800be027e002f8011800be0d86002f82a3800be0996002f8263800be0a06002f825e800be0006002f8585800be14c6002f8394800be050e002f815b800be0bda002f8304800be04fe002f8365800be07d6002f83a6800be091e03928015c0bb4005706c30015c151c005704cb0015c131c005700030015c20a4005707250015c1b7c005709250015c1344005705030015c12f4005704b90015c12dc005704b50015c1ccc005709270015c2b8c005703390015c2c2c005709fb0015c1094005704230015c10840057041f0015c1834005706130015c2b1400570acd0015c09fc0057031f0015c1bd4005704e30015c0c1400570acb0015c067c005704270015c170c0057059f0015c2c1c15dd) (ReplayFast.packedGroup 3 0x391001fc1ffc007f09f3001fc1a44007f06ab001fc068c007f05a1001fc08e4007f057f001fc1784007f0793001fc0ab4007f02af030e400d60e4a00358268800d60d86003582a3800d60dbe00358483800d6098a00358264800d6005e003581cc800d60ebe003584fd800d6003e00358002800d608f600358176800d6099600358263800d6000600358414800d6124a00358281800d6097a0035825c800d6096e0035825a800d60e660035828f800d60d6e0035823c800d6072a0035826c800d6125600358493800d613fe00358015800d6009a0035801a800fe002e003f8559800fe06b6003f81a5800fe101e003f81c9800fe155e003f8160800fe15aa003f851b8201a006b0293001ac00bc006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa37001fc201c007f0ad5001fc1124007f0725001fc1344007f06c3001fc151c007f06df001fc241c007f04c5001fc1324007f002f001fc0e64007f075f001fc003c007f08df001fc132c007f04c7001fc000c007f0829001fc249c007f0b05001fc2b8c007f0339001fc1354007f02c5001fc10ac007f0429001fc108c007f0421001fc107c007f) (ReplayFast.packedGroup 0 0x7f09fb001fc007c007f0005001fc11ec007f))))
def a15 : List (Nat × Nat) := [(2,0xf8060028c0dc040), (15,0x60028c0de040), (21,0x110060028c080030), (23,0x7f8300146040), (26,0x60028c08002f), (31,0x8003001520a30388180080030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8145817ca001f00050007c059c001f015d0007c0b04001f02b30007c1c94001f04d50007c000c001f0b0b0007c27ec001f06c30007c151c001f04cb0007c131c001f02c50007c11e4001f04730007c1094001f041f0007c1314001f08df0007c1324001f051f0007c1adc001f04fb0007c294c001f073d0007c1ffc001f09570007c1584001f047b0007c003c003f012f000fc007c004b04550012c08f4004b0a350012c1c6c004b02470012c0904004b04ad0012c29ac004b0a450012c0984004b070f0012c28fc004b05cf0012c1cb4004b019b0012c10c4004b0a470012c1c54004b032d0012c24640131001f83928007e09aa001f84ab8007e000a001f80018007e1616001f84fd8007e08f2001f823a8007e08e6001f82128007e093a001f833c8007e1412001f83558007e0b12001f859f8007e095e001f833e8007e11b2001f857a8007e0b3a001f804c8007e0e5a091c8007c1c94001f06c30007c151c001f08df0007c11e4001f04250007c1584001f04d50007c1ffc001f09570007c1314001f04d10007c000c001f08150007c0acc001f00050007c2c2c001f09fb0007c132c001f04c70007c11d4001f04730007c003c003f04e5000fc1e5c003f049d000fc19e4003f0a09000fc1aac003f0589000fc0a94003f04af000fc19f4003f0265000fc2364003f08fb000fc1674003f02af000fc1cb4003f061d000fc1da4003f0919000fc045c003f07f7017d4003e13f6000f823d8003e08f2000f82128003e0ac2000f83928003e09aa000f83ff8003e12ae000f82688003e0006000f840a8003e0566000f80028003e0d86000f82a38003e0996000f82638003e0986000f825f8003e058a000f81618003e08e6000f820f8003e053e000f822a8003e047a000f851a8003e0e36000f81238003e0482000f82568003e148a000f81308003e0e1e000f851f8003e0b9e000f82e88003e0e5a000f80cd8003e0862000f81568003e148e000f838a8003e0c3a000f81968003e123a000f808e8003e01a2000f836a8003e111202fc8002c1c94000b04d50002c1344000b00030002c2b8c000b09fb0002c1b0c000b05470002c132c000b04c70002c11e4000b042d0002c10ac000b04230002c107c000b08290002c1b7c000b03390002c0e54000b09270002c1314000b08df0002c241c000b04d90002c1324000b04e70002c007c000b00050007c11ec001f002f0007c0e64001f075f0007c00d4001f036d0007c00cc001f002b0007c003c004b0025001cc034c0073029b001cc154c007308dd001cc0e4c007300390020c0d2c008305db0020c11440083003f0020c0b040083015b0020c2b54008303910020c201c0083038f0020c27cc00830a350020c068c008302a70020c09040083031f0020c14fc008304e90020c004c008306770020c0314008302af0312400fe098a003f8264800fe0a3e003f8361800fe0a8e003f8392800fe08ee003f830c800fe022e003f8501800fe0f2e003f82948137a00730725001cc135400730035001cc0db40073042d001cc2b8c00730339001cc10ac00730033001cc00940073029b001cc154c00730393001cc2374007304d1001cc1b0c00730547001cc1b7c00730907001cc1314007304c9001cc00bc00730399001cc1d7c0073000f001cc007c007304cb001cc131c00730003001cc20a400730927001cc06e40073035b001cc00e4007f0617001fc046c007f0969001fc14b4007f079f03cb400e60e4a0039826a800e6006a003981b6800e6085a00398571800e6067200398215800e6006600398012800e60536003982a9800e6072600398017800e6073200398160800e602b6003e8019c00d40067036d0019c007c006700050019c2b8c006703390019c1b0c006705470019c132c006704c70019c000c006708290019c1c94006704d50019c27ec006702c50019c10b40067042b0019c10a4006702950019c2b1c006707570019c0d2c006703930019c1124006709130019c0194006708070019c0d6c0067045103ce40096006a002581b6800960d86002582a380096099600258263800960a060025825e8009609720025825b80096096a00258392800960dbe002584928009605da00258571800960672002580018009610520025826a80096085a0025821580096084a002582118009608420025820f8009600560025801c80096009200258012800ce0916003382a9800ce0eae003380f4800ce03da003380e0800ce037a00338368800ce06ee003381a5800ce06b6003381ef800ce0fba00338271800ce00020033801981a72004b002b0012c052c004b07250012c1344004b06c30012c151c004b06df0012c241c004b04c50012c1324004b002f0012c0e64004b075f0012c003c004b001f0012c132c004b04c70012c000c004b08290012c249c004b004f0012c0b04004b07250012c1b0c004b05470012c1b7c004b08df0012c1354004b002f0012c0e64004b04d10012c132c004b04c70012c000c004b08290012c249c004b001f0012c241c004b04c50012c1324004b075f0012c003c004b002b0012c052c004b004f0012c056c004b03910012c1ffc004b00230012c00a4004b00050012c0ae4004b05030012c12f4004b09250012c0bb4004b0b050012c2b8c004b03390012c2c2c004b09fb0012c0b14004b028f0012c0104004b034b0012c27cc004b06910012c068c004b03050012c0c7c004b03fb0012c1b2c004b03dd0012c1cc4004b060b0012c102c004b02a50012c2894004b06ab0012c201c004b038f0012c0a74004b08430012c1f9c004b06410012c0ddc004b00250028c193c0a21004f83108013e0c3e004f830b8013e0c32004f820b8013e083609688020c0acc0083002b0020c04140083014b0020c00bc008303990020c007c008300050020c1b7c008304c50020c1324008306c30020c151c008307250020c241c008304d10020c132c008304c70020c000c008308290020c249c00830b0b0020c0b0c00830a370020c0e340083003f0020c1bcc1165) (ReplayFast.packedGroup 4 0x4b04c10012c1b64004b07250012c1344004b07690012c0014004b04bd0012c1b8c004b03f50012c12e4004b04b70012c000c004b08150012c2c2c004b09fb0012c108c004b04210012c107c004b04250012c15ac004b06cb0012c2434004b009d0012c008c004b004d0012c1e2c004b00250017c13cc005f04530017c00ac005f05370017c18ec005f09530017c0ffc005f08ad0017c1cf4005f06dd0017c079c0e5d002b836c800ae15c6002b8211800ae0842002b820f800ae084a002b82b5800ae0966002b825e800ae0972002b827e800ae13f6002b8392800ae058a002b823c800ae0536002b8458800ae0f8a002b821f800ae106a002b84e2800ae08fe002b835f81172004b07250012c1344004b07690012c0014004b0b0b0012c101c004b03dd0012c0264004b07ad0012c0a6c004b08b10012c0a1c004b043f05314007e0972001f825b8007e096a001f80028007e0dc6001f81fa8007e15c6001f82118007e0842001f820f8007e084a001f82b58007e0966001f827e8007e02ba001f83928007e09a2001f80018007e102a001f81598007e09aa001f85858007e13f6001f80bf8007e0e5a001f839e8007e14aa001f83838007e05f2001f835b8007e1452001f828f8007e034e001f80d18007e11c2001f82788007e09e6001f83998007e0d96001f82038007e07ba001f83828007e0f5a001f83348007e0e16001f81438007e0536))
def a16 : List (Nat × Nat) := [(2,0x300146040), (7,0x65d06002a014608103881b8060011), (15,0x5f806002bc1500a304081c4060011), (18,0x32e03e41800ae054028c0fc07103700c0032011), (21,0x18d01f20bc057028c08203f), (31,0x1d58cba17005182000e206e02800c0052011), (39,0x32e85f82e00a304001fc0e206e02f014007c030)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32f0019c1b8c0067072d0019c12f4006708170019c1304006704c50019c241c0067004f0019c1d7c0991002f8392800be09a2002f8001800be102a002f8585800be000a002f8251800be025e002f830c800be0c2e002f804e800be09aa002f8571800be0d86002f82a3800be0996002f8263800be0986002f825f800be0976002f8162800be0586002f83f1800be005e00338018800ce0e5a00338172800ce09fe003383a0800ce096a0033805a800ce01a20033839981832006304210018c108c0063041f0018c1b14006307250018c0a3c006304250018c1cf4006308590018c1c640063049d0018c0464075d002f8392800be09a2002f8001800be102a002f8585800be000a002f8251800be025e002f830c800be0222002f83f1800be07ea002f830b800be0586002f845f800be02a2002f804e800be08f2002f823b800be0a4a002f826c800be007e002f8260800be097a002f825c800be096e002f825a800be005e003184a1800c613160031826f800c60f2a00318501800c601a20031835a800c60e66060c8017c0abc005f07250017c1344005f00030017c2054005f00050017c1354005f0b0b0017c27ec005f042d0017c10a4005f011b0017c106c005f06e50017c1fec005f04510017c0a040b090025800f80096001e002583928009609a20025800180096102a0025815980096000a0025826a80096161600258571800960d86002582a3800960d8e00258166800960e8e0025816780096096a0025839680096096e002581708009609720025825e8009609820025826280096120e00258264800960ebe00258012800be1116002f83fa82502004b07250012c1b0c004b05470012c000c004b06c70012c12d4004b04b70012c12e4004b04bd0012c1304004b08df0012c0014004b03f50012c2b8c004b02cd0012c1344004b08150012c2c2c004b09fb0012c11e4004b04250012c0a6c004b00810012c0214004b02d50012c158c004b044d0012c28ec004b06bf0012c0654004b045d0012c0b2c004b08350012c101c004b02df0012c1dac004b012f056f4007e001e001f83928007e09a2001f80018007e102a001f80028007e1616001f85718007e0d86001f82a38007e0996001f82638007e003e00258012800be0d8e002f8166800be059e002f816f800be05a6002f825a800be07ea002f856f800be096e002f8097800be0972002f8251800be012a002f825e800be00fe002f8043800be0532002f8280800be163202e08012c007c004b000f0012c1c94004b04d10012c000c004b08150012c0014004b0b0b0012c1da4004b002f0012c00940063029b0018c00f40063007f0018c020c006300870018c00c400670033001ac0f0c006b0381001ac2b7c006b083b001ac0494006b090d0189400ce0536003384fd800ce006600358226828520067003d0019c2c2c006706c30019c151c006704cb0019c131c006706dd0019c0e24006709190019c2ae4006708390019c04940067090d058d400c60536003184fd800c612fe003181a4800c6089a0a148012c1c94004b04d10012c1da4004b001f0012c003c004b00030012c2054004b00050012c2c2c004b02c30012c128c004b009d0012c029c004b012f0012c223c004b060d0012c2c44004b06170012c2b7c004b00d1039b4007e0566001f80018007e0bc6001f80078007e0e4a001f82688007e102a001f80028007e1616001f83618007e0a8e001f82658007e098e001f82618007e097e001f82168007e0852001f800f800960ed20025801780096004a00318251800c60fda0031804e800c6014e00318097800c60c1a00318309800c60fca0031830b800c60c3200318140800c6055e00318023800c6006e003182ee81b52005f07250017c1344005f07690017c003c005f00030017c2054005f00050017c2c2c005f06c30017c151c005f04cb0017c131c005f04c30017c11e4005f04250017c108c005f04210017c107c005f05090017c1b64005f03750017c0bac005f08050017c0d1c005f04b90017c1304005f04d90017c00fc005f04b70017c0494005f04b50017c1db4005f060d0017c21d4005f04e30017c00340f2d0025814d80096003e002580028009613f600258361800960a8e0025826580096098e0025803f80096010e00258012800be098a002f8264800be0a3e002f835b800be0e7a002f83e2800be0a02002f822682852003f000f000fc0014003f0725000fc1344003f0003000fc1b0c003f0547000fc0b24003f06c7000fc0b3c003f02d3000fc12d4003f04b7000fc12e4003f04bd000fc1304003f0925000fc2724003f001f0017c2704005f008701704007e0006001f83a38007e0e4a001f82688007e102a001f80028007e1616001f82518007e0fda001f80538007e025e001f80188007e0c2a001f830b8007e083a09408007c0acc001f00050007c1c94001f04d50007c1344001f00030007c2c2c001f0ae30007c1b0c001f05470007c059c001f01630007c003c003f02c9000fc0b6c003f06c7000fc0b34003f02cf000fc28f4003f02df000fc28a4003f04b5000fc0fd4003f072d000fc068c003f04b7000fc0b4c003f02cb000fc12e4003f0407000fc12f4003f09c1000fc0264003f04c1000fc029c003f0925000fc2724003f07af000fc158c003f01ef03974003e000a000f80b18003e02ba000f81598003e1616000f84fd8003e001e001f82608007e097a001f83718007e003e002f836c800be004a002f852a800be149e002f814d800be00fe002f836e800be089a0a148012c0acc004b00030012c178c004b07250012c1344004b07690012c0014004b04c10012c12f4004b06e30012c0fd4004b0ae30012c108c004b04210012c107c004b04250012c15ac004b04b30012c12e4004b04fd0012c12dc004b08150012c2c2c004b09fb0012c10b4004b04290012c11ec004b00250017c13c4005f08e90017c112c005f0a190017c13cc005f04070017c0264005f009d0017c28b4005f060d0017c1b94005f02810017c11440a65) (ReplayFast.packedGroup 3 0x33840a800ce000a00338585800ce15c600338361800ce0a8e00338265800ce098e00338261800ce097e00338161800ce084200338211800ce083e00338362800ce065e00338371800ce0a0a00338173800ce0e5a0033825e800ce096e0033840b800ce09820033825a800ce010200338042800ce124a00338280800ce0a1600338399800ce14760033841d800ce0516003380ca800ce05f60033818a800ce080e003381ee800ce0f22003383f5800ce002607368017c0094005f001f0017c003c005f07250017c1344005f00030017c2054005f00050017c1354005f0b0b0017c2b8c005f06c30017c151c005f04210017c108c005f041f0017c1b14005f04a30017c04bc005f01510017c00bc0067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d5001ac28ec006b06bf001ac1324006b02bb001ac0654006b045d001ac1dbc006b075f001ac1364006b003f001ac04bc006b0153001ac0254006b063f001ac101c006b02b7001ac0c6c006b019100e8400ce13f600338001800ce05660033800f800ce0e4a0033826a800ce005e0033814d800ce11ba003382ed800ce08a200338012800ce09a2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb0b001ac27ec006b06c3001ac151c006b04cb001ac131c006b0479001ac10bc006b042d001ac10ac006b0425001ac1304006b0501001ac1314006b08df001ac241c006b) (ReplayFast.packedGroup 0 0x6b0005001ac0fd4006b0725001ac1344006b0003001ac2054006b))))))
def a17 : List (Nat × Nat) := [(7,0x3001500a304081c40dc030), (15,0x30015c0a805181c40dc030), (18,0x3001500a303881b8060010), (23,0x3001500a303881b807c030), (24,0x7f028c0fc07103681a4090029), (25,0x3001500a303881b8060028), (26,0x18d41800be05e028c13e08003f81c40dc03a01b00c0052011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8007800be001a002f8268800be0006002f840a800be0566002f84fd800be0d86002f82a3800be0996002f8162800be0856002f8214800be098a002f846f800be0992002f828f800be005e0035823d800d604de00358224800d6003e0035849a800d609ba0035856a800d60bae00358295800d612f60035841b800d6055a0035813f800d6148a003584d7800d604ca00358121800d60172003582bd800d6055e0035810b800d60c3a00358348800d602620035827d800d601de06448017c1314005f04c90017c147c005f06b70017c1b0c005f05470017c1c94005f09070017c0084005f000f0017c1344005f00030017c2054005f02b30017c0014005f0b0b0017c294c005f07170017c0094005f03f90017c04bc005f01350017c0254005f0b290017c0a64005f04070017c0ffc005f04fb0017c2c64005f031d0017c068c142d0021800780086001a002183928008609a20021800180086102a0021815980086000a002185858008615c600218361800860a8e0021826580086098e0021826180086097e0021825d8008608460021821080086083e00218212800860ad6002182598008609fa002181728008609fe002181668008609720021825a80086097a0021826080086098a0021849280086099200218399800860a3e0021835b800860042002f8199800be007a002f8017800d6003e00358529800d6004a003580978128a005f0ae30017c108c005f04210017c107c005f04250017c15ac005f04b30017c13f4005f04b90017c12f4005f04c10017c1314005f04c90017c1b0c005f05470017c1c94005f09250017c132c005f04c70017c130c005f04bf0017c12ec005f04ff0017c12d4005f00030017c0b34005f07430017c0b94005f09fb0017c24d4005f00330017c0134005f01250017c27f4005f00250017c19e4066d002185718008605ca0021800180086059a00218361800860a8e0021826580086098e0021826180086097e0021825d8008609fe0021825a800860e4a002182688008608460021821080086083e00218212800860ad6002182598008609fa0021825c80086097a0021826080086124a002183998008611be0021800780086001a0021840a80086000a0021826a800861616002184fd8008608f20021812e800860042002f8012800be005e0035823d800d604de0035800f800d612d200358465800d6126a00358019800d607fe0035856a800d6013a00358024800d60a0e003582b4800d60fb600358156800d607ca0035833e800d601320035803e8142a00430ae30010c108c004304210010c107c004304250010c15ac004304b30010c13f4004304b90010c12f4004304c10010c1314004304c90010c147c004306b70010c0b94004300030010c0b34004306c30010c151c004304cb0010c131c004304c30010c12fc004304bb0010c13fc004304b50010c1c94004304d10010c2494004307330010c003c0043000d0010c2054004302b30010c001400430b0b0010c10b4004304290010c04bc004301250010c1cd40043060d0010c09fc004302810010c00cc0043029d0010c007c004307970010c0084006b0a53001ac0054006b0095001ac0cc4006b0299001ac06e40a6500338585800ce0c1a00338140800ce0d86003382a3800ce0e4a0033825c800ce097a00338260800ce124a003384fd800ce099600338263800ce09860033825f800ce126a0033826e800ce0a32003384c78141a005f07250017c1354005f025d0017c2b8c005f04230017c1084005f041f0017c1094005f056b0017c12cc005f04fd0017c12e4005f04bd0017c1304005f04c50017c1324005f051f0017c11e4005f06c30017c151c005f08df0017c12a4005f00030017c0b34005f02bf0017c003c005f000d0017c1344005f08150017c0014005f09fb0017c132c005f04770017c0094005f026f0017c007c005f08c30017c24d4005f04dd0017c1e7c005f010f0017c059c005f061d0017c13ec005f02af0017c1ffc005f08fb0017c09940acd002582628009609920025828f800960d6e002581598009614a60025855c81c5a003f09fb000fc09bc146d000f83928003e09aa000f82688003e15c6000f82118003e0842000f820f8003e084a000f82b58003e0966000f83a28003e0ece000f80908003e023e000f83968003e12d2000f827e8003e0982000f825e812e2001b07250006c1344001b00030006c2054001b00050006c1354001b000f0006c007c001b00250006c00cc001b00010006c1cb4001b002f0006c1cf4001b02f90006c1adc001b051f0006c002c001b01250006c185c001b06190006c1f8c0061000b83928002e11c2000b82688002e0992000b82628002e0982000b825e8002e0972000b825b8002e096a000b83998002e000a000b85858002e084a000b82118002e0842000b820f8002e0eda000b83068002e10ea000b82718002e001a07948000c000c000308150000c2c2c00030ae30000c1b0c000305470000c132c000304c70000c130c000304bf0000c12ec000304230000c10840003041f0000c10940003056b0000c12cc000307250000c11e4000304fd0000c0b94000303410000c13fc000304b90000c1364000304b50000c12f4000304c10000c2494000300370000c00fc000307330000c002c00030001001ac0494006b060d001ac1e5c006b000d0271400be000a002f8017800d6010a00358040800d60066003581fa800d613f600358001800d605660035800f800d60e4a0035826a800d605360035846e800d60bb600358228800d6004a00358007800d609a20035840a800d6161600358211800d608420035820f800d6084a003582b5800d6006a0039825e800e612de0039825c800e6096e0039825a800e609e200398365800e6006e0039836e800e61476003980ca800e609e600398203800e60ed60039804e800e6013e003983c581cd2006f0003001bc2054006f0b0b001bc1b0c006f0479001bc1314006f04c9001bc1dbc006f0771001bc1364006f0735001bc0494007d) (ReplayFast.packedGroup 3 0x358210800d6083e0035801a800de0bae00378372800de12f600378202800de04fe003782d0800de0c2600378474800de013a003a801ac1c94006b04d5001ac0084006b072d001ac1344006b0003001ac00bc006b04c1001ac12f4006b04b9001ac12dc006b04b5001ac1b1c006b0769001ac1b64006b000f001ac2054006b0005001ac2c2c006b09fb001ac0b14006b06c3001ac11cc006b0425001ac108c006b0421001ac107c006b0451001ac2c64006b06dd001ac0ffc006b007f001ac00ec006b009d001ac029c006b0773001ac184c006b060d001ac1f94006b063b001ac0a04006b0045001ac0f3c006b0519001ac138c006b0455001ac1dc41291002f8392800be09aa002f8010800be0e5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c5001bc10ac006f0429001bc175c006f06e5001bc244c006f0711001bc1014006f0431001bc22c4006f0b19001bc01ec007500358392800d609aa00358010800d60e5a00358268800d6000600358017800d609820035825e800d609720035825b800d6096a00358363800d60ed200358007800d6001a0035840a800d6056600358002800d61616) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf001bc0034006f0035001bc007c006f0725001bc1354006f0021001bc1cb4006f002f001bc1304006f06d9001bc12f4006f02b3001bc0014006f04d1001bc000c006f) (ReplayFast.packedGroup 0 0x6f))))))
def a18 : List (Nat × Nat) := [(0,0xa304f02000e206e02780c0052011), (5,0x6ae088030014605001800a4024011), (6,0x1800a805181c40dc030), (7,0x60028c0e206f), (15,0xff07c83241520a3), (16,0x1fe0c005182780e2030), (18,0x65d0b803e01460710370140082030), (23,0xcba0ff060028c0e2030), (25,0xba25800880320146050018004802200e), (26,0x1fe0c8060028c0e2030), (27,0x1fe0c0056028c0e2030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x405004a400de000a00378042800de01020037814d800de005e0037800a800de004200378007800de001a00378392800de09a200378001800de102a00378585800de13f600378361800de0a8e00378265800de098e00378261800de08f200378212800de098200378280800de098a0037846f800de124a0037849a800de089a0037851d800de0d7e0037801a800de099200378145800de08ba003783b8800de006e00398451800e60ac600398285800e606360039840e800e6097200398372800e6080e00398008800e6096e003983b5800e6096a003981f3800e60e6607ea801bc10f4006f068f001bc098c0e51002f800a800be0042002f8007800be0e4a002f8268800be0006002f840a800be000a002f8585800be15c6002f8361800be0a8e002f8265800be098e002f8261800be097e002f825d800be0846002f8210800be083e002f8212800be0ad6002f8259800be058a002f8161800be0d8a002f827e800be05ca002f827f800be059a002f81a2800be1096002f825c800be096a002f80ae800be0162002f825e800be0e66002f8260800be0066002f8447800be024a002f8251800be0f3e002f8043800be0102002f84b4800be126e0336800ac0084002b000f000ac0034002b0005000ac2c2c002b0ae3000ac27ec002b0423000ac1084002b041f000ac1094002b056b000ac12cc002b0725000ac0b14002b02c3000ac11e4002b042f000ac10b4002b0207000ac0054005f04fd0017c0d14005f04b90017c0574005f04bd0017c1304005f00370017c128c005f029b0017c0204005f00850017c0cdc005f03350017c1134005f07d70017c10f4005f068f0017c1ca4005f0263022e400560e4a0015824e8005600420015800780056001a001582688005600060015840a80056000a001585858005608460015821080056083e00158212800560ad600158215800560852001580178005600720015804e80056025e0015801b8005609820015825e8005609720015837280056096e0015825a800560d8e001583bc80056002a004581d78011605e2004580ae801160e6a0045837a801160c320045813f8011609e20045815680116088e05e0800ac000c002b06c7000ac0084002b000f000ac1c94002b04d1000ac2054002b0005000ac2c2c002b00150022c14b4008b09cb0022c057405f100398017800e6004200398159800e6000a00398585800e600720045852a8011609460045814d8011600820045804a801160532004581ff80116080a0045819680116006a03588020c0a5c008303ed0020c0fe40083068f01bf400e6005e00398392800e6093a00398007800e6001a00398002800e61616003984fd800e6085600398214800e608f600398224800e6105e0039851b800e602da00398160800e609460039814d800e60072004180408010600820045822680116006a07268020c003c008300050020c1c94008304d10020c2c2c008303590020c0e0c008303030020c0fdc0f8100398010800e6001e00398002800e60e4a00398268800e61616003981d7800e60626003981b4800e607ee07c0801ac06541475002f8010800be001e002f8006800be000a002f8585800be13f6002f8392800be058a002f8215800be0852002f8228800be005e0035801a800e608f600398224800e6105e0039851b800e61226003980b6800e60582003980dc800e60e4e00398251800e6138a003980ca800e605360a3a801ac00bc006b09fb001ac1144006b0021001ac003c006b000d001ac0acc006b0005001ac2c2c006b0a55001ac128c006b029b001ac00d400730297001cc10f400730095001cc26c400730407001cc28ec00730195001cc0c6c007300850195400d60536003584fd800d608a200358392800d6058600358162800d6040e00358212800d608f20035826a800d6092a0035824e800d6000a00358001800d608ea00358217800d6085a00358211800d6083e00358375800d60372003584e2800d60ab6003580ea800d614760035835f800d6032a0035822e800d60a7e00358105800d60cee00358135800d60e4e0035811d800d6031e00358531800d60cea05f08017c27ec005f04510017c0084005f000f0017c0034005f07250017c1344005f00030017c2054005f00050017c04bc005f00350017c06e4005f00370017c1304005f002f001cc1b640073029b001cc00ac007308b1001cc020c0073043d0347400de025e0037814e800de004200378007800de001a00378392800de09a200378001800de102a00378002800de1616003784fd800de058600378361800de0a8e00378262800de0f2e00378012800de099200378224800de146e00378129800de0a3e003783d8800de05820037827d800de13ea0886801ac27ec006b0451001ac0acc006b0725001ac0b14006b042d001ac10ac006b0429001ac160c006b0913001ac0abc006b0449001ac29540c2d002f8001800be097a002f825c800be096e002f825a800be0d8e002f8097800be014e002f804e800be13f6002f8228800be0042002f8007800be001a002f8392800be09a2002f840a800be0566002f8002800be1616002f8361800be0856002f8214800be084a002f8211800be0842002f820f800be0db2002f83b4800be0fca002f831d800be0ee6002f8309800be0c1a002f81ea800be079e002f813f800be0502002f8271800be105e002f833b800be0ee2002f817c800be0e06002f81578258a0043000f0010c0034004307250010c1344004300030010c2054004300050010c135400430b0b0010c27ec004304250010c108c004304210010c107c004300210017c1cb4005f002f001ac1304006b04bd001ac1b64006b04b9001ac12dc006b04b5001ac1b1c006b0769001ac00d4006f001f001bc00dc00730451001cc2c64007306dd001cc0ffc0073007f001cc00ec0073009d001cc029c0073012f001cc1dcc00730613001cc1834007307e5001cc18ec00730281001cc0114007303cf001cc19dc007304e3001cc0abc007302f7001cc058c0c2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4581478011605c20045839e8011607820045817c80116074a0045835b8011608fa0045805880116111e004583bb801160f3e00458061801160a3e0045800c801160a1e0045828d801160e5600458382818e2006f002f001bc0084006f0005001bc2c2c006f04a3001bc0a6c006f00370022c00e4008b00950022c0a64008b04070022c0ffc008b032b0022c00d407150039814b800e607da003981fb81d2a006f0b0b001bc0014006f04a3001bc0a6c006f002f001bc003c006f000d001bc1c94006f04d5001bc108c006f0421001bc107c006f0425001bc15ac006f0087001bc00dc007304bd001cc25bc007306d9001cc12e4007308dd001cc12dc007301b9001cc13c4007306e5001cc0fdc0073) (ReplayFast.packedGroup 2 0x8f001b0023c0064008f07690023c27ec008f06c30023c151c008f04cb0023c131c008f04c30023c12fc008f042d0023c10a4008f07330023c1bdc008f04b50023c114c008f04b70023c141c008f01b902c14011600060045840a80116025e0045830c801160c2e0045804e801161616004584fd801160e4a00458162801160586))))
def a19 : List (Nat × Nat) := [(10,0xc9060028c0e2030), (16,0xff060028c0e2030), (23,0xc005182780e2030), (26,0x17c0bc05d828c13e09d), (27,0x2800c005182000e2030), (28,0x3f817c0a304f81f8082039), (32,0x1fc0f805f028c082039), (34,0x2820fe064028c10007e03881b809e030), (35,0x1d80a9051813c05801c009004401e004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2785858009e0586002783aa8009e0ed60027804e8009e013e002780108009e061a002781b08009e0fa602da8010c27ec004302550010c11cc004307250010c0b14004302c30010c08240043041f0010c1514004304790010c109400430aeb0010c0914004306ab0010c2024004305d30010c11c4095d001b83928006e08fa001b814e8006e058a001b82398006e083e001b822a8006e0752001b83b28006e0466001b85758153a002b09fb000ac11ec002b0725000ac11f4002b029d000ac0b04002b000d000ac1354002b0003000ac2b8c002b02c5000ac11cc002b041f000ac006c002b0455000ac1d6c002b03af000ac0b64002b0309000ac0ea4002b0461000ac27ac002b0551000ac03e40029001b84fd8006e08f6001b814e8006e0842001b80018006e083e001b82d08006e0582001b80068006e000a001b83928006e09aa001b82688006e1616001b85718006e058a001b81618006e0846001b83628006e08f2001b82398006e084a001b81048006e15aa001b800d80086059a0021843280086068a00218411800860662002182a28008604b2002183aa8008604aa002183e3800860a9a032e800dc0b04003709fb000dc11ec00370ad5000dc1c94003702c5000dc0b0c00370209000dc0034003704d5000dc000c003706c3000dc151c003704cb000dc131c003704c3000dc12fc003704bb000dc108400370423000dc107c003706c5000dc11cc00370425000dc006c004308630010c0c4c004305450010c0964004302550010c1cb40043060f0010c15340ba9001b80068006e0582001b84fd8006e08f6001b856a8006e0032001b83928006e058a001b81618006e0412001b82128006e08f2001b826a8006e092a001b815c8006e000a001b82038006e015a001b82688006e1616001b815e8006e001e001b800a8006e01f2001b80798006e0772001b83008006e06c2001b81798006e076a001b833c8006e0a26001b80088006e070a001b8013824ea00330725000cc0b14003302c3000cc0824003304d5000cc000c003309fb000cc11cc0033041f000cc0b84003302dd000cc1cb400330545000cc096400330255000cc183c0033054d02ea40056001a00158002800560e4a0015826a8005609a20015858580056085a001582158005601ce001580048005611b60015846a8005600460015814d800560ef6001582ff800560ed200158008800560aa603628007c107c001f00030007c108c001f028d0007c27ec001f047b0007c2b54001f057f0007c0034001f00050007c1c94001f04d50007c1344001f0b0b0007c11e4001f04250007c0914001f06ab0007c08ac001f02a50007c12bc001f02130007c174c001f02550007c0b74001f03630007c0024001f08db0007c0044001f0023039540036000a000d83928003609aa000d8268800360006000d85858003613f6000d8159800360042000d800a80036005e000d80068003e0582000f80ae8003e147a000f852a8003e0e0e000f839e8003e074a000f85758003e1452000f835b8003e08fa000f80d38003e0346000f828f8003e075e000f81898003e0656000f83828003e0d56000f80048003e054a000f83958003e004608da8006c00bc001b00150006c0084001b000f0006c003400330725000cc134400330003000cc205400330005000cc135400330b0b000cc27ec003306c3000cc151c003304cb000cc131c003304c3000cc12fc003304bb000cc0b14003302c3000cc108c0033041f000cc00dc0033009d000cc042c0033012f000cc185c00330619000cc0abc00330045000cc00640037028d000dc006c008f0047002bc11f400af00c3002bc02fc00af0113002bc1e4400af0693002bc014c00af0451002bc19dc00af0281002bc14fc00af0219002bc17fc00af02df002bc209c00af02db002bc09dc0d21005384fd8014e0e4a005381628014e0586005381af8014e06ce0053817e8014e06c2005381048014e04ee005383ff81a42008f00030023c2054008f012f0023c185c008f02af0023c27ec008f042d0023c10a4008f02d70023c0d74008f00530023c1144008f05830023c06e40ed1001b800c8006e001e001b83928006e0586001b801b8006e025e001b845f8006e09a2001b80018006e102a001b830c8006e0c2e001b804e8006e002a001b80108006e0566001b80028006e1616001b83618006e0a8e001b82658006e0236001b80238006e019a001b800d8015e09ba005780088015e0982005784e58015e097a0057825a8015e097204b6800cc003c00330725000cc134400330003000cc205400330037000cc04bc00330619000cc0ab4003302c3000cc22fc00330617000cc00540033000d000cc27ec0033042b000cc10a400330421000cc107c00330019002bc14b400af011b002bc011c00af0321002bc1e5400af051f002bc250c00af06b7002bc043400af0717002bc11ec00af0449002bc286400af05a102f04011e0e4a004782688011e00060047840a8011e006e0047804e8011e16160047800a8011e001e004780978011e0c32004781618011e117e0047830b8011e02360047800d8011e0ef2004780288011e000a004781598011e0042004780668011e008a004780a88011e09aa004781478011e111e004783bb8011e0f3e0047806d8011e0f1e051a800dc000c003702d7000dc043c12810019800180066102a00198097800660c2e001981578006613f60019839280066085a00198214800660032001b81688006e0596001b816b8006e08a2001b82c28006e08fa001b80ba80b6200330003000cc20540033012f000cc185c003302af000cc0274003309fb000cc10b400330429000cc014400330053000cc1da400330019000dc006c008f0047002bc1bdc00af02e9002bc114c00af01b902c14014e025e0053830b8014e055e0053804e8014e1616005384fd8014e0e4a005381618014e085a005382148014e111e005383068014e06ba005381408014e08a205848028c2c2c00a307250028c0b0c00a303c90028c0f1c0bfd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15820f800560d8a0015823c80056084a0015816e8005613e2001584328005610c60015852a80056077a001580048005601fa001583968005611b6001583b480056004606128007c0b04001f000d0007c0014001f07250007c1354001f0ae30007c1b0c001f05470007c132c001f04c70007c130c001f04bf0007c12ec001f02c50007c0b0c001f04210007c108c001f041f0007c1b14001f04790007c1094001f00150007c057c001f001b0007c0824001f00270007c2194001f03b30007c218c001f049500074009e083e002780018009e0846002781468009e13f60027823d8009e0e4a0027826a8009e001a0027800d8009e15aa002782bf8009e053a002782108009e0b42002780028009e080e) (ReplayFast.packedGroup 2 0x8e0006002381708008e02b202de8004c0024004708db0011c008c0e550015800780056001a00158002800560e4a0015826a8005609a20015800180056161600158571800560d86001582a3800560996001582638005609860015825f80056097600158210800560846))))
def a20 : List (Nat × Nat) := [(4,0xb004f024810406002000e806402200c), (6,0x60028c0e2030), (7,0x7c8300146098040812406001d), (10,0x780300146098040812406001d), (12,0x10006683001580a304f81f80e0010), (13,0x40019e0cc05181c00c0049), (16,0x8003e41e20e1067833414608c), (17,0x1fc0f80518204082010), (40,0x2200a302800c0022005), (41,0xcf056028c13e0780300130058018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x473000dc107c00370037000dc1cb400370259000dc011400370047000dc006c003b0455000ec1514003b0255000ec183c003b0ad5000ec15340ba9001b83928006e08fa001b80068006e000a001b826a8006e09a2001b80018006e1616001b81628006e0586001b83618006e0a8e001b81048006e11be001b84018006e05b2001b81848006e0036001d8260800760f8a001d800e8012601f208d68023c0a74008f02c10023c0014008f07250023c1354008f02c50023c0b0c008f0a510023c0824008f08010023c05940035004584fd801160e4a004581628011608c60045823d82b5a006f000d001bc003c006f0015001bc0a74006f02c1001bc0014006f0725001bc1354006f04d1001bc000c006f0b0b001bc27ec006f06c3001bc151c006f04cb001bc131c006f04c3001bc12fc006f04bb001bc0b14006f02c3001bc11e4006f0425001bc0114006f0209001bc1254006f00370023c11ec008f070d0023c008c008f0a510023c292c008f06ab0023c039c008f025b0023c068c008f02a50023c0c64008f07690023c207c008f032b0023c021c0fed00378160800de001a00378007800de002a00378022800de000a00378392800de09aa00378001800de13f600378211800de083e0037856a800de003200378195800de0afe0037801b8011e02b20047801080ca2008b07250022c11f4008b000d0022c0014008b04d50022c1344008b00030022c0b64008b03090022c006c008b078301d7400de000a00378392800de09a200378001800de0d86003782a3800de099600378263800de09860037825f800de097600378165800de103e00378195800de0f060324800cc114c1471001583928005608fa0015816080056000a0015826a800560006001585718005613f600158361800560a8e0015826580056098e0015826180056097e0015825d80056058a001581618005608420015821180056083e0015836280056084a0015800a8006608f60019822580066143200198430800661042001981918006604120019856a80066045a0019812a80066132a001982bf80066005e0019819280066148a001980af80caa001f07250007c11f4001f02c10007c0034001f00050007c1354001f04d10007c000c001f0b0b0007c2b8c001f09fb0007c0b14001f04210007c108c001f041f0007c1b14001f04790007c1094001f04070007c003c00330015000cc11ec00330019001bc0b74006f09f1001bc0eec006f02f5001bc2194006f03a9001bc1364006f0ad5001bc1384006f0363001bc1adc006f0011001bc147c006f04c9001bc1314006f04c1001bc12f4006f04b9001bc12dc006f04b5001bc272c006f009d001bc009c006f0707001bc08ac0d21002780028009e0e4a0027826a8009e0e5a00278474800ea0033000f000cc003400330015000cc112c0033029d000cc0b0400330003000cc2b8c00330725000cc0b14003302c3000cc10840033041f000cc0064004f02090013c117c004f04650013c15e4004f075b0013c0944004f058f0013c26b4004f019302d940066001e0019800680066002a001982258006613f60019823d80066051a0019814e800660582001983928006609aa0019800180066058a0019823c8006608e6001982128006608460019821080066083e0019822a800660a8a0019856a8006604aa001982bf800660042001980178006608ba001983be80066148a001982d1800660b9e001981288006608d2001982c7800660b62001982cd80066004e00188017c090c005f021302e9400660e4a0019826880066001a0019820f8006608e60019814e80066058a0019822a8006613f60019823d8006615aa0019800c800be01ce002f826a800be0006002f8211800be051a002f82bf800be0042002f812a800be0a8a002f8002800be080e002f8585800be085a002f8215800be06d2002f839e800be05f2002f8008800be0d6e002f828f800be0992002f8262800be0982002f825e800be0972002f825b800be096a002f84e5800be013a002f8026800be005e003782a9800de04b60037814d800de03da003782a6800de14d600988017c1c94005f02c30017c0b14005f00b10017c0be4005f04d10017c1cf4005f06b70017c147c005f04c90017c1314005f04c10017c12f4005f04b90017c12dc005f04b50017c1ccc005f03c10017c0da4005f00af0017c0014005f04210017c108c005f041f0017c1b14005f081b0017c23a4005f0adb0017c1f94005f00d90017c1fe4005f08f70017c00e4005f01e501c04009e001a002780078009e002a0027815c8009e0512002780028009e080e002783928009e08fa0027826a8009e09a2002780018009e1616002783618009e011e002780af8009e00a60027827d8009e05e60027816d8009e00220027828f8009e01ce002782648009e098a002782608009e097a0027825c8009e096e0027825a8009e13960027804e8009e00920027804c8009e127e002781f28009e0db6002784af8009e0cb2002780f68009e03ca08f6800ac0a74002b02c1000ac0014002b0725000ac1354002b0ae3000ac0054004f03bd0013c0d0c004f08010013c2b5c004f0995038640056053a0015816080056000a001583928005609aa0015857180056058a001581618005608420015821180056083e001583628005608f2001582128005602b2001580b28005600360015810480056002a002784328009e0e420027811581a42002b02c1000ac0014002b0725000ac1354002b0ae3000ac2b5c002b070d000ac26540689000f83928003e08fa000f81608003e001a000f80028003e09aa000f800780056002a002781d68009e02ca001a800ac0054004f000f0013c0a74004f02c10013c0014004f07250013c1354004f04d10013c2c2c004f09fb0013c0b14004f02c30013c11cc004f041f0013c0824004f05450013c2b5c004f0a510013c0954004f070d0013c089c004f02230013c0914004f06ab0013c174c004f02a50013c0a04004f00230013c0024004f03130013c05640621) (ReplayFast.packedGroup 3 0x378432800de10c600378193800de09b200378229800de09c20037835b800de0a3e00378264800de098a00378260800de097a0037825c800de096e0037825a800de0e660037800e800de0e4200378383800de10be00378396800de01f20037801581fda003b0725000ec1354003b04d1000ec068c1495001b80078006e053a001b81608006e000a001b83928006e09aa001b85718006e13f6001b83618006e0a8e001b82658006e098e001b82618006e097e001b825d8006e058a001b81618006e0036001d83ad800761042001d8104800760032001d823d80076008a001d852b81c320037000d000dc003c00370015000dc0a74003702c1000dc1c94003704d5000dc000c003709fb000dc0b140037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf80068003e000a000f83928003e09aa000f82688003e0006000f85858003e15c6000f84fd8003e0d86000f82a38003e0996000f82638003e0986000f825f8003e0976000f81628003e0586000f82108003e0846000f820f8003e0d8a000f823c8003e084a000f80588003e001e0015800a8006e00360037816e800de13e2003781dd800de05ea) (ReplayFast.packedGroup 0 0x3e0582))))
def a21 : List (Nat × Nat) := [(7,0xc00518204092030), (12,0x2000fd07a03c419a09d), (14,0x2000e1060028c13e09d), (19,0x6340a003fc1800a304f8264078030), (23,0x3f41d80db068033c19a08c), (34,0x4001fe0f5078833c1900a3)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x270003c0a34000f00150003c003c000f02c10003c2c2c000f06c30003c151c000f04cb0003c131c000f04c30003c12fc000f07270003c1144000f044d0003c011c000f024f0003c28dc000f05a30003c1ec4000f02a50003c0124000f08d50003c001c009b06fb0026c1b54009b06a501a4401260626004980af80c32000f0007046a4011e000a004782038011e0006004783618011e0a8e004782658011e08420047820f8011e09ba004781838011e0b42004781ae8011e0982004783a68011e00220047825e8011e111206e2801bc27ec006f047b001bc0b04006f0005001bc1c94006f04d5001bc1084006f0423001bc107c006f06c5001bc0a3c006f0425001bc112c006f0029001bc2164006f015f001bc0e7c006f023303a84006e13f6001b823d8006e0582001b82108006e0846001b820f8006e0d8a001b81478006e084a001b814b8006e07da001b800d800de00520037842c800de06f2003780af815ba004f00150013c003c004f02c10013c0014004f0b0b0013c27ec004f04210013c108c004f041f0013c1b14004f028f0013c1094004f00990013c24fc004f02970013c0fe4004f03f50013c006c004f0027001bc11ec006f0029001bc2164006f0379001bc057c0add00298127800a6047e05a28013c0e8c004f074901a94006e1466002c800ac003c002b02c1000ac0034002b0005000ac1c94002b04d1000ac000c002b0b0b000ac2b8c002b06c3000ac151c002b04cb000ac131c002b04c3000ac12fc002b04bb000ac108c002b0421000ac107c002b0425000ac15ac002b04b3000ac1b14002b0479000ac0b74002b09f1000ac0e84002b03bb000ac0bd4002b0865000ac1364002b04e1000ac1adc002b051f000ac0054003703bf000dc295400370707000dc023c00370a37000dc007400370841000dc2184003703f5000dc002c00370407000dc02740131001583928005605860015816280056001a001580078005607420015824e8005607520015805a8005600060015816e8005605ea001582688005608f2001581dd8005609b200158270800560d6e0015828f800560992001582628005609820015825e8005609720015825b80056096a0015839980056084a001585718005608420015821180056083e001583628005610ca001584f880056000a0015826a80056161600158361800560a8e0015826580056098e0015826180056097e0015825d800560e5a0015842e80056002a001b84308006e080e001b80098006e0c1a001b80148006e013a001b80138006e0076001b84318006e00fe001b83588006e05160a12800ac1c94002b04d5000ac1094002b000d000ac2b8c002b0421000ac108c002b041f000ac1b14002b0479000ac2194002b072d000ac003c002b03a1000ac0b04002b0005000ac1b0c002b0547000ac132c002b04c7000ac130c002b04bf000ac15ac002b04b3000ac0074002b0739000ac1c84002b085f000ac0e1c002b001f000ac0ffc002b0841000ac0fd403c1) (ReplayFast.packedGroup 4 0x1380268004e004204548003c0014000f04070003c009c000f009d0003c0a34000f00150003c003c000f00030003c27ec000f07250003c10b4000f04290003c108c000f041f0003c001c002700130029c127400a70053002bc14fc00af0451002bc095c0b09005380028014e0e1a005381608014e0e4a0053826a8014e09a2005385258014e034e005382038014e0006005385858014e00a6005780ac8015e0622005781b38015e0022005785168015e1112005783b48015e06a6005780e081d5a00a700050029c101c00a707250029c135400a704d10029c000c00a70b0b0029c108400a704230029c107c00a706c50029c0c4c00a703690029c004400a70a2d0029c222400a707690029c205c00a701c103ab4004e0842001382118004e083e001383628004e051e001382128004e10b2001380ac80e8a000f00050003c101c000f00270003c0274000f028d0003c0054000f000f0003c0b04000f000d0003c27ec000f047b0003c00dc000f00070009c10c40027043f0009c112400270a2f0009c011c002700130029c0c1c00a7035d0029c00441201001381608004e0e4a0013824e8004e009a001380248004e1202001380088004e0026035e8026c0ae4009b00030026c27ec009b07250026c0aac0ac90047815c8011e0582004780018011e13f6004782108011e08460047820f8011e0d8a004783928011e069a0047840b8011e02be004782b280d42000f09fb0003c11ec000f00050003c101c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4bd0008c1adc002304fb0008c2654002304b90008c1cf4002304b70008c0564002304b50008c13c4002307170008c0f74002300130008c11440023044d0008c1b94002306dd0008c004400a708550029c1bd40c21001384fd8004e08f6001380018004e0e4a001381628004e08e6001382118004e083e001383938004e145e0013821f8004e0afe) (ReplayFast.packedGroup 0 0x2304c10008c147c002307710008c25840023))))
def a22 : List (Nat × Nat) := [(3,0x1fc0c0051827c10205001f00c003a011), (8,0x7023579970afe11c08804001fc0fd078833c14609f04e02040e00600260120082030010007402200e), (10,0xf0060028c102030), (13,0x7f03e41e20a30408120082039), (19,0xa003f81800a304080f8078030), (20,0x4001f20f40788324170099), (27,0xfe07c83c41800a304f8264102048), (35,0x3f81f20f105b02a01460810380120082028), (36,0x3f81c00a304c0204082018), (38,0x10007f03e41e20e106482d8146070)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1455 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1455 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1455 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1455 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1455 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1455 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1455 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1455 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1455 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1455 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1455 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1455 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1455 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1455 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1455 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1455 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1455 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1455 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1455 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1455 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1455 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1455 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1455 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1455 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1455 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1455 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1455 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1455 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1455 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1455 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1455 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1455 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1455 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1455 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1455 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1455 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1455 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1455 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1455 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1455 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1455 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1455 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1455 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1455 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1455 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1455 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1455 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1455 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1455 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1455 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1455 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1455 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1455 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1455 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1455 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1455 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1455 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1455 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1455 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1455 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1455 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1455 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1455 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1455 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1455 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1455 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1455 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1455 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1455 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1455 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1455 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1455 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1455 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1455 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1455 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1455 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1455 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1455 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1455 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1455 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1455 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1455 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1455 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1455 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1455 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1455 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1455 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1455 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1455 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1455 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1455 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1455 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1455 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1455 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1455 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1455 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1455 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1455 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1455 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1455 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1455 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1455 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1455 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1455 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1455 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1455 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1455 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1455 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1455 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1455 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1455 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1455 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1455 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1455 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1455 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1455 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1455 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1455 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1455 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1455 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1455 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1455 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1455 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1455 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1455 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1455 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1455 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1455 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1455 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1455 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1455 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1455 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1455 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1455 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1455 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1455 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1455 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1455 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1455 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1455 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1455 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1455 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1455 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1455 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 60, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1455 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9276) : outRef i%2≠0 → outRef i/2<1455 ∧ newAt (outRef i/2)=i := by
  by_cases he0_72 : i<4608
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
        · by_cases he63_67 : i<4288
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
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
            · by_cases he69_70 : i<4480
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
  · by_cases he72_108 : i<6912
    · by_cases he72_90 : i<5760
      · by_cases he72_81 : i<5184
        · by_cases he72_76 : i<4864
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
              · by_cases he79_80 : i<5120
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
        · by_cases he81_85 : i<5440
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
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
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
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
      · by_cases he90_99 : i<6336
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
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
    · by_cases he108_126 : i<8064
      · by_cases he108_117 : i<7488
        · by_cases he108_112 : i<7168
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
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
        · by_cases he117_121 : i<7744
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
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
              · by_cases he124_125 : i<8000
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
      · by_cases he126_135 : i<8640
        · by_cases he126_130 : i<8320
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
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
              · by_cases he133_134 : i<8576
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
        · by_cases he135_140 : i<8960
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9276 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9276 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9276 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9276 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9276 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9276 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9276 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9276 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9276 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9276 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9276 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9276 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9276 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9276 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9276 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9276 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9276 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9276 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9276 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9276 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9276 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9276 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 47, newAt (1408+i.val)<9276 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1455) : newAt i<9276 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
      · by_cases he17_18 : i<1152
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
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
