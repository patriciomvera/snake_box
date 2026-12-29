import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x4d253311a993484ce13304c54b501580561138096a130c9eb13453404cdd32f4ca53224c513284c4c9a607689a7268c1d6268932d065c11f23cc11c23c8414113c60b0fa447418983f61c313274c7d31115dd3101a906a1071d30f194c113044857415cc21e08741ad06b018e0658190 else (if page < 2 then 0x4da13654d413474cd53674d913464cf8bc54d993634cf531b32ed3624d813584d4934d4d1533c4ccd31a3510d4f286ca262868c732894d4a3514987261898e2614c41310135f4d313444ced3324ca93234c64cc51d4474731b075031a468119d067b4d2d30e1fa0a6b1f8ca711f94a68 else 0x263c900236089420287531ab8686161850208a81e0067012703912704b79305494d2d849212524b5d3004899193464519842890a02e34b972e391a247f4b262ca8f903d7d19f3e310ba3ca0eec3ba8f223c84f8a3e20f443d0cf423c94f243b70d0c3434d1235b8d0e3450d6f3454d70)) else (if page < 5 then (if page < 4 then 0x1aec6b91adc6b41ac46b017905e117585d1173c5ac16ac5a8169c5a316885a1165059316485911640588145c3c20ef83b90ee03ad0e6037a0da83690da03660d4034f0d3834d0d243480d10dc83708dbb3694da33630d893540d47350ccd5331cca831d4c453020af82ba0a93289c9af else 0x317cc5a3164c5830c4c2f30b8c2d3074c1c3048b862e14b832e08b7a2c64b182c5cb162c3cafc27589cb27209c727009bd26f094024c493024bc92a248c90b242079d1e607971e587881e1c7861e147841e087811e0077f1dcc76b1d9c75d1d686f91bd86f51bc06ea1ba06e31af46bc) else (if page < 6 then 0x459d2fa4be12f94b592c849dd2c94ae92b8410104f4545261413523745391ff412d14d47e914b4118f483d14ee03b84d8723fcd401aa8cb61d14a161d0cba11d10a1319c8981196cb3919b897c1554bd823588d52bd0af32bc88d3227c89e153851214381cc03f53994e58d5a355ccee else 0x2f1cb712dc08b42344cdb2ccc9e225248793538b9c3618d0a32507010cb8d3e34fcd2c34accca3324ca13280c6335b4d49352003230ccd993684dc036e53954e4538b4e293894e193854e113834e093814e0137d4de13764dcd3724db0daf005c2a621701fb4c291a3469d1a64695299))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x31e8ab30bec14007a415b057525c3f38f8648c10b649ad06b3c0c17943190c83bec2153c6cefa3c1cfc749b0fa63ec527f4a74dd94e4c62c23083ac3724b7f0bac692349138e482470217acdd700543d137380ef3f6cf752f34f642fd89ed288538c45050ca4b185080028509311cbc8 else 0x347c2c634b4b342e74c65279094b332cb9e2cd4c35245491632485582394123253519e2c881752cc00fa03e456e06a09f124b12414264f4f26102114818f3a3b5523a3b38e324ad883407f471f14d810507000021bb02e8007085931d88b1230c17205c41332fb4bf00a1828e0b84ab1) else (if page < 10 then 0x3e0d01b36b8d600db83810d545b11b1859d3570b1422b82e70c701e30a5883300889a92368141225c83607942b7080c2ca0a3017323289542e58b4a35a4d230bdd15f061d38f22b052834f495023f08fb3b983c6342044845b0a231498cd6003c8ad4e48a7314b44a3149cd834e50aee else 0xf1c79a24fc5ec31847ac1c0c89c22747543c40e0c12b8966361432830049763f48143195095b1d2467a345c613158cb6b3c503ee08f0245081821026c02da00cc04b2cc49022f780ad3498ab70a28305264822f01346930fb084f2a6416525acc5330b02072ac81c403541171bc8958)) else (if page < 13 then (if page < 12 then 0x28886113d6861a3680d583f84d591e947a01be0cf133cd2ec015805700fcae613b8205408410e0e1488522401373fa12a100a8f1f33ec8881e409d53b18f941430f9c3728f8f04e427f1d2c9883cbc98c236455041b503f221820922c0d6b34809991ccc298275024e06b8677161cc5b else 0x4ba91994e5d1472e28529264c2482ef8adb0ea91421604b2918e0d6a35a055a2a946400b9852a36741bf3c4c1603fe938d3d2c03e0c602ab028801b0a8485f0a5c2932f882411324645082c31e2124dd048541af0a5066107b42081cdc68414f81c522e4147084c79b44f0ee52860957) else (if page < 14 then 0x3b90c3e3c7488c3b488892bbcb5c1e50f4c2ad4cf8006019d46c451030c118f1becd5b3418d07374cd7a323c050159056c0514d840830d6c1c7412801488aa46b028306886ad3cf92290988997288137b4de828808b8dd441788e901543120f10c60220d2283f7502047e509f35fd2b3 else 0xbbc2a42e484a210c004f14b8b9334146f31c0064601303191870308058820206f853d009030f086469509dc82318483d407443cf3c60b8c21403ed1ce47523e2461425390a71c4123d4df137e359c72117a4d66039c1e23d28eff2aa0d8217e0d6525801c2072d03a017421a00a4eca)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x485d10c49c523e4c3110f422910340191093a35022464120b48f12753a4117b409d1b844691180e743470e103710eeccf725047221788374131856509c0afa023060e287901841a42ac012426c29b501e31ec884385c8822b6847a01790431188d1c346c7bc195c5ef2d44dec1fac880 else (if page < 17 then 0x3a70d2f32dcccd3144a8b2a30ef849d0c6d08a513944dcc383378c6644d819b031107a3ffc3361ffd30b3abc0c24a4d262437d01347cd13447c92383ef8bf403800c5328d29e30e8c6830dcf2d3a1d2b941392844afc32b4aed0320cc8c802a352084474c3d06691d74494fe9426930d else 0x548ebc3af51863bbc6f13b08f0b33848bf34e0a014754f1e4128c6f49546c43804c9a3c98cfa366861b27f4b6427b8a9231e500d4090fee400102f499c6882f18dff1a352b54bb4872035cade1909120466d0412974a5c4a0c7bd3e00f9d443508e3c2412549c8126077412403880e3)) else (if page < 20 then (if page < 19 then 0x4b0c7040c188633224cab34d80e83b012c205f524b15c42dd139425b05ad27c3904a6910752c432b40ea45203530fe87d44600c9b0374fe02090c2945d086e215806519248dd2b14a5938a0eb315204d21b1c5b229d0c2a0634412103444730a00892388c9c0b582c732642272298c8c else 0x388cea23c1473a05d8b470bf0baa3dcc64b206ce023fc4b6914e4ecf31110b049a115803a52b7486c0e13908dda40312224bf108132612c1373d1524750955283d0393c5857b4528fcd0c4c953433064121e90010aa0a6a19890420970efc41f5074448cec134dcd334038c85320c20a) else (if page < 21 then 0x618fe6401ce2941fce5a0cf52a4487434616cc5ae49387ad3ae8c8647dce5b2e407be3bdc34534d00e6021c2a0019016e1c68b5936c0d5e33c0ec73f4cfde38b8c8112a4cdf21684cd04851da47d9010315cc8b34e4ced34f091a19e0caf45e40b83ec8919498d3874840e65321c310 else 0x20087f91c1c0ba2b390f10c28d63373044202acca4329cfd80a049fa190cb032c84e841b246c143406bf430c33a017c7ca33acd302ca0d9736acda736dccfc3af80df2eb0dbf275c8123ac49014b381883da8b633e64682305ccae32c92582094ce616bcdf016b52443900fd0300cf4e))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x49bcdbd42bc2ee02dc0b6026486d0ad8c62010c8a32c74ac2284095f2ab001602f0f963eb856613e897a2cb920c0394f2e2a40d032a0473425911ad27c92072b10c1e3588aca1818c163bf857a0a7c8673e54eb64074fe54950a913640d5f3e602fd034864c025c8913aed0523758aa2 else 0x1f746471b0ca0d2a8449608d861e10f460845a87c9236c7311874df300e486b205064f0c3429919340b30be887407b87b410306650350be61ca48702ac0a0721d444a1f0068b2e9829a307cc203090c250ec82cb0f9824b17d4b2c200c6510ac870b27fcc261cc02e90b08f231c492c0) else (if page < 25 then 0xe3c3914230a7a29f85c64524456280073e1cd89e50ce070e0cec4330ba8fca01c51194764444115508710fd08839acff025b003a101862018ec2581ec4e2702485fd19486580b7d026440808b18cc4ac0af460302851b910f8abb3788df73e8047e00ac4651104321283088a37810d9 else 0x2a148220e4035a197465e27a09e71f447cd19ac7d22b80fcf39a441e1370ab90740356137835e092911125a44e74048fd63bd8b9b1780e26298c5963e5ca781cd4b20171cde50b347db17110841bac16c0c0c4d4134ca0a3884abf0a3ce9b17207f70c0107c41dc7e936e09790850a05)) else (if page < 28 then (if page < 27 then 0x391828208b0449192840f091849c0950d7c2ff05000f0c4ca01bc9772c103f11b00d76093024d18dc40145c460f36cc9713a7859f18c02912004036025871327cc8651c2072417ec5fc20587c14478ea532982490978fbf4028843387cfdf38788c82040d1938508c119211702c54a5b else 0x21f0a950bd031a2ae0d7313542850f90869097442c0f94235126824f0d940691118ad714c07171c6471b243085e0a40a643460ad63370adf33746070b385dd1e2cd1600010643440e2237c4d783ebcc78282c63a407cfa12198e2b2b00d773444809177890d474890e423c9133f2088e) else (if page < 29 then 0x243c8081ec83262778d1d1c9442b117044510d44370ad082b342c2be383cdb21eb90782ab421f338048720303bd21a0ad82d787d00c107cf0bfc38220a031135d47d53864e0409f006e33d0d8d2a00a661250d9127d02fe0c746360100947102c82e210084103047b91c60a7d2978b80 else 0x139a0f708760c9c3292098fc9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x4a045ab1fc0d221d74d17019c8130770cbc176006801acfc1292d2814a0528134d128107f0f211d8400016e04db271820132c8d661d089c702f8a3e24c0d691ee4f4b14c439d1ac4a072a28ee2211806907cc6623c34a2f1ff89ce28c060c1e9873f343455d293c58a2bc07b828b8ef1 else (if page < 2 then 0x4a052814a040b5176528103cc08e358059a30c0f2a153026e0a7d28130b46a015dd2814a052814a043074a04cdc4a049cd16d92814a04a2900d05f44a0528117b033b0eb0d6116e8d6f16ed28134dc5d31d4d28114e92814a052814a0495832dc26205c4f2c4a046ad16e52811759281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a04c2b4a052814a052810bed28133ed2814a052814a05281024d2814a052814a052814a0459e025928133c09c03c89281)) else (if page < 5 then (if page < 4 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a0528110d92814a052810f212814a052814a052814a0515e4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281) else (if page < 6 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a04c584a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281116d2814a052814a052814a052814a052814a052814a052814a052814a05281) else (if page < 10 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281)) else (if page < 13 then (if page < 12 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052811ed92814a052814a052814a052814a052814a05281166d2814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281) else (if page < 14 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else (if page < 17 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281)) else (if page < 20 then (if page < 19 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281) else (if page < 21 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281) else (if page < 25 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281)) else (if page < 28 then (if page < 27 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281) else (if page < 29 then 0x4a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a052814a05281 else 0x12814a052814a052814a05281)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x13b097cec23fec07602b00dcdc25f37094cdc23f37088ff03b80fc06f3605b00f8070037019009802d3605b01d8070037019009802dc406202f008f101880bc053880bc052011e203101780b7101780b40232f096cbc2532f08fcbc23b2f08ccbc2232d08ecb4223f80ec05e02bd602f015802f580ec05e02bd602f01680aef01680ac017d80bc05a02b94847f480a404e009dc05e027003e701780a404f780a404e007dc05e029013e101080640238404201d008e1010807403308074032011c202100f80470808403e0198403e019008e1010807c03b1f08ec7c2331f088c201f00d805e3a111b603b00f806fb00f8074037f00e806c01719088e102c80840335c03e017003ee01f00b801eb807c032017dc03e01900bcd00e804401b6807402200d9a01d006802ed00e8034017080640220099202900c802648064022009,0x9f909e309cd099f09890973095d0947091908b50851082307f507c8079a076d07570741072b071506ff06e906d306bd069006620634060605d905ac05960568053b050d04e004b304850457042903fc03ce03a003730345032f0319030302d602c0029202650239022301f501c7019a016c013f011100e400b60089005c002e0000) else (if page < 2 then (0x17f0b8dfc2c37f097dfc25b7f08fdf42e37d0b0df425b7d094ff03e81ec077790b8de42c379094de4223fc0f207702bdc42c3710a7dc42777109bdc425f71096dc42537108fdc42230207103681a6040fa071036f1036813405bf40e206d016ed035813405bf40da06b026f103681ac05bf40e206d035c081e40e2069f206902480a7881a4092029f207103480a74819c092029f20690338127881a40ce049b0853ec212fb084b6c2129b0847ec211db08466c21118103081740b3f40c205d00ee102e813403bf40c205d026e102e816c03b840ba05b026f90308164033840b204900ce102c815c0334f097d14213fc07e02f00fff01f80dc05ff80dc05e01ffe03f01d80bff01d80bc03ff80ec06e02f,0x881086b0855083f0829081307fd07e707d107bb078d07770761074b0735070706f106db06c506af06990683066d06570641061205e305b505870559052b04fd04cf04a004720444041603e803ba038c03760360034a0334031e030802f202dc02ad027f0251022301f501c70199016b013d0127011100e300b50088005a002d0000) else (0xa9014d3809e9404b420219f00fce80766c037320199700bc880463401b1600b89004c3801e1400bfe0f706f82fe020fd07d8376020fd07d83b7fc1f60eb05dff83ec1d60dbfd07d836c177fa0fb07582eff41f60eb06dc041f20f7074fc83dc1ce0b7f90748324153d20e706482a7e41d20e7054fc8364192099d906b83241337c0bc05d82c815409a01d7d02f81780bb05902a8075f40bc05d82c815409a01d7d82fc1760abfb05f82ec1677c0b805b82c814c09601b7b02f81700b7059025806dda0b10568237ac1760ab045f582ec15a0ab9d04d825411bb60bb04e826e84132095044db827c12e087b704c825c10f6209104682268412208d044e682b412208dcd04e824411b9a091046822eb412208d045ce824411a08bc9054824411392099048822724122089043c081e40e20618103e81c40c30207d03c8186040fa079038c081fc0e20618103f81e40c30207f03c81c6040fe07d030c081fc0fa071,0xb000aeb0ad60ac10aac0a970a820a6d0a580a430a2e0a190a0409ef09da09c5099609660936090708d808a9087a084b081b07ec07bd078e075f0730070106ab065505ff05d005a1054b04f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 5 then (if page < 4 then (0x7c027813807800f0073c013c09c03800780399809e04e013003c01cb604f027006c01e00e56027813802c00f0072a013c09c0140078039f80f804c01f00f0018f807802600f007000c7f02e813007e01d0063c017409803800e8031fc0b604c01f806c018fe04f02600fc01e00c7e027813007c00f0063c013c09803800780319809e04c013003c018b604f026006c01e00c56027813002c00f0062a013c0980140078031fc09c04c01f8038018fc04e02600f801c00c7c027013007800e0062e813809801d00700316c09c04c00d80380189e04e026003c01c00c7002780c001e009fe03e012007c03c0043e01e009003c01c0021c00900398180021e00e004801c00c0010e005d02400c003a0087002b012006001600438013c0900300078021f809c04801f0038010f804e02400f001c00878027012007000e0042e813809001d0070021f809804801f0030010f804c02400f001800878026012007000c0042e813009001d00600215809804800b0030010a804c02400500180084e026012001c00c004202081ff03ffe81f7ec0f7f2079f703bfa81d7b40dbd2069e7033ee8177640b3aa055cd026e48126fc07f66033b1018d780beb405b5602b,0xde30d9a0d510d080cbf0c760c2d0be40b9b0b520b090ac00a770a2e09e5099c0953090a08c10878082f07e6079d0754070b06cf0686063d060105b8056f052604dd0494044b040203b90370032702de0295024c020301ba01a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3f81f80cc03f01f0099fc0f006601f80e004cfc07803300f80700267c03c01980780380133f81f00c803f01e0091fc0f006401f80e0048fc07803200f80700247c03c01900780380123f81980c803f0130091f80cc06401f0098048e006603200c004c0247f03e017407e03c00ebf01f00ba03e01e0075fc0f005d01f80e003af005d01cc0e003af007002e80e006001d7e03e016c07c03c00dbf81e00b603f01c006df80f005b01f00e0036f807802d80f007001b78038016c07003000dbc01740b603800e806dfc0f005601f80e002cf006402b00e00480167f02e815807e01d00b3c01740ac03800e8059e00b605601c006c02cc805b02b00900360165d02d815803a01b00b3f81e00a803f01c0051980c80540130090028fe05d02a00fc03a0147802e815007001d00a3f816c0a803f00d8051740b605400e806c028fe05602a00fc02c0147802b015007001600a3e01e009e03c01c003df00e004f01e00c001ee004f01cc0c001ef007002780e006000f7802e813c07001d007b8017409e03000e803dfc0b604f01f806c01efc05b02780f803600f7c02d813c07801b007bc016c09e03800d803dc00b604f018006c01ecc05b027809803600f6402d813c04801b007bf815809e03f00b003d6c0ac04f00d805801efe05402780fc02800f5b02a013c036014007ab015009e01600a003df80f804e01f00f001cfc07802700f807000e7c03c01380780380073c01c009c0380180039fc0ba04e01f807401cf005d02700e003a00e7802d813807001b0073f813c09c03f0078039f809e04e01f003c01c,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 6 then (0x1de0e7053fb83bc1cfee0e9073f5839fec1ba0dbf706c835f641ae0c7db06bed83575c1abe80bc05c02c8148094f504afa8297d417b7a095f505cdc8297d416766095b3052dd82dc1675a0a9052ce826412b5608d045cd82341178e089043c5821fe81e40ebdc0ce027ee069033db025806fb81640aff407a01dfa03d016fa02d00efd01e80efd01d8077d01d80b7c80e4033e4072029e4052019f203901bf203700cf2037014f500af501efa025e404be80cf9019f6037019da029012d60239c047d00c80576013b804eb00d802ee009003f6a3abf40396ff03f01e007e03e01c3f81f00f003f01e00e1f00f007001e00e0060,0x799077707550733071e06fc06da06b806a3068e06790630061b060605f105dc05c705b2059d058805730551052f050d04eb04c904a7049204710450042f040e03ed03cc03ab038b036a034a032a030902e802c802a7028702670253023f022c0219020601f301d301b301a0018d016e015c014a012a010b00f300db009200490000) else (0xf307420be05e00f8079d10de4170038e806ee0b801c6a0325053029004c024d3864a0a401245f06f017b1b17e416c036bf45d105600b2fd1744150028c905f60a00104c224c83b00d9978c6a0ba01d4c307a01d3811bb41c0060db46af06b03500ac054b5057f04e0072d2047003b9f1c541cc066e58717073019b961c0c1c8064e2c6ed0720193811b641b405add86c306d016b6d1ac41a8054db06af06a0153581a1c19804ceac74107801c3ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1dac1fc07eed60fc03e73e38bf0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfc5e21bfec3cfde06a3bb0d3efa169f6907f03f00fc07caa808604200180090006102f01600a003e010007c03400eb002000c205e02e01400410006102e01600a003c010007402800cfd07c83d7ac1960abfb07582afbc1d60abed07582afb41d60cb,0xb300ae50ab40a830a380a0709e209b0097e094c091b08e908b708920860081407e207be078c075a072806f606c406920660062e05fc05ca05980566052704f504b60491046c0447042f041703ff03e703cf03b7039f0387036f0357033f0327030f02f702e002c902b2029b025c021d01a0014900cc00aa00880066004400220000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xb802000e206e03601a00a17004001c40dc06802800c25c06e01f00c005e02a0074400a0030010004401c00888014006002000880380191802c00e004001900a002230058010006402c0088003f41e80ec06e02f3c01620ae05602a0121d80dc068033419408c8003e41ec0e806c02e3e81bc0dc06d8328135fe0fa07b03b81bc0bee006c83581a80c804c5c028013209604a02225006801800a404c008e006e83681a80cc04e7e03801ba0d406602734016009104702301112c03600c005a02a0067403601a00c90630223401400910470230111b00b80500264128088e005082781380980484001fe0f6077037817dbc0be050027c12c08ede05f028013e09a0477c03c01d20e60720323f01e00ed0750390199980ac04e0234114084e80703fe079030814006e01f00ccb009a03c01800b4054024b604800d8021900a804c022410c084e0066032017406001d4b807c03701800bc0540290074e817403e01d80e405401ae806ed03501980c9c08d63fe0ee07383781b40be05d02ded30270039698130018cc04e024011a08a042554005001800918030812407001900a0047401980a004e024411c08a0440212aa0214014006cd05e0274134099048de02c015a0aa0520232f808003e81d00d805c01e6e02f013a0990488232fc08003f81cc0dc03e9601c40ca03b01780b7ab1c0c1c8071036819805bbb0d5fce0c705c02c01520a4fc07003741b40d404e7f03e01ee0e606b7203501980c805a02b0150044012e406a033019004401200500180090d03901680ac0540094361fb834019405002579c3a305f02f007c03c,0x1264120d11b6115f110810b1105a10100fc60f7d0f340eea0ea10e580e0f0dc60d7c0d330cea0ca10c570c0e0bc50b7c0b330ae90aa00a570a0e09c5097c0964090f08b80889084007f70793073c06fd06e50682065d063805ef05bd056604f604c4047b043203db0392034802fe02a5028d024401fb01bf015000e10097004b0000) else (0x1da8d5e07203501980c91e030816c07c03b010007c01dc501c8064bf60b601b63705d00eb5703300997e015802cbf00a80146db06d016b2e02e80758d016c036d0c0c80245d105602a0058028bf40ac05400b0051c08d5e05a02b01523005801b808003a01900b5b02000fe07a03b01b807c03801b80c804d3605b01d807c03801b80c800f2c02680f005e02d01500a72c15c0ac055df02e01640ae054029c12c08601b4a006e03001680a404c008f607382f816e0b205480da5e046013005801c008003ca408c02600b0038010007b081d80bc05802b811802d6102500a803400e006002ee007f03e81c40a002f016e6032016c0a801b00a2000fd07d03e419a0bb8003fc1f20d505b8266ec14009d04a02441177803e81e40c2049014cb007602f01680a4019fc0f807b839816dd40ae05602ac115cc0b6057029c10dfc0fb0750368175ac0b604f025c10da809c04c0254109f80f807a83901a90007903b01d00c205e02c01400700208003e81840bc050010007402800cb002000e206102f013404001d8c01840ae03701000640291801b8080032014008801e3805c01e008003a014005c20090028008002400c004ae01f00ba05a02a01300392e03700f806002f013003a1804c00e004001a00a00258010006102f01600a0020b002000c205e02e01600a12803400e006002901300925806c01e00c005a02a0124a00d003801800a40480089400e006002901300900111002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a5c06e01800bc0540260075c00e206e03601a00a0030,0x12f512a91245122011fb11d611b1118c11671142111d10f810d31094105510160fbf0f350ed10e7a0e4b0ddb0d840d2e0cd70c800c290bd20b7b0b320ae80a9e0a550a0b09c109850949090d08d108950859081d07a0073006cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 10 then (0xeb06682ec1600ad0466682f015a0aa05482479f83f81f807e03e73f07f03c00fc070ba409c048007002174813c09000f0042e902601200180085d204f026003c018ba409e04e007803974813809800e00639f83f01e007c03870035416c06001b703011c001c40dc06c02800f806002f013003a000fe07103381780a003e01800bc01d40078030010007403401400880380196c05e02c00f806e026010007c03200e8003c81d00d006102f01600a003801072035019006e02f01380480140048003f81c40d605e02800f806002bfa07103700f807602f01680a404d1003881840600200088038011f80f007703781a80c80560117f03e81c40c205e02680ec04110038818406001f00880380191e02f00f807602000f807401d0007d03081780a001d00c80325c06e01b80c005e02900f803a3c05e01d808003e0160074a00f204901800a40480089601c40d603b01800b4049b80d803b01b80bc05a029db05f02f01760b205500eafc08003f81c40ce05e01f00df5883c00e1ac40d40660324b80e206e01f00dc05e0290076382b81500a7aa802900c8028013d5cd63ac4047ac4027d58e0607d03881b40cd2e03881b807c03701780a80538d015c0a801b809f1b174415c0a801b809f6016e0a004c824410f5f8120010d620e00304001f40e206e02680c004001d008c001f20f407803901b00c805c02a3a01bb40fa06d03300b6aa004efc08003f81cc0dc05ee8007202d01580a80120050018009d00dda023e7c6edbf02000fe07d037017807602f8003081780b005001c008003201600a58010007d030816009a020008f02357804f811abc0e7da8e073a05d01fc0ba05b01f00f0076032,0x133c12f312aa126b122c11ed11ae116f113010f110b210731037101f0fa20f250ea90e2c0daf0d400cd00c610bfd0b9b0b390ad50a710a0e09aa095308fc08a5085007fa07960771073f06db06ac066d0655063d062505d90575053604ea04a1047c045703e70376032a031202c802550230021801b4013700d300ae008900710000) else (0x1740120010aaa0e004f018003d5541c00a803000a2e802600315541fc0cc03f0132e8027803d74013801cba05a70115d22d4808ae9169c13c02200f7c03c01c80c805c02c01520a40447403201700b005682a41300900425d004e02600420119701fc0d603b01b80c005e029d62073cb812e05d02b815806e01f00c001d8d016c0ae03f80fee008003c81c40dc05001800a7f419a0a004e82501237807c038010007c03201600a003801174813c09c03080840332c03e81ac05e02d014df010007d03a01b009a01db002000c205e02e0140033cfc1f80f004081fc0c30006102f014009a02d00e80666c0b603b00f806e02600b5e010007d03c81a00b0038e805c02c015a0a90444001840bc04d01e00740320118801c40a002900f806402200e8801c40a0029010006402200e8e017004001d00d0033700f807803701780b405402900665c05d02b815802bd003e01b80c005e02a014809001d55017609d04d026412200a0026ec2aa04780bc05401f00dc04001f0070013e41ce0be05b82c8152036c680b605702a004fd00d5e17e04001fc0fa06e03201780a803eaa812e03700f805e02d014807c009d58e060e607201980c9d58e0617007201f40f20710370140061b80bc03e01800bc04c02000f805801d0007d03881b80a003e01d80bc05a00e8003f81c40ce05e01b80c005e02afa05002680c004001d00a004401d55025c06e01f00bc05a0290070012000fa07a03a01b007c03b015006aaa01f40e204d0180074032011fa07103701a00c205e0268083e81d00e206e03081340780309781600600290130080032008b802000e206702800bc053e00cc03801680ac0540267803200e006a03301900911c02e00ec04001f00e8032e007d03881b80d005001847009a03b010007403200bc005a02a01000740340058c015c09202000c801ed415541c009c03000725006801b80bc05a029,0x15a515801541150214dd149e14791454142f140a13cb135b12eb12ac1248123011bd117e111a10d1105510090fbf0f680f110ec50e620e0b0db40d6b0d080ca40c400bf60b870b480ad90a7309e60990095108c40851080507850709068c061c05ad053a04ca0464040203a0033c02e5028f023901e2018b013400e00096004a0000))) else (if page < 13 then (if page < 12 then (0x35783f00e206d03300b63006102480a403a019cd05d82c015a0a4045c700c205b01d8074033cfc1fc0f803f01e2aa83e01e00780387e833413a099048f3f07c03c00f0070e820f804f01e003d5541e009e038007aaa83c013807000e55507803800e0060d5e0e00398183ec1ee0ef072756381955025c06e03200f80760300178038009d58e0655409701c40c803e01d80c005e00e0024b80e406e03200f806e03001780b402400e00263405702a0120031c680ae05400c40230006102f01700a002000e8068019fa0cd05682a412318030812404001900b001ee90278130090030808402174013c0900308086e80278130090010e5c05d02d815c0ac05400300110007c83c01aa0a004c8246000fd075836c19b740130037011005c014004c904882281135541f80e003e0182e80270130061010d55064027809001eaaa0e00560180059d80bb05802b4118086d006682c0140099048823abf1554025a00cd05802a4140091047450218109de0ae05602ac11b600a00380180080032014008803801178092037017808003e01900a003ac008003081780b005000edc010007103701b00a0029bc05d02c015c0ad0520230115d00dda07103501a40537e8ba20ac0540096e9027813809800f0057801be0d906a0320131fa0f905d82e01640a404a5d204f0270130061010c700c205b01d808003a00c8003881b80d005001c00c005202601270307801c38181c80d406603265c09d02e80e603e01e00aae9026012006101080763c05e01b80bc04001f00c803b8017e0b10560180059100308124060019008803a740ba01f00f0076032006802f8185e01f80f807801c8092019ba40b704e025c03c01c00c55507803300e004c,0x139a134e130412bb1271123211f311b71178113910fa10bb107c104a101b0f810ee70e4f0e100dd10d610d250cce0c750c360bf70b910b3a0afd0aa40a750a3609f709b80979093008da08b5085f083d08010785071606bf0668060505b9057a052e04e5048f044303ec036f034a030b02b20266020201b9016200fe0098003f0000) else (0x3a81cc0e4f907503a4153da0e7ffa0e607202ec1600ad0525f02f01760aa050027411808b01d6ec009dfa2e884b01580a802680f006002aaa8110038813406002000c804401dc0c0fa07b03301900778d8ba20ae05401c40639781740b604800cc021ee0e705c02c01520a4ba009e04c00dc02fce0be05c02dc16409601b7d03c81840bc05002480a4040019ed46ed07801c3b51abc1e00708003081780aa05001c0080032016b801e40e206e03081240616003081780b805002480800336c07603700f807003701900c005e0260075e02c00f807002000f806803201600a76b08003b81c80de06a02f80fc078c205e02e01600a003c010007402800be805802a414c088ba011804e026007002000b00233413e09d048f6a3a09abf781ac0a004f827413008e045ff03901b80c804901b80bc05a0290090038009da8d5e08003f81c40c805e02800ec06002f00763405d02b00dc03e01d80c806002f00d003b811abcaa811e030815006e02f010007c0095500dc06801f00e005e02d0148038010004dc06102f00dc06002f014807c03200ee046af0b002000f607703081780a0020dc05e01b80c005e029010007c03200edc05e01b80c005e02600f807403200ee806af0bf01fc0fa06e03201840a803edc05001f00dc05e029010006402200e8003c81d00e206e02c0140052011dd816004001840bc05002680800337c08e02000fa06c026808003a00c8003d81c40d605001f00c005e00ed6216004001f40c205e0280124041a00b704e826412208e0440212000ff07e83b81c80de05f02de800ec06001d00c804401c00bbc05c01f00ec03e01d00c803be81e40c205e028013405a019dc03e01d80bc05a0290070032000c205b02800f003e01d0064b00d804d01800b405201dbc02000f207603a01840331c03e818404001d00d00523c05e01d80bc03e019005ca00f206701800bc052024ec06e02f01680a401c0089601f409a03001680a4019e009e03801a80cc06400f77839c1700b005582a41497009f04e8264122087be01f40f206102680b65004901b80bc05a029,0x17d217b017811769171316a3168b161815a51559150d14c11478143913e313741342131012a0124911e5115b10df106c0ff00fb40f4e0f1f0efa0e970e010d670cda0c4d0bc00b440ac40a4809cc094c08d0086007ed077c070c0699063605d20570050e04ac044a03e70390033902e2028b023401e00189013300dd0094004a0000)) else (if page < 14 then (0x5b8280132094048821f7683e01e00e00380164093320910450226e80278138061010f782b81500a70435d004f02600c20219d02e80da06b01f00f0076032ba011804f027013005801bd55066027809801ede05b828013e09d047022ee007903881b80d805001874107c03800f0060aa8099048822400c004bf00a804c0240013f80f00768330159780b003e01c008003e019009dd02aa83c01900700244001f20f407382dc153748aaa0f804e01e0039740aaa0fc07801f00e1abcba05550700183b51740aaa0e00306402a014e0a10488224109dac1f80f804081c6ba07203501980c805a02b0153b51abcaa812e037019007c03001780b401c004c6c5d109b02d815003e01c00c805e016cb813605d02d815c0a801c005af01600ae03e010007c03200e00475635781cf2e02e815c0ac04f027007c0300100033b51cfc1e0070b001840bc058028013404001dba0555003d5409701b80ce03e01800bc05a00e002554011c001fa0f407803901b80cc05e02b2f017007602f010007c03a014007554094046006e03001480980400190055d004f02700b601b8003f41e80da066032c17808a8003e41e80d706382e2000c205e02680c003a01100765c09d02e813c09c01f00f006402aed40cc03881b40cc02dd625d02aaf6a3579740aab1e03080f803e01a00b003b0812407003000c805002200ec8054026012e0890424001fe0ee06f035017c09b04bf6b07f03e016c06e0308178076037013740376955025c06e03200f80760300178038009da8c6a12e05d01b807c03701800bc01dac4ba45550480042e815541f80cc03e0132e902781380900308086000fd07c837c1a80bc05c6a02ec16e09d04c82479819a0bc05682a4123740b6059ff83f41f20ee07203781a80cd05f8267ab81cb681ac0d4,0x1487143e13e513b61377133b12fc1298123f120011aa1153111410c81089104d0feb0f9f0f550f090ebd0e7e0e3f0de90daa0d460cac0c2c0bc60b570b320ab20a800a1c09f70977095f08ee087f07ff07c0075c071206af063c05f005cb0599054204e00497043303b303190299025a020e01c2016b012200d900b7003a00220000) else (0x1abcaa812e09604a01fc0f803f01b80c804d01800bc05a0290075e01f00ec06002f016809804001f00d003bf41b60be05d82c813a03ab002000f206102f0124040011e046af0b00380100061028012404001f00e8047b51abcaa808003881900a004d01f00c005e02d0070012000f206102f014007002000c8058029fe0db05f02ec16409d01d73e07203800c1748aaa0e004e0180039da8ba455504e00735899742c00cc06402000fe06102a0140040019d5e12e03901b80c803e01780b40520220070013b51abc10007f03881900bc05001d80c005e00eb0033019008003081780a805000e8066d80f206e03380f806e03201800bc01d6c03e01b80c806002d014809802c0088003081780a004d01e007403200c96047006002d012008003a014005c001f40c205e028008003a01a00a55408c00a404001f00c8050014004d6212e078019007603701800bc01d978ba212c05d02b81580a80064e817403c01d80dc05e02d00d4001c40dc04d016808002200ef207103701840bc0490180083f81840b603e01d80a803a0198e018409a03c00e80500232c01800bc05a02400e802e300790248080032014008f503a01c80b705802a4111f40be05e02ec16408b01d5800fa071030817809a0208e017009a03b00e80640232c038813405a02900edf00fa07a03c818403b6e0b005682a412208d8e018409a02d00e80665807d03880b40540298003e41ec0d504cff03e818407601f00ec001fe0f907703901bc0be05df3e2aaf3e2d3f4135783c00e16004001f40c2058028008003bac4ba455504c0063b515541e0070ba0555002dd02aa802fe81dc0ec0758234117700ad054825c12208d0446362e884a016c0ae05602a0092030ba0555039c600f206101b807c03a019d5e5d02aa83c00e1d58e0617007202000e206e02800c005a0298e00f005602000e80640172c01e00c005a02400d802fe41920a90500264129d58e066342aa04b816c0ae037019007c03000700132e04b01740ae05602a00195f806e01f00b8028009d80bb05802b4122086,0x177d16af162615d0156c14d2141e13a1134b131912cd128e11f4115a10c010420fc50f480ed80e670df70d840d110cab0c470be40b820b200ac90a720a1b09c5096f091808c10877082d07e4079a0750071306cb0667064f0637060505a105620530050b04e6049d044703d403af03580319028c023501de019500ee009500490000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x7f82fc16ffe0bf04fc041fe0bfff05f82ee020ff07cff837c13f4209f04cdf82dc13f4209f048df82ec13f12085b10548246e41537e0bb05bde82efa41920c78d042d882b4153620ad048de82b6000bc05c02c01417c0bc05c02c01417e016202c0085fa04c00b00420180085f801600840217e813c02c01080780215541c00900300042aa83e01c007803055507802a00e0028b002000fe06102d814004001daaa0f004c01c00317e816209e014007802100071037012406e02f01480466c0b603c819c07c037017805b8813407603001780b404001100770236c9abc1c80be05d82e016e09e04c022c10c05a02a00e806d55017c0b705902a410803600f806402e004e206102680b405201d00ceaf07001c40da06603000b7b01780ad05502901230007c83d01e00e407003581a80c805c02a01317406e035816c07c03b01800bc03400ee046af2aa01b80c205401b80c005e029010007c01c004e205002480dc05e029010004401dac42fc08003f81b80c805e02a00dc05ffa0f907202ec15a0a9048f5638198d02e00ae05402000fa0710370142e80270120061010f603301780b005682901380900425d004c02400c2021c680ae04801c4063d58e0612e038819007603701800bc03e011d6263409702d815c06e03200f806000e0027a02ec16e0ad0548252e802e813809001d80bc05a02000f8047b583f81f8081030f6b07f03e0102061ba009c04c02000fa079030817807e02000fc001f40f204901800a4048019aa811803c81840b603f014808003e01b00ce34057027807e037de05f02a413e09d04c8238109c00cd05f02e0138060017807ee802ec16e09e04882100c2021,0x1323130112df12bc129a127712551233121111ef11cd11b811961181115f114a1128111310f110cf10ba107d1041100f0fc30f910f450f060ec70e880e240de50d990d360cd20c630b950b080ab30a5a0a11097908fc084807d9075907030676063705c70588054904bc042f03e60366032702e8025b01f8016b012c00c900660000) else (if page < 17 then (0x4a8217681970817c0af840be05bde04bde067017ef03580bf2418e087e7064831f6817409b7409a00d8082fc1437e0bd050e10288127f81840bf840a204d8082e4143a40920099002d082741334209d048de01f007e102f807e020fd07cd282168806402a0130090004eb066832ff417b7a09db10508246020bf058df82c41437e0bd058fc82e7b81bc0d0065031811d7e03f81d80e206101f49002e8016e81575419b540935409b34093920c7044f203501980c80426c83575412baa0c9f506ad380dc05e028012808c00edd06ae883341237804401fc40c2051e206f017dc82de000be058028348164093640920098002f81780b805840017c0bc05c028284132091b904cc041fe0fd,0x84f083a0826080507e407d007af078e076c074a0729070806e506c306a206810660063d061c060b05e905c705a705860563054e050404e204cd04b8049604730451042f041a03d1038703730362034e03390325031102fd02db029f028a02750260024b01f401df01bd019d017c015b0146011600f500d40097005a003800230000) else (0x1c407c02f0150080022008c9042e68217fc1d00e705f02dc1600a9ee06f0340194097043f0035413806000e6ae042ec02801320960446b106a81840bf2f04001c40dc04901c00c0052024d5c065b801c40d606802800c005bfe0fd05b82c2a412208a044fd02f81760aa04ae5026c001fa0fa07a0334179980c804f027003c01c9f04782135881840be054e406a0330152091044fe03801980c803e0183b584040f8078fa079030812403a019b802000e206e02680c005b6e037fe07d03880ec05e02de8071703780be4c0f341a005e0285f02ec1520a0048fe833415a0aa048df02b4132091be05482741230005f02f0170091ff07c83901a80befe03001780a804001f00d5d80ee4411e0848f01fc05e02000f806bfc1be0d4ff0778392c007f03881840b00208e00f004001d00d0016f81780b804080c6c0080030817809202000cc0017c0bc05b8283fc1d80eb06502ec155e80bb05b82901297004001c40d806101800bee008003881a00c2030017e68326c0080030817009a02000ff602b415208cd006482a41400910476f835013f0005d827c1333a09904b0222b811c00fae0c9063e7023801e6812c0172408e007aa005ca005,0xdb90d640d4f0d3a0ce40c9b0c5f0c470c0b0bd90b680b500af90aca0a9b0a5f0a4b0a0109b809960964091b08d208a00858080107ec07a40772073306f706bb068c065d062005e4058f057a0558050e04ec04ca0480043603fa03a30366031d02e1028a0233021e01c70198014f012d00fd00ce00ad008b006a0049002800140000))) else (if page < 20 then (if page < 19 then (0x197c1ab7401aa0bb04f80738819407c03b01780b401dc08cba16004001f40c205e02800835819740e2051d6065d02aeb032e819758197400bac0cba085d6065d06ae702c014009203001780a4011fe0fd07a03701778d016c0ae05402000fe07902f005b5702d80dc04c01f00c005e029012003b81839010007f03901c40c805e02800f805e011d6065d0b80440100071037014005e02000e804401dd80dc05e02d014807c011ac0cba0cc0646f02f81760a004f82641090007903a01c40ce03b01b80be000c205e02480c005e019008eae06aeae02aeae002e6832c1780b00568293301900980480060021ab822002f014807c0320119701c406e02f014807e000be05682a77601840be0549400e006002901300176c19a09d04c8246fe08003881b80c205e02480c004197c098048ec05682a81536004001840bc05501058010006102a814004155005e00f002702357858010007d0308140040019940194070030014809ae008003881b80ca030d5e17007f02000e206c02800c005f9a0a904e8244109700b605802b8152085b082000fa074030813404001d00a4001f40e203e01d80bc05a011ba00a100f0072e8028403c018bf01fc0fa06101d80bf5701300915500a003b0180074032011004eae2aa044006002000c8046aa044009a0300100064023550220049018008003a011d6065d0260123901900b405602a01300900120024b807c03b01800bc05a026d5e0e003f817c0a9c08d5e11104001b80c2054026808001d1e02d80f807602000f803b811abc0c205f02a5f010007d03a013407800df00380130090023f00700354120051,0x12a11289124a11f511821150112b110610e110bc109710350ff90f860f060e6c0dc50d710d3f0ce90c860c230c0b0bf30bdb0b920b490af00aa60a760a4409fa09be094d092808f908af0865083307c00776072c06b9067d063405c30560052e04fc04b2048d042703ce0375031c02ea027b022401e50165010e00cf0078003c0000) else (0x3341960a004c8244109700b60500278132085b704f8264128088f207103081780b002f0148077e81c409202f01480980117e04001fc0e205701f00de5c07f01f00c005e02a0075f810007f038816c07c03bd505e028013a08ccbe16004001fc0c20500100067e81c40c205e02680c005e020ad054823c1090005682641237804001e40ca05801c5e023008003c81d009202000c8053fc1ac0bf04b821bb583f41ec0710348127e817c0bc05d82a81350007f83f41c80d405f7b02f81700b7059029b2f8017610353fc1f20e406f035016f3400ba80be050027c132084e805b82c01520910450213901a80b00548280123fe0f907a036016ffa0f907b03a3f41b60bb04e82675783f80c205f02a76a2aa8357341400910460220109920b805802b41520a68003fc1780b70586b032e81b807603701780b4053d58e066b032e85c010007103700c005bb00b704f8264129d00ad0548222e8028413c03700e005eb01500a5d5056028013a090c680b605602a009203e01d80c005e00edc04d01d80dc05e02d014ea82ec14009f04ed8010006102e01240400198002f017003f010c0015209d048c780c203e010007c03400e9d01f40d603b01b80bfe81e40c205e02680b4033e80b205682a41291002680c004001d008803b4012208e0460222000b004e82673413a09a04cff83f416e0a0cbe085cbe065d60085032c001780a905002475701840a3ac0cba061028c001840aa05001e008003a00c,0x10ca108110380ffc0f9a0f450eee0e970e400e040d9e0d3c0d0d0cdd0c930c220be60b9a0b510b070abe0aa60a8e0a450a3109e809920949090d08de08a20863083e07f507ac076f07090689064d061e05d205b0057404f4049f0463040c03cf039f034802fe02a9026d021601da01aa017b014c0134011c00f700ba009500630000)) else (if page < 21 then (0x155002e00a004f203501a00b00500264123a80d0054827c123a80b704f8244109a80bb05b8274133a80b7050027c1094401ffa0f9077839019b0007f83901a80b7ba40a10480078030010ba00de06c02f816e01e00c5d005b825011001e00c7f83f41bc0bbba00ff07e83b81c80d400f5e02e81600ae056821778147d01c80d406603201780b80596a02ec14009f0427d02f01760b704d00eb811abc2c008003081700a002000ffb039c17c0b805b82c810f74814209000e00600219741980c8032eb0066032000b74025c072037019007c03701800bc05a0120026ec2aa04780bc03e010007c03200ee004f018005e00f00263405b02b813c09c04c01780700200047f03e81840a003b017808003bdac2f010103c81a00b0037ed610103f01f3f81e00cc06401f80e1e00e006603200e00609d048823410db80ad04e8250123b40c904e8264123c80d40688244109e00cc06401840a36004001840bc05801000475413c06102feaf0b003f810006102c01400412e03700dc06002f01500465c06e01f00c005e029003ff83e417c0bc05873831c17c0b805b82cb901a80b005682801239741f007103501a40cc04cf00700330120051cba0f003801a80cd9741c006a03301839f01a80cd7e016202c01465d06b03500c205902600678119740b4056c906382e01600ad054d5409701c80dc06401f00dc06002f0168013fc1a80a004f826811d7e8ba20b101600a2000ff07203781a80c705f7163581977fc1d60e406b82ec16fc80cc06402f01700b20520213c01c00900380147e81b80d603b01b80c005e00e,0x123111ff11a9116d113110f510b910a51069102c0fe00f870f3b0f0c0eb30e6a0e560df30db70d6e0cfb0ca50c590c270bf50b5b0ae80a9f0a1f09bd0964093208e908a00871083507f907bd0781072a06fb0695063e05e705ab0562051904c004840445040603e103af0356032402db024e020501c6016f014a0101009e00620000) else (0x19741c005f00feaf070017c0a801fd5e11e070015007602f010007c03bd00dda55409701b80c803e01d80c005e004d6065d0b803f01f008003881b8061780b7058028013f8d8bf212e06a02f817606e01f00d806002f00755507803540e1fa09f04e826410c084ba016102800c005a02000e80475784b80e406e03200f805e02d014808803e004e006603200c0055cba0cc06401574015a0a804e8260123600ae03e01c008003e01900a003bb51abc2e008003881b80a004901800b6f011804001e40ec04901000672e03d812c03a01b72035019a0cb05f02dc108036fa07b039c1780bb05b8212e803781780bb00f0072e802ec11c01e00e6f02f017609f04edd006a02f810801e00e7f83f41c00bb04f0273e0120078017803f1a155025c0ae05602a00fe03e0070012000fe07601800bc04c01fe006603200ca060f006603200e0065c6c5f905d829812c036ed66b032e84001f20ef03e01e3b583d01b80bb03f01f3b583b81a80bc05d82740fc07ced60ff07703901bc0d405f01f3f81c00cc06401f80c1aa085cba17e07f02000dc05e01f00dc00b7e04001fc0d605e01f00eeaa83f81980c803f7803541580700166b10bf05c02c00fe078038010005001f00c0052020eb05682a410b8d01ae0be05c02c815c0a8013fe83e41d40d8aa806e02f00f806002f010007c01c00d004fe03801a80cc05e028013a09404676b06482e00fe07c03b80df2415a09d048823bb5839c0f806102c8067c01aa07002601235819740e406a03301680adac40fa06102e815a000fd07a03981b80bcba011004f027012004d0180083f81c00cc06402780bf74016e08e00f0063fc1a809f04e82381097401a80be04200780310007f83901a80bbe406f835013a0990427803801aa0d10485e02e012208101ff703ac1bc0d6068032011c08b,0x14d514a3146413f1136412f112b5121b11e911a0113a10a0106410320fe90f7a0efa0e960e570df40d9e0d520d130cd70c8b0c420c060b860b300af40ab80a6c0a0609ba095408ee08a50890081d07c60787074b06a40675060f05e0055304e3048a044e040203c6036d032e02e4027e023501f601ad0161012400db009f00630000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0xd6065d08003fc1fa0becba10007c83d01aa0b703f5f02f01760b7055026b2e955025c06e01f00c005e02d014803ba01c5caa812e01f00bc05a02900255409701b807c02f01680a400955017c0bb05b82b410801f00e806c009974ba016007c038013c09804001840a0020e046af08f015007c03b010007c03a00ed6065d05802b4122088026702357955023c05401f008003e01900700125c03e01800bc047fe0e406a034019a0c605d82dc11c08401b75638199742e00cc06402000fa07103200c35785c01fc0cc06402000fc07101800b6f812c04001f40e804d01800b40537004001f40e206e02680c31b155025c0ae04f01b807c03b01800bc00c004eac7032aa04b80c803e01d80c005e004d0056826412208eff06803341760b704c823b2e02e816c0ae05602a007c038018005bc01c0051008e5d0b8038010007103000c0053ec0bb05b829806dfe0e7072035018e0bb05be5d066032000b9a0a004c824411808afe07801bc05f5541c00cc0640183c01c006f03000be000e206e02680c005a02400eeb10b802000e206e02800b40530007e83d01e00e406a82f0159ac0cba17004001e40e202f016ef835017c0bc05d82e016f97c2e008003e81c40c8030aaa0850260122aa83c010a070cba17004282000f207103700c3811abc2c0080030814004001d00cf802140e004c0246b032e82c012208c04470232e955029c06e028007c036017cba5d008f02700bc03e010007c03200eb003f41f208003081780a0020cc05c02a41320910477402e01600a9042dd82dc15a0a9048ea82a4140099048c001fa0f906e035c1920bccba0f003780bf9f84041fc07e03e01e2aa83f81e00e403f01c3fc1c80de06c83501a00cc050027012208ecba55409701b807c03701800bc05a00e8c00dc04001f00c80178119742c00800308140040019aa811e042018407c03b00f80640095a091010fe03e01780b80590217541700a004c825b901a80cc050024411808a04265c09702e816c0ae05602a007c030,0x16f416a8164f16061586151314ad142d13a0132012c7123a11fd117310e610660ff50f9e0f040e840e480df20d720d430cdd0ca10c4b0c190bd00ba10b620b260ac30a5d09f90993093d08e408b20880081a07a7076b071f06ac062c05c8057f0543050704cb0474044203f603aa032002a0025601f0017d015b011200d600730000) else (0x1ac42fc12e04001fc0e2064030817806002f00feb132e85801aa08003081780a002000cdd0072035016009100f007358997c2e00e404001c40c8030016e340b082d815c0a803700f806174013c09c04801f409a03b0180080023ac0cba07d03c80c004001d00c804401dc08d6065d07001f40f201d00cd5408801840600290100074023ac0cba08003e81e40c202000e80672018e0be05c02dc1640ae0544001fc0f203701800bc04c01fcba55409703f810006e02f00f806e03001780a404d97c17408003e81e40c203e01d80dc04201dd6065d03e81e40c205e00e8067b81c80de06a03401900be05c02dc1640ae0540238109d58e0655403201840a003b01800bc04001f0088038009ac42c00f804001f40c20500105d02aa058413809803e818406e0290106b132f85f02f011807f83901a80be04001f40f206101000672f82d80fa07901f00ec06e030017803b589abcaa812f07002140c205401f00e004001f00c803b5819742c00fc07002000c205e0100066e804b417406e01f00f007603001780a8052004cbe5fa2e8955025c12c09402b0150079037013405e02900765d0b0035410007f03c8184041fc0d803e01800bc05a02a0070032c011e04001fc0c205b02800bc04001fe046af2aa02000fe06102680c0040019008eaf097838010007f03c80dc05e0198c016007002000c8017a01c08d5e17e06a02000fe079032015007d6004001840aa02000ee5d0b0038010006102a8082e008003c81c40ce0500186b10b802000f207102800c005bc08d6065d0b002000f206101065d2aa044010a0300100074023c08d5e16004001f40f2061028008003f97423c0e001f00bc04001f00d7403811abc2fc08003f81b80c805401f00ef5884780a803e01d808003e01900765d0428130091ac010a04c02455506a81300919741aa04c0246a82400980480086362fc84b81a80bb03700f806002f014807c01d550220050018008003a019008eb032e9550220030010006402200eba01d80dc03e01d00cff83501760b704f80db8103800be01fe0465d0b0038010002000cf0235819741fc0e004000f806e02000f807401dc08d6065d0b003f81c0080010007c03bda8cba17004001c40c805001800b7580354098048d6216007f8380176080038808003b2e03880f806002f013003b811974aa816107003500dc05402800f805e02000f803bfc1c80d4068032416c09e04c024411c089b002000c204d00f8077f41f20d5,0x1c091b6f1aef1a961a2319bd193d18bd185717f1177e171b16b816111584151e146d13b9135312d31212119210de105e0fc40f030e9d0e2e0db00d230cb00c660bd90b8f0b360adf0a790a1309ad092d08c7083a07c707950763073106ff06c3062905c30550050704be048c04330399031902a60274020101aa00f6006c00220000)) else (if page < 25 then (0xbf00d40500264050010bf00b10140043fc1c00be05d827c133c00d505d02780c003f017e5e05d02d80fe03f017ff02d813c09801f80bc031aa0bb05b82932e15501740b603701900a003e01800bc05a01d008eaf0b803f010007103701980a0030016e5c2aa02e816c0a803700f806002f0168077581974aa812c03881b807c03001780b405201dcba554078038010006001f00c005e02dcba55407f02000dc03e01b80c005e029013003efc15501a00be05e02ec16c0a8050024410806e01f00dc06002f016807c03b5501aa09e017803eaa01c40dc05001f00ec06002f00f80740237e011008003881b80a003e01800bc0580280077f838015a09f04c8242aa01fc0dc05e02800c005e01f00e8044009fe0bc05c02c0141fa0f905f02e0161974aa80ff07001c40dc06002800bc04001d008d5405d01b80a003e01d80dc05e02900e80475416c0a004f0266fc15502200b805b02c00a003001780b004001d008ea02dc14009f04cff83e41c80d406682c015a0a90427f82b4132091cba55406a828013208003c81c405e029aa812e08f01c40bc03e01800bc04001f00880380098d0aa80ae03880f807602d01000640239741a809104001c40d805e02800dc06002f010007c033da8cba0e004001c40c805001800b4040019e203e01d80bc05a02000e804401dabc2e016007002000e206e028012406002d010007f4019a0a90500274122084e0465d2aa01b80b0054028012407c030014809004001f00c80132e838010007102680b405202000e80674012208e04001e40e206c02800b405202100cc001c40dc04901800b4052019e806ed097019007c03001780a404c00e8003f81fa0f406682e81600ad048fe83e41a80bb05b827f811974aa80e406a02f81760b7056827813808402a00e806c01f00c805c0090007103701840bc05002480c005202000cdd006a02f813e0840108047811abc10007f037015006002f013008003e00e8003881840bc05002680f006002f0100074033d00e0465d2aa03800dc06402f0140076030017808003e004ed60ff07e83e41c80de06a032415b55022007103080a404001d008f5638185c01c808003e81e40e205001865f07c03c01dc0e406f03401780b705802b41520980480238109dc0e706f03401920bc05802b415208e0427e83901a80d005b82c015a0a9048823b81839010007f03901c40c805e02800bc03e011aa812803400c005e02900b8028009ac4aa80f803881840bc02d010007c023ac4ba00fc07002000a0030016808003a011d6217e09701fc0e206403080f806002f0076b12e8026012007f038818406002dba00d505d827c130061010e582b013808d0427f83f41f20ee06f035015209d,0x1ec41e781e461dfd1da71d5b1d051cd61c2f1baf1b221a881a08196e1879183a17ad171316ca163d160115c5152b149e146213bb137f130f12e0126011b9113910850ff80f890ee20e8c0dbe0d3e0ca70c440bc40b530b0a0a15098b093208980801074006cd066705e70519048f041203780305028501f8016b00f8009f00630000) else (0x15502020f005702100e2060017e5c06602f81780b705702b013c09c046821007c0300105f807203501400280087f83f01f00f007002f815c0ac04f821010007103000c005e01900865c07f83f01c00d5056021010007903881b80c003001780b40339741f80f80780380100079038818006002f01680672e95501fc0fc07802000e003e01800bc05b97caa80f004001b807c03001780b72e95501fc0fc07c03c010808003800c005e02900ff6a32e955025c12c09403f81f006e032013406002f01680a403ff40f20710370124060019d6265d07f03f01f00f007202100e203001780a403f0107f83501a00c905682a413e09004200c7c01c00d105802b4152090d405f02ec16e0b005682a41095502e20ad05481b80a003001780640237007f03e01c00a804001c40dc06002800c005e011b802b4152098048021010007103701400611c02d813404001d005fe03e01e00e0050824010006e03000c003c01900855407e03e01e00e006f02f81780a8050027c10808003000c005e011fc07c03c01c00be05702b41500a004f821010006e03000c0032010d6065d2aa03f01f00f007002000dc030010006402200eff05682a41417007e03e01c008003881b80c806002800c005e029fc07803801aa0ae054027813008003000bc023f80f8078035415a0a90508247fc1f80f006602f81760b805b82c015a09c04c0247ec1de0e405f02e016e0b2043ff03f01980cb05f02ec16e0ad01d5540300063901a80d00580264122084bf00ac04800c405f7401c00d4066025011808800e0063901a80d0058026412208ee005d02d813c06001f80bf5815501740b605401b807c03b01b80c005e02d0148077b81c80de06a03401900be05e02ec1700b705702a0108036fe05d027813003f0178063901a80b004e824411c084cba13607002e816c079037018007c03b01b80c005e01f0076b032e95501fc0fc07c03c010808003880f8076030017807ee813c09803f80fc05e018fd07c835013a099cb80d4057028013a09904200fc0398d016c0ae05401b807c030016807c011974aa80fe07e03c010007001f00c005e02d0075c01f80e004001c40dc06002800c005a011b803e01c008003881b80c005001800b40239741f80f8078038017c09d04c824010007103000c005bf20e406a02fc15c09d04c82441099742e010007e03e41e00e005f82b815809d04c81c40dc06001865c08003e01e00e005f82b815a09d04c81c40c003001780a40380180077e03801a80a004e825010b5501e00be05702640e206001800632e035015c09e04e826407e01fed665c07e03e01c00a904e8264120080038814007c03001780b401daa0ac04e8267e01c00be05b82b414009d04ce5e2fc83fc1a809d04c80fc05e01fed60ff072035017c07ced617007f03e00e206e02800c0053fc0fa071037014007802d01480335805c01f80f80660320100071037014006002d,0x211120ab1ff71fab1ed31e051d5e1cd11c5e1bb71ae91a9419ed1962190c18a91829178416f916af160b1530145813a4137512d0123911d6113210cf105f103a0fe40fa50f320edc0e860dd20d140cbe0c680ba70ae60a900a5409e1096108c7083c07b106fd068d05bf04d70481040e03a802cd029e023b01c8017c0109009a0000))) else (if page < 28 then (if page < 27 then (0x7f835013e0990425f808003e41e80f0072032015009002800c004001900a003b57974025811c08c03800f807803001500a0030016808003a012008803b2e95501c008504001780a00300100074023ac42c00f904001fc0c20500100067819ac0cba55407002000f20710180080032011cba0e004001c40c0029010006402200ebf05540b082a410007d03881b80a003001000475895501c008003081780a0030014808003a0110075f82aa83c01980c80540278130090038e5c08003fc1dc0de05d02d813c09c04c024007dabcbf055507f83901c00d405f02a013008003881840235541200850086b02aa838013c09904282000e206e02f00a4023974ba411e072035013208402f00f8076037010007c03801100274035819742e00fe07802000fc0710370140060029cb80d404e8264074036aa80ff077038017c08504001c405201e00c8046e803f01c008500f00737683f81f00e004081c75883f81e00e004001c407c02900c804401dac01fc08504001c40c202900c804401d97410a08003f81c40c20300148080033d58e0655404202000fa07103700c005202000c8046000f90780354151ac0cba07103080b405201d00cf6b07c83901a80c904701f35883f81f00d403881900a805001f00c0053c009e04e826410b9701b80d800e00632e02e816c09c00f8066aa017807c03b01800b405202000f807403200efe070017c03fac4ba4554070035013c09c04802000bc05402800f803e0100070013811974aa80e0040015007c02000f8064009ac42c00fc07002000a001f00eeb107f03e01c808003c81c40c205e01f00ec06002dd6065d0b004041fc07e03081780a0020d6255407002000c205001f00ec04001f00eeb10b0038010006102f014004001daaa0f005d02d80e001f00e80672f17e41740b600f8074033974aaa0ff07802f81580700308178052020e046af0b001f40f2061028008003ffa0f90580283e01c009f04c82175802140ab5502200f004281c00c2030010006402200eaa811007802140e0030010007402200e8003f41f20e406a032411dfe0e406a034013e091e8070235819740fe07903080f8041dc0d4068033414009d04c8244109f20c904e8264123f20d406802dc1620a004e8264122084be04b017c0bb05902000fa06102680e806002d01276b35819741fe0be030817805a02901076b07f02f81700910408186f815009f04c8240109a20cba12807003501900a004c82500f20300148093761ab82c008003081780a002000cff83e41e00d50547e03e01e00b604081c00c2036aa810107f83c015c09e042018006002f,0x1da71d6b1caa1bc21b351ac21a2819a8190e186717e7174d1699166715cd14ff1458140c1372132612da124d11cd114d10a6106910030faa0f1d0ee10ea20e560dbc0d8d0cb20c250bbf0b180a980a0b0998093208d9084c07d907aa076e074906bc063c05e5059c052904b9047d0400035b02db028202390192011f00e300800000) else (0x70027813809003000872e84bc10007f038818407c03b01b80c3b59974aa810107f02000fe071037017807c03b01b80c005e02900775638182000fe07103701900bc05001f00c005e00ecbe17008082000fe0710370140061bb41fc0e4070035019208e04081c6e00e006a02ec16e09f04001c40dc06001800b40237e02e011c08c037813e09c04c024010808003881b80da04d018008002800eba011007001800a0030017808003a019008d802000fd07c83c01c80cd06402b40c205e028008357058010006903081780a0030010007402200ecb863403f81c40dc06101f00c005e02000f8074023da8ba011002800c005e02000e8064023da8ba008003081780a0048018008003a019008803b5897401c009c04c02000c205e02800c0040011bf055408802c40e2061018008003e01d008803ae00e404e026012008404001c40dc05001800700217e8ba212e05881c80dc06401f00dc06002f0090044009c08cba0e004001c40dc02f0100074023ac0cba5d107803901c00de06a027013009004201c40639741c008003f81c40dc06101b80c005e02000e80640299741c008003f81c40dc06101f00ec06e030017808003bd58d620e004001ec0ee07103701840bc030017808003b9742fe0e004001c40dc06102f00c004001dbf00f9072037819a0b6057023810802c01465d0b003c010007003081780a0020cba16107803801a809e04c01fc0e006e028008003000ec685f808002f8120031017f6b07f03901a80c904702040c38d0bf055407802f812008403000c7f81e00c803801840bf8d0bf00f807803801bc0d40640260120084018ff03c0198070030817f2e97401e00e4070035017c09f04c0240108080038017804001d00cf3e09700ec06002f00f803bc01c00700300063c01a80b005682a413c08403f81c007e01eed673f07f03c01dc0e406a033413208e04081fc0c3e002ecb80ba05b0278138098ed60ff07203501980c804081c40c3dc0e406f035013a0990488212000fd07c83901c00d404e8238109ac41fc0e004081c6000fe07e83e41c80d0066826411dac41c80bb04e826412208404001c40bc050d606872e803781a00bb04e826412208404001c40dc06101800b72e83f01c008003881b40c805001800b4040019e805d82b4152091ed60fd07c83a01c80d4058024411d974ba016007e838013c09804001840bc0500106a02ec13e0910426af2e803c01c009903000c37683f81f80e004081c79f83f81f808103881872e02e816c09c04c007f8013006000c76b2fc03fc1f00e406a03401640ae04e025012008401600a3fc1fa0d505982c2fd17441f00f007703901c00de06a02c013009004200b0051fe0f8070035013e099bf45d107f8280058028f907803901c00d405882b815009d04c82435797401fe0e006a0240108021,0x20031fba1f3a1e5f1db81d451cd21c2d1b381aab1a06196c18c51845179e1704166a15c51511149113dd1329127511c1113410a710340f800f270ec10e4e0e050d6b0d220c470bee0bb20b280a810a6c0a2009ad094a08d9089a0829079c06ce063405f8058504eb04af0456040a03be03720343028202460185013c00f000660000)) else (if page < 29 then (0x5fa2e883e01e00e4070035013a09004200b0051e00e4070035013c090042018403fda8d6065d2e803800dc05e02800ec06002f010007f58847c1e008003880ec06e0300075f807803901c00d405b82a413a0980480210059e00e4070035013c09c04802100c3dac2c00f904001840bc0500100077fc1c80e006a0278100071030814007402f010007803a011ff07203801a80b704f02700e206102800bc04001e008eb032e82000fa07903881840a002f01000740237e01fe0e406a02ec0e206102800dc05e01f00e80472e03fc1c80d405b8278120071030814005e01f00e804758838010006102800f807602000f807401d97c1f007103080c0041e00e4070035013c09004201c00c39701e00e407003501600ad054827813809004201c00bc02c014008003e00ed6065d07e03e41e00e006f02c015a0a904c0240109dac1e00e407003501600ad054827012008403e65d08f03c016c0a8038018405002000fff83e01c00b7056828013a099cba5d0078027012008003801840bc05001865d08803c0138070016808002200de040e004f01840bf9741e009c04001e40e006102f00c0052020008f6b35817e41fe06102f00d805a0290107803901c00d404f02401080610086b132f85801f208003081780a0020d605d107c83c01c80e006f026012008403880c72f85841c808003e81e40e206101bc001e40e206e02800dc06002f014807fb59ac0ba20ff07c83901a809d04001c40dc05001f00ec06e02f016803b5783e0100071037013406e03001780a403fac0cba08003c81c40dc03e01d80c005e02d0076b107f83901a809004001c40c205e01b00c0040010d620ff072035017608003881b80c205e01800835817441f80f805402000e206e01f00dc06002f00765d07f83901c00d405f02040e39741e008003e81e40e006101b80c005201ffe07803901c00900426c032015009d04c8250120084cb80f807002e815c0ac04001c40dc06002800f806001100755403701780a003e01800bc03e0190088012e803901c00d404e826410807c03c01839f84001fc0e4070035013a08e04201f80f8078cb80ba04f00fc05ffc0ba05b02780fc03f01b00bf8119741fc08003881b80c20480178080023dac1c80e006a027411c08403e01e2000fe071035817807c03b01800b75783f010007f03881780a003e01d80c005e02d00765f04001fc0e206e02f014007c030017803bf81e40e206e03080c005202000ce362e882d81580a803f81c80dc06402480bc02400e0025f807803901bc0d406402d815a0980480238108028cb80f006602e815808403801b80c205001f00c0040019008f6b35705801920b803f81dc0c203701065d07f03c01c80d405e021010007f03801840bc05001f00832e83f81e00e406482e010007f03801840bc05001f0083a01cfcd5e55407f03c0100070032015007c03b01800132e95501e00e006a02000e006e03081780a003e010007f2e83801aa08003881b80c205e02800c005e02000ee5c06a82b415207f01f80bf2e85c01aa08003881b80c2030017d5507002e80c003a,0x230b22712201215a20e7204d1fdd1f6a1eac1dfb1d611cba1c061b791b2d1abd19c819211887180717a4171716a4166515cb154b14db146813ce135b12de11f6116910cf10280f8e0ee70e810df40dab0d480c870bfa0b7a0ae00aa10a3e09b1093e08ce0827079a072b067705d0050f048f03ce031a026601b2010b00b2003f0000) else (0xed265d31a97441f00f007203801a80a004f02741200840308078030011d600f807803901c00d404f027412008404001c404201e00c0047c01c80e006a02781200840308083b597442000ff07c83c01c80d404e824010807c038814007c03000776b3581978ba20fd07c03c01c80e006a027412008404001e40e2050018003b58997c1f208003e81c40c205e02800c0041fe0f907803901c00d40568274132090,0x5000418034a02da01ff010a007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1863 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5018 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x2000000000000000000000000000000000000000000000000000000000000000000200000000020000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101001100100000000000016001001000000002000000000000000041020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5019 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5019 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5019 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5019 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5019 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5019 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5019 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5019 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5019 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5019 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5019 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5019 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5019 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5019 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5019 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5019 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5019 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5019 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5019 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<5019 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<5019 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<5019 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<5019 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<5019 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<5019 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<5019 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<5019 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<5019 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<5019 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 7, refAt (1856+i.val)<5019 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1863) : refAt i<5019 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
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
      · by_cases he18_20 : i<1280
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
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5019, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1863) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5019, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1863
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65b848e8196e1bd6065b84068196e0cb6069584a281a560e4a0695824781a560682067a8317c0a4c0c5f08150317c22ec0c5f08b10317c22bc0c5f033f0317c2aec0c5f00950317c0b240c5f009f0317c0afc0c5f062f034ac0c340d2b0725034ac11c40d2b000b034ac03840d2b0cdd0239412261b6604898409812260b8e0489845d812261cca0489819681226065204898192812260d2a04898276812260912069f840082dfa09130db30244c204c091305c70244c1a54091308170244c22ec09130e650244c0cb4091303290244c0c94091308b10244c22bc09130af70244c334c091300d10244c0384091306db0244c1dac091305890244c025409130abb0244c122412250695840a81a5610260695845d81a5611620695845781a561bb60695824181a56067e0695873682aea039705c700e5c22ec03970e6500e5c0cb40397032900e5c0c940397057f00e5c13cc039704f700e5c0c8c039701cb034ac0cac064d05c7840a8171e117605c784588171e115e05c781d88171e096205c782418171e067e05c7855d8171e17ba05c78070814a2039701cb02e3c200416fd05af840a816be117605af8458816be115e05af8533816be039605af81d8816be096205af85c5816be090605af8070816be067e05af860c82aea0397032f00e5c0ccc0397081500e5c22ec039708b100e5c22bc03970af700e5c038403970b2f00e5c120c0397033f00e5c2fb4157501b38719806ce0a4a01b383fe806ce117601b3846d806ce151a01b386bf806ce116201b38457806ce1b6601b3825d806ce140601b3819a806ce066201b38196806ce065201b38192806ce036601cb840b8072e084601cb80e5816be035205af8537816be151205af84ed816be079e05af8681816be033e05af8230816be067205af8247816be0e5605af8394816be141205af81c8816be075a05af81d5816be065605af8236816be064e05af8040816be1b9204a1814d81286055604a184a881286123204a1831081286074e04a180398117208c305f10230c043409d501cb87198072e0a4a01cb86bf8072e11b601cb85468072e097601cb819a8072e066201cb81968072e065201cb81928072e0ffa01cb80d98072e084601cb845d8072e116201cb86d98072e030a01cb80e581186030e0461823081286065604a18193812860bb604a1865f812861b8204a186728128619ce0dc88230c149408c301770230c38cc08c307fd0230c22bc08c30db30230c35fc08c308db0230c2a3408c301b30230c12ec08c303350230c0cc408c3032d0230c0ca408c303250230c108c08c301cb0230c018c08c308b10230c22ec08c300670230c06ec08c30a8b0230c2b4408c305950230c0cbc08c309750230c36f408c3090701994108e006e0423801c813b203970e3300e5c149403970d7f00e5c1ff4039708db00e5c2a34039701b300e5c280c0397017700e5c36cc039701cb0211c2b4408470a8b0211c12840847032b0211c108c08c3046b0230c2e6408c3046d0230c11840b5f065f02d7c19840b5f0de702d7c254c0b5f094502d7c028c1a0d04618149811861b660461840b8118611760461845881186115e0461819f8118615760461815981186012a04618468811860a42046182d781186123a046183888246a084702930211c36cc084708170211c22ec084708b10211c22bc084702ab0211c1a7c084704610211c0cfc08470abb0211c02540845046186d981186102e0461832f811860cc2046186f28118612a609448211c0aac084702930211c36cc084708170211c16bc0847085b0211c1a7c084707250211c027c084702bf0211c1484084700a70211c0294084704230230c240c08c305c7023041286097604a182ca81286065e04a184ba812861cae04a1848380cca03970db300e5c38cc0397052500e5c35fc039707fd00e5c236c03970a8d00e5c06cc0397081700e5c12ec0397033500e5c0cc40397032d00e5c0ca403970a0300e5c1654039708bb00e5c22c4039708af00e5c0c8c0397032700e5c0cac0397032f00e5c25d403970a0900e5c0ccc0397090700e5c0ce403970dcd00e5c17c4039700a300e5c3944039703f700e5c395403770a0d06c4406ce097601b382ca806ce117601b38458806ce115e01b382bf806ce094201b380d9806ee037601cb80e581a5606460695819081a56064e0695839481a5606560695836081a5617e20aba8292c38cc0a4b08b10292c36cc0a4b01850292c39340a4b08170292c2d4c0a4b0e630292c204c0a4b006b0292c39d40a4b08470292c39f40a4b05750292c0c8c0a4b03270292c0cac0a4b032f0292c0ccc0a4b0e890292c05e40a4b00390292c3a340a4b083d0292c1fdc0a4b09d30292c31640a4b09a30292c2a240a4b0525034ac043c0d2b0e87034ac0a240d2b0483034ac1b140d2b03b1034ac121c0d2b0335034ac25cc0d2b0971034ac0cc40d2b032d034ac0da40d2b0329034ac0dcc0d2b0325034ac37740d2b04f1034ac01fc0d2b02d3034ac360c0d2b0e81034ac1c240d2b0371034ac209c0d2b02b5034ac1d440d2b017304c8414961c66052583fb814961512052584588149613a6052582ba814961b660525834a81496076205258241814961d0e0525829282cde06520b37823c82cde065a0b37823b82cde13160b37859b8390e01b207548292c1a540a4b04af0292c12b40a4b07f70292c2a240a4b05750292c0c8c0a4b03270292c36cc0a4b08130292c0c940a4b04f10292c15b40a4b0e810292c0c840a4b03710292c16dc0a4b0cf10292c149406d1069583fb81a5615120695845881a5613a6069582ba81a5606460695819381a560656069586d981a5610260695819a81a5612e60695819881a56065a069581b481a560652069581b981a56064a0695827881a561d02069581b881a561c86069585c781a5601b206948746c39341d1b0e890746c00e41d1b01790746c39f41d1b05750746c0c8c1d1b03270746c0cac1d1b032f0746c0ccc1d1b03910746c123c1d1b067b0746c3a341ce9) (ReplayFast.packedGroup 3 0xdb80d58036e006a00db800b8036e055600db80de8036e1bbe00db80dc8036e037e00db806d806c601ba01b18075806c6010201b18164806c6057201b183de806c6133a01b182a4806c60a2e0a2280d5c06ac036301b500d8c13cc036301b100dbc06dc091303250244c0204091303290244c2f94065901cb80d98072e102a01cb86d98072e102601cb87198072e0a4a01cb83fe8072e117601cb846d8072e151a01cb86bf8072e02ee01cb84588072e115e01cb80e581226102e04898244818be0656062f8193818be0646062f8568818be14ca062f8545818be0526062f83178196e0906065b86f38196e0042065b800c8196e0146065b80688196e126e065b85978196e113e065b844e8196e1be2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b1006dc22bc01b70db3006dc072c01b70179006dc29d401b70a5d006dc283c01b703cd006dc05bc01b7069b006dc200401b700db00d5c205c0357042300d5c00dc0357003900d5c0c94035701d300d5c075c035701d900d5c07540357032900d5c020403570bd701964036e0f4200db81918036e064e00db81958036e102a00db84098036e077a) (ReplayFast.packedGroup 1 0x1b701b3006dc38cc01b70525006dc1ff401b708bb006dc236c01b70a8d006dc35fc01b7))))
def a0 : List (Nat × Nat) := [(109,0xf007203801a809004202000c2030), (217,0x7803901c00d404802100e0061), (221,0xbf45d107c03c01dc0e407003781a80980480210058028), (529,0xba409c04c0184042011), (560,0x1cfc1f80f807802040e0061), (592,0xd5c55405b01d80a003e01d80dc06002000e806402200e), (658,0x7803901c00d404f0240108061), (727,0x19741fe0e4070035017c0bb04001c40dc061018008003a019), (739,0x1ac41fe0e406a02f81000710370184060020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b78195806de064e01b78191806de0ae601b786f7806de01a201b78497806de193e01b78667806de08e601b78668811c2036b080104ed406ae117601ab824f806ae066a01ab8198806ae065a01ab8194806ae064a01ab8458806ae115e01ab8197806ae066601ab81c8806ae06ca01ab81e1806ae09ce01ab8241806ae0dd201ab82b7806ae157601ab86ba806ae17e605028095c0394025700670095c036c02570e330095c36cc025701710095c330c0257057d0095c06ac0257018b0095c1fec025707f90095c1ffc02570e010095c04ac036b017500dac264c036b01b100dac0cac036b032700dac0c8c036b01b300dac0684036b0e8100dac38ac036b092502c5406ce10b201b380ba806ce0ff201b383fd806ce031601b380b8806ce198601b385a9806ce1b6601b3840b806ce168601b380c2806ce1c5e01b3864b806ce19a2057a80d8c127c0363033500d8c0cc40363032d00d8c0ca40363032500d8c36cc0363032f00d8c2bfc0363097300d8c25c40363033300d8c0e4403630d9700d8c179c0363036500d8c0c8c0363068300d8c0dcc03630d6300d8c01740f31012b8719804ae0356012b83ff804ae0ff2012b8343804ae01b6012b80b8804ae1986012b8700804ae0316012b85a9804ae1b66012b840b804ae00ce012b824f804ae066a012b8198804ae065a012b8194804ae064a012b85a1804ae1162012b80c2804ae0eda012b800e804ae187a012b82de804ae0362012b8195804ae064e012b8235804ae0646012b836b804ae0daa012b8095806ce036601b582e1806d6093a01b5823a806d6123a01b583df806d60af601b584f48373a036708b100d9c22bc0367068500d9c3074104d012b806d804ae02e2012b8661804ae0646012b836a804ae0b7a012b8033804ae1b66012b85a1804ae1c66012b80c2804ae0f92012b8722804ae0af6012b850c804ae18be012b8668804ae19ca012b8095836320363081700d8c2ec40363002500d8c034c12c101ab806d806ae02e201ab8661806ae100601ab85a9806ae1b6601ab840b806ae00ce01ab85a1806ae1c6601ab80c2806ae117601ab83e4806ae035601b180ba806c6108e01b1842c806c6100e01b1862c806c6100201b180d6806c6065601b18653806c6064e01b18191806c60daa01b180d7806c608d601b18722806c60af601b1864782862035f085900d7c322c035f0a770717406b6100601ad8423806b610b201ad8403806b6100201ad80b8806b6198601ad824f806b6066a01ad8198806b6065a01ad86d9806b6168601ad8197806b6193a01ad8199806b60b7a01ad86cb806b61cb201ad8668806b6064601ad81b9806b619120e3880d5c127c0357033500d5c0cc40357032d00d5c0ca40357032500d5c22c4035708af00d5c1e0c0357076d00d5c209c0357018d00d5c06ac035b032b00d6c0c9c035b032300d6c1b5c035b06d500d6c11d4035b049d055d406ae116201ab8457806ae1bb601ab8489806ae090601ab824e82aea01cb00670072c036c01cb049f0072c0cd401cb03310072c0cb401cb0db30072c2d0c01cb0e330072c061401cb057f0072c1f2c01cb01c90072c070401cb03230072c330c01cb0cff0072c1a0c01cb08550072c0c9c01cb01710072c29bc01cb0a890072c0cac01cb03690072c32e401cb03bd0072c19ac01cb032f0072c31a401cb09770072c25cc01cb09710072c0aac01cb000f0072c0ccc01cb01c30072c0e4401cb03650072c178c01cb00d90072c01e401cb0cdd03654019e01b6006783b78019e1c66006784588019e115e006786d98019e0b2a006785018019e0bd2006780e38019e1b72006783608019e06ca0067840b8019e0722006781998019e065e006781958019e064e006781918019e00c6006780bb8019e0ffa0067845d8019e1b8a0067855d8019e15a2006786128019e05020067848c8019e0592006781498019e0032006780728019e0a42006784f18247200c700db0031c165400c703650031c0e4400c703330031c0cbc00c7032b0031c0c9c00c703230031c254400c70db90031c05c400c70db30031c071c00c708170031c17a400c70a030031c38cc00c708b10031c061400c7022f0031c173c00c70b970031c06ac00c701870031c018c00cf006700d6c3714035b05db00d6c32fc035b0e6100d6c062c035b07f900d6c1ffc035b07e700d6c27a4035b0cd100d6c3854035b09bd00d6c05d4035b0a4d00d6c0984035b025700d6c26c4035b017d00d6c01d4035b029b00d6c0aac00dd01ab86d9806ae168601ab80c2806ae1a0201ab8716806ae14de01ab8544832e201b70e33006dc22c401b708af006dc36cc01b70525006dc35fc01b707fd006dc236c01b70a8d006dc22ec01b701b3006dc205401b700db00d5c06a40357010f00d5c044403570a6f00d5c2a24035709db00d5c0f3c035701f300d5c097c0357026700d5c2b34035701cd00d5c08440357034100d5c067c0357008100d5c01ac0357003900d5c19ec0357048f00d5c1cac0357039102504036e036600db87198036e0a4a00db83fe8036e117600db846d8036e151a00db86bf8036e116200db84578036e1b6600db80c28036e01b601ab8034806ae00ca01ab8035806ae0f3601ab82bf806ae065601ab80dd806ae1bb201ab8194806ae076201ab8258806ae065a01ab8241806ae131601ab819f806ae157601ab8164806ae035601ad80bc806b614ea01ad852e806b6141e01ad81de806b608ee01ad80b9806b6010201ad84ac806b60cde01ad8255806b6097201ad80268147203570e3300d5c22c40357052500d5c1ff4035708af00d5c036c035701b300d5c36cc0357006b00d5c15fc035708db00d5c2a3403570d7f00d5c06140357079b00d5c0cac03570dd900d5c0ec40357048300d5c2aec035708bb00d5c0cfc0357006500d5c01a4035701bb00d5c0ca40357032d00d5c061c0357081500d5c2f74035700a500d5c03a4035700f300d5c391c03570bd900d5c0ef4035701ad00d5c06bc035707d900d5c3394182d) (ReplayFast.packedGroup 3 0xb4300dbc38cc036f018500dbc22ec036f01b500dbc06dc037b01b900dec0cac037b032700dec0c8c037b057500dec06f4037f0cff00dfc1f24037f05c300dfc1b5c037f0ceb00dfc2474037f074f00dfc2d7c037f00d100dfc0fe4037f094b00dfc059c037f06e500dfc317c037f0e7700dfc1e1c08d501bd8195806f6064e01bd845d806f6102e01bd80c2806f614de01bd8544806f608d601bd8713806f61c5e01bd8318806f6128e047080dcc36cc0373081700dcc019c037300db00dcc127c0373033500dcc0cc40373032d00dcc0ca403730b4300dcc0cbc03730d7300dcc334c0373033300dcc1f24037306d700dcc33d41cfd01b780da806de117601b786c7806de102e01b781e8806de0356))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x32900dec0c94037b03d100dec35ac037b032f00dec35cc037b033300dec06f4037f057d00dfc1db4037f06d700dfc34b4064501bd85a9806f6093e01bd819a806f6066201bd8196806f6065201bd86d9806f6168601bd8634806f618aa01bd86c2815ca036f00db00dbc04ac036f0d8f00dbc0394036f0b5300dbc36cc036f081700dbc019c036f) (ReplayFast.packedGroup 0 0xdec363c037b0db300dec205c037b049f00dec0cd4037b033100dec0cb4037b))))
def a1 : List (Nat × Nat) := [(49,0x7803901c00d404f0240108070), (51,0x7803901c00d40480210100070), (109,0x3c01c80e006a0240108061), (114,0x1e00e4070035013c0900420200060010), (149,0x3c01c80e006a02781320900420200060020), (213,0x19741fe0e4070035017c09c04001c40c0030010006402200e), (214,0x32e83fc1f00f0070035017c09d04c824010007103000c003e00e), (215,0xcb80f8070035017c0b7057027413208003881b80c005001f00c002200e), (216,0x65d07803901c00d405b026410807103000f8076030010007c038011), (217,0x65c07f83e01e00e005f82741320800388180060011), (218,0xff07e83901a80be), (219,0x3c01c80e006a02f813c0900420200060020), (220,0x19741f80f807803901c00d404e82401080800180080032011), (222,0x4001fe0f007703801bc0ba05b027813809804802000e206001f00c0040011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af80d4806be14de01af8235806be151201af8700806be0afa01af86d9806be001e01af85a9806be0f2601af8239806be035a01af8238806be14320e5c80d6c205c035b094900d6c1ea4035b005700d6c2a4c123901ab806d806ae1c6601ab8033806ae035201ab8544806ae198601ab8700806ae0afa01ab86c7806ae1b6601ab85a1806ae00c601ab8095806ae001e01ab85a9806ae01ca01ab8537806ae197201ab840b806ae093e01ab819a806ae066201ab8196806ae030a01ab8197806ae12e601ab8199806ae072201ab86cb806ae0bce01ab81b2806ae064601ab8341806ae078601ab81b9806ae0f3201ab806c806ae00f201ab8657806ae0dd201ab80d5806b61bfe01ad8654806b61d020c9880d5c36cc0357049f00d5c25cc0357032f00d5c0ccc0357039100d5c0d94035705e700d5c1a0c0357033500d5c0cc40357032d00d5c365c0357032300d5c0dcc0357079900d5c01740357097500d5c2bec036100e580d48039614de00e5854480396197200e5845d80396036a00e5871b803960da200e5819580396090600e581938039606ca00e5819180396072200e582ba803960daa00e584a880396172e00e587168330a001f01a90007c2a24001f0a6f0007c127c001f03350007c0cc4001f057f0007c1f2c001f01c90007c0ef4001f01c50007c19ac001f03230007c330c001f06830007c0aac001f00810007c0c9c001f032b0007c0cbc001f0e370007c25cc001f09710007c0ccc001f07fd0007c292c001f03910007c0704001f03650007c003c01cb0aff0072c178401cb005d0072c01e401cb06110072c01bc01cb004101d34018e1c66006380338018e0352006385448018e14de0063806d8018e0ede0063824f8018e1162006384578018e034e006386d98018e0b2a006385018018e0bd2006380e38018e1b72006383608018e00c600e5812b8039604c200e581b280396102e00e583fe8039611b600e5854680396010200e581c880396079e00e5855d803960ca600e5810580396033e00e585f880396006600e5819580396094200e581938371200cf00db0033c127c00cf03350033c0cc400cf032d0033c0ca400cf03250033c36cc00cf0b430033c38cc00cf08b10033c22bc00cf01850033c019c01cb012b0072c03940357017700d5c35fc035707fd00d5c236c03570a8d00d5c363c035708bb00d5c06d4035701ad00d5c2d4c035701ab00d7c05e4035f003300d7c283c035f03cd00d7c1db4035f0cff034d406ae102e01ab80da806ae117601ab86c7806ae035601af8195806be064e01af8191806be15a201af86f7806be01a201af8497806be193e01af8667806be08e601af866e811c2035b07fd00d6c05dc035b0db300d6c2d0c035b018500d6c33e4035b0cd900d6c334419a9012b806d804ae093e012b819a804ae0662012b8196804ae0652012b8719804ae1162012b8457804ae1b66012b8034804ae00ca012b8035804ae0afe012b83e5804ae1986012b80b8804ae1c9201ba8072c019c01cb00db0072c127c01cb03350072c0cc401cb032d0072c0ca401cb0db30072c2d0c01cb0e330072c0394025708170095c04ac035b017900d6c06b4035f018b00d7c1ffc035f01af00d9c363c036705cf00d9c00b40367032300d9c15f40367022100d9c0c9c0367032b00d9c31a403670d8500d9c12dc036700d905a8406be1c6601af80d6806be0ffe01af83fc806be031601af806d806be025601af86ff806be01ca01af8033806be1b6601af85a1806be02e201af8661806be0afa01af8700806be035e01b38195806ce036601b78193806de034201b78740806de064601b78715806de124a05bc80d7c05e4035f049f00d7c0cd4035f033100d7c0cb4035f032900d7c0cbc035f097300d7c0ccc035f039100d7c3604035f05e700d7c0d94035f032300d7c1a0c035f037300d7c1e64035f00d900d7c2d44035f09b706c2406b6025601ad80bc806b601ca01ad8033806b601b601ad824f806b6066a01ad8198806b6065a01ad8194806b61b6601ad85a1806b61c6601ad80c2806b6117601ad80da806b6035a01af86c7806be0b9e01af8016806be064601af80e7806be046201af82be806be064e01af867f806be065601af8537806be151201af8407806be12e601af84b8806be15ee01af8110806be197201af806c83772035b0e3300d6c06d4035b08bb00d6c036c035b012b00d6c37fc035b084700d6c05e4035b00e500d6c2d4c035b0db300d6c205c035b006700d6c2d0c035b049f00d6c0614035b017100d6c200c035b0c9300d6c3a2c035b07d500d6c1f24035b01ad00d7c0cac035f0c9100d7c0c9c035f01af00dbc0c8c036f046b00dbc1b54036f0e4500dbc11c4036f0c8f050c404ae01ca012b85a9804ae1b66012b840b804ae00ce012b806d804ae1686012b8719804ae1162012b8457804ae030a012b8095806de1b1e01b780db806e6031601b983fd806e60ff201b983ff806e6037a01b980dc80736065601cd823680736064e01cd8235807360c6201cd823880736038601cd80e5807361c5e01cd82de807360ac201cd86008073601b20ca080e5c11c40397081700e5c060c03970cdd00e5c317c039700d100e5c059c07f101c381938070e030a01c386218070e08e601c3867083372037300db00dcc363c03730b5300dcc36cc0373081700dcc019c0373049f00dcc0cd40373033100dcc0cb40373032900dcc2d0c03730e3300dcc22c4037308af00dcc0cbc03730d7300dcc0ccc0373039100dcc179c0373036500dcc1a0c0373048300dcc06e4038701bf00e1c1b5c03870e0100e1c15ec03870e8700e1c249403870c0100e1c16f403870a0d072f406fe12e201bf84b9806fe102e01bf819a806fe066201bf80c2806fe173a01bf802b806fe0e0e01bf82f080da2037300db00dcc0cbc0373033300dcc0e440373036500dcc120c037303c300dcc2d4c03730db300dcc205c0373006700dcc127c0373033500dcc0cc4037306e900dcc06e4037f0d7500dfc3a140dad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47300d9c11c403670a1900d9c2fd403670c4b023a4042e01b6010b86c78042e00c6010b80958042e0356010b81958042e064e010b81918042e1b2e010b87198042e00ce010b80d48042e1512010b86618042e1c02010b85378042e08d6010b814d8042e1b66010b85a18042e001e010b85a98042e01ca010b865c8042e102e010b83e48042e021601b380d7806ce10b201b384c9806ce036201b38238806ce143201b38668806ce0f7601b38320806ce08ea01b380b98264203630d8f00d8c264c0363017500d8c36cc0363018500d8c05fc03630c9701f7406be01b601af8661806be035601af8195806be064e01af8191806be0daa01af86c7806be00c601af8095806be1b2e01af8719806be00ce) (ReplayFast.packedGroup 2 0xd6c042c035b00db00d6c363c035b006300d6c04ac035b01ab00d6c0cac035b032700d6c0c8c035b0d9700d6c38cc035b006700d6c06a4035b0a6f00d6c11ac035b0a8900d6c330c035b0e0100d6c15f4035b0db300d6c003c035b0b5300d6c1e4c035b01ad00d7c06bc0367))))
def a2 : List (Nat × Nat) := [(7,0x3fc1c80e006a024010207103000c005e010), (49,0x3c01c80e006a0240108070), (51,0x3c01c80e006a0240108080), (114,0x1fe0e4070035017c09e04081c40dc06002800c005e011), (133,0x1f00f007203801a809e0480210040018), (149,0x7803901c00d404802100e2031), (213,0x65d07803901c00d404f0240108018), (214,0x1e00e4070035013c09c0480210040018), (216,0xcb810007c03c01c00bf04e82400e206001800a403000e), (223,0x1d58e066b032e95501740b603881b807c0300178080032011), (225,0x6342aa02a413009004202000e206e02800f80760300178080032011), (229,0x17e015a0980480210100071037014007c03001780a0040011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19f0026c013400c7046d0031c018c00cf046b0033c0a6c00cf02ab0033c020400cf06570033c384c00cf094702534018e0352006384578018e0c46006384e481182009b01a90026c22bc009b09690026c1cb408c1002d801c800b61b66002d8578800b61062002d8410800b60976002d8528800b6126a002d84aa800b60b2a002d80c8800b6120e002d84ab800b61536002d84858245a0047000f0011c1ff4004701770011c12ec0047096d0011c0cac004703270011c0c8c0047057f0011c20c4004708210011c2b1400470af10011c2404004708250011c206c00470db30011c15e400470d450011c2a3c00470c5d0011c31ec0047046b0011c2abc0047046d0011c020418e1000f825d8003e12da000f81958003e064e000f81918003e0afe000f84aa8003e0b2a000f80c88003e1042000f84188003e147e000f84838003e14a2000f81c88003e091e000f83608003e15e2000f84808003e103e000f84128003e1036000f80d38003e1b66000f80c28003e0ba2000f82ba8003e001e002387168008e0f0e002387138008e08d60023855f8008e12d2002384e48008e0be2002382308008e1a52002384ab8008e01460023848b82a6a001f04bb0007c25b4001f032b0007c0c9c001f03230007c15d4001f0db30007c2bc4001f08310007c2084001f0a510007c24d4001f0ac50007c2554001f07270007c1654001f03910007c2094001f081b0007c0644001f05790007c3514001f01750007c003c004700230016c11b4005b0e270016c2dbc005b005d034b4008e0352002384018008e0976002384b68008e0656002381938008e0646002382ba8008e1062002384108008e14a2002384aa8008e0b2a002382428008e147e002385628008e15e2002381c88008e091e002380c88008e1b66002380c28008e0fc6002383fc8008e159e002384048008e08c2002386828008e0886002380bf8008e08d60023850c8008e0c7e002383c38008e00ba0a108007c36cc001f0af10007c20c4001f08210007c12ec001f0a510007c24d4001f09550007c1654001f01910007c28fc001f09070007c1aac001f0a9b0007c1ddc001f00a3048a400161c6600058457800161b66000584588001601b60005803380016035200058537800161512000580318001602560005800780016102e000585a980016000a002380bb8008e1afe002383fe8008e1b1e0023845d8008e036a002381e78008e1c6e002383688008e033e002381958008e08da002382418008e064e002382358008e0102002381b28008e0646002381c88008e15a2002386128008e0daa04a08002c36cc000b0e330002c036c000b00670002c018c000b012b0002c003c000b0b530002c205c000b01a90002c2a24000b0a6f0002c2d0c000b049f0002c32e4000b00230002c05c4000b00cd0002c37fc000b002d0002c173c000b00050026c08c4009b057d0026c0884009b022b0026c0c8c009b06830026c0a6c009b02ab0026c0c9c009b032b0026c0cbc009b09730026c25c4009b03330026c0e44009b03650026c120c009b05e10026c015c009b00d90026c01e4009b007f0026c1034009b004d005fc3a1c017f02b9005fc2804017f050b005fc161c017f0a1d005fc0e9c017f02c5022e4013600c6004d86d98013601b6004d824f801360046004d80b880136019a004d82e7801360646004d8193801360656004d84b9801361c66004d8033801360352004d8537801361512004d865c801360256004d800780136005a004d8118801360d06004d82be801360456004d840b8013612e2004d8197801360666004d81c88013606ca004d82f08013600fe004d806c801360442004d814d8013616a6004d819a801360662004d8196801360652004d85a1801361162004d8457801360466004d805f801360ec2004d837580136143a004d83d980136009a010b83798042e0376010b8151814e2019b00230066c05c4019b00db0066c38cc019b00670066c06a4019b0a6f0066c36cc019b0a890066c32e4019b00630066c04ac019b000f0066c2d4c019b08170066c2d0c019b08b10066c0614019b00cd0085c0cac0217046d0085c0c9c0217046b0085c0c8c0217029b0085c0aac021706310085c199c021700e50085c05f4021702950085c15c4021703210085c042c0307018300d5c310c0357064100d5c0a440b6d010b82388042e0fce010b82398042e1432010b84f48042e137a0e148072c2e2401cb0079003740336197200cd840b80336093e00cd819a80336066200cd819680336065e00cd84b980336066600cd81c8803360bce00cd81b2803360d0600cd80df803360afa00cd8700803360dae00cd857f80336064600cd81b9803360f3200cd802e8163200470db30011c38cc004700db0011c2d0c004700670011c018c0047012b0011c003c00470b530011c0394004701a90011c29bc00470a890011c32e4004708170011c061400470d8f0011c330c0047057d0011c3804004701ab0011c0cac0047046b0011c0a6c004700cd0011c05e400470dff0011c0b4c004709930011c008c02170e810085c360c021706410085c1c24021701730085c2644104d002386c78008e0352002384c98008e02f2002381958008e064e002381918008e1b2e002384758008e19860023838e8008e0e2a0023838f8008e1c02002382358008e0536002386d98008e1686002380c28008e0f92002380d88008e017e002381568008e08e20023850c8008e19a2002382b08008e0c820023806c8008e00f2002381488008e0046010b84748042e09b6006e8066c036c019b0d8f0066c018c019b012b0066c06ac019b032b0066c0c9c019b03230066c365c019b03330066c38cc019b00670066c06a4019b0a6f0066c36cc019b0a890066c32e4019b000f0066c2d4c019b08170066c2d0c019b01850066c042c019b01a10066c06b4019b08590066c0b4c019b09930066c3a04019b0e2b0066c360c019b05610066c14ec019b00cd00d7c1c24035f00d900d7c23fc035f046900d7c21740801) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8250016c206c005b02ed0016c22bc005b05790016c3514005b08590016c1e7c005b019b0016c0f1c005b03030016c0e74005b016b0016c0ea4005b0a810016c008c005b01a90016c22a4005b04610016c05840e610023804f8008e057e0023852c8008e0856002380798008e054e039a8007c0014001f04bb0007c25b4001f032b0007c0c9c001f03230007c15fc001f09550007c1c9c001f0db30007c0e44001f08310007c2084001f0ac50007c0d5c001f08c90007c2bc4001f0a510007c24d4001f0a3f0007c123c001f09010007c207c001f08250007c206c001f0e330007c22bc001f01850007c003c004707f50011c1ff4004708db0011c008c005b00390016c00b4009b01a90026c0f3c009b) (ReplayFast.packedGroup 2 0x5b09550016c0e44005b048f0016c061c005b08230016c12ec005b096d0016c0cac005b03270016c0c8c005b057f0016c36cc005b01850016c176c005b081f0016c32fc005b09990016c362c005b04eb0016c3344005b01790016c0b54005b09e90016c1f64005b07e70016c1654005b01910016c241c005b08310016c2084005b))))
def a3 : List (Nat × Nat) := [(2,0x1e00e40700350120084), (7,0x3c01c80e004802100e0030), (17,0x3811abc10007d03601840bc050010007c03a00c), (22,0xff07803901aa0d004802100e006102800c403e018), (114,0x2d80e203e01c00dc064030017809802c00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe10033c2ff400cf07630033c05e400cf05d30033c13dc00cf07f50033c1ff400cf08db0033c211c00cf0ad30033c191c00cf03cd0033c04ac00cf012902d9400b61b66002d8007800b61026002d8002800b612fe002d8196800b60652002d8192800b61202002d840f800b61062002d8410800b61046002d8719800b6030a002d806d800b600ce002d80c3800b600d2002d8032800b600d6002d83cd800b60afe002d84a6800b6005a00b38195802ce0cda00b381b8802ce1b0a00b38401802ce02ea00b384b6802ce14a600b383ec802ce05aa00b384cc802ce02f200b38536802ce076200b38258802ce0f3e00b386c5802ce00c600b38241802ce033600b381e3802ce060600b3869c802ce067600b3817c802ce073a00b38053802ce01c200b38079802ce0a5600b380b5802ce07fe00b38315802ce01660ba2806dc20c401b70821006dc2d141985006784188019e1042006784128019e1036006786d98019e00ce00db80bb8036e0fea00db83fe8036e01b600dd808780376022200dd806680376090600dd84e080376076200dd84b68037614a200dd8195803761a8a00dd849a80376064e00dd80ba80376064600dd82bf803760af200dd8535803760f4200dd862e8037618f600dd82358037608e600dd82368037601020c3c806dc019c01b707fd006dc1fd401b70177006dc240401b70825006dc206c01b70db3006dc036c01bb0817006ec03740217032b0085c3514021703270085c00dc021703230085c15e402170a6b0085c317402170c7b0085c11ac021704730085c11b402170081061e403761b6600dd840b8037611b600dd84098037612fe00dd819680376065200dd819280376106200dd84108037612da00dd8529803761c0600dd84778037601b200dd805f8037602f200dd801b80376079a00dd806e8042e021601618095805860646016182bc805860ae6016183c28342a0257032d0095c36cc025703270095c0dcc0257075501b44042e11b6010b80bb8042e0b06010b83768042e025205b2806ec1f8c01bb095b006ec2b4c09d900db846d8036e0ffa00db83fa8036e02ee00db84098036e12fe00db81968036e065200db81928036e106200db84108036e104600db84128036e0afe00db84a68036e005a00db85368036e064600db862e8036e136a00db863d8036e079600db81938036e06e200db81de8036e06d200db80b98036e065600db815d8036e0ea200db806e8380a00cf0db30033c204c00cf09010033c209400cf081b0033c019c01b701a9006dc043c01b70111006dc033401b70483006dc270401b703b1006dc318c01b7096d006dc0cac01b70d45006dc0c9c01b70175006dc0c8c01b707a1006dc15fc01b70579006dc15d401b700db0085c11b402170e2706304036e100600db80668036e090600db81d88036e12da00db81958036e064e00db84188036e104200db85288036e138200db84aa8036e072200db82478036e0cf600db840f8036e103600db80c88036e0fc600db83fc8036e12d200db84048036e068200db86f08036e088600db80128036e0c7e046a8066c0cec019b0b81019f4019e12fe006781968019e0652006781928019e1202006784108019e1046006784128019e1b660067803380336019a00db80bc8036e0d1e00db80188036e135a00db86688036e1c6204f08066c36cc019b09010066c019c019b08170066c28c4019b08250066c206c019b09550066c0644019b00bf0066c0cac019b0d450066c0c9c019b06ab0066c0c8c019b05790066c15d4019b08030066c033401b7046d006dc389c01b7001d006dc2bec01b70e67006dc0c4401b70025006dc2e3401b7080b026a403361b6600cd848080336017e00cd819580336064e00cd819180336102e00cd835580336102600cd840f80336106200cd840d803360fc600cd83fc8033612d200cd80668036e138200db85d38036e0d2200db83a68036e013e00db819f8036e061e00db86828036e145200db85768036e02fe0a188066c1f8c019b00bf0066c0cac019b03270066c0c8c019b01750066c205c019b08130066c207c019b08310066c208c019b00db0066c11c4019b00cd0085c11cc02170a190085c0b54021707950085c1e7c02170c4f0085c066c021700d1044f403360d5600cd841880336104200cd84aa80336001600cd86058033615da00cd80668042e099e010b85c68042e1ce6010b806882b8201b70817006dc1aac01b70c1b006dc35bc01b700a3006dc034401b70b8d006dc28cc01b7080d044e40336181a00cd800580336190200cd80688133a017f0817005fc204c017f0e03005fc0344017f00e1005fc1354017f03f7005fc28cc017f030f005fc202c017f086b05d24019e1462006784098019e12fe006781968019e0652006781928019e0afe0067827a8019e0646006781938019e0656006780168019e00560e068016c20c4005b08210016c2534005b097f0016c0cb4005b03290016c0c94005b08230016c2094005b04f70016c2954005b0e310016c33441919000f80028003e12aa000f81c88003e091e000f84808003e150a000f840f8003e1062000f84108003e1046000f80c88003e1c66000f86d98003e030a000f82ca8003e0976000f85788003e147e000f84b68003e14a2000f84838003e0656000f81938003e0646000f82bf8003e001e002d80c3800b60bb6002d865f800b60fce002d83ec800b619a2002d816a800b61332002d80bc800b61b16002d8275800b600c6002d80168019e1266006780528019e0152006780268019e02ee006783fe8019e1246006785148019e05260067815f8019e0a8a006782f88019e0e8a0a9a8016c12ec005b096d0016c0cac005b03270016c0c8c005b057f0016c36cc005b01850016c176c005b0cbf0016c3344005b002d04904018e030e006380d48018e1152006384dd8018e0ff206868026c0cac009b03270026c0c8c009b05750026c24d4009b081f0026c208c009b09550026c0644009b063f0026c2dac009b046b0026c22841c4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f10085c389c0217019b0085c072c021705a90085c03440a8500dd801c80376017e00dd819580376064e00dd84ab80376102600dd841880376104200dd806e8042e171a010b81368042e174e010b81d88042e0962010b86a88042e0486010b86b88042e1466010b82a88042e01220a96806ec00e401bb0817006ec204c01bb0955006ec064401bb09eb006ec0cec01bb0483006ec270401bb090b0338402ce02ea00b38355802ce1bc60b8c8033c05c400cf0db30033c204c00cf097f0033c0cb400cf03290033c0c9400cf08310033c208400cf01910033c0bb400cf057f0033c0c8c00cf03270033c0cac00cf096d0033c294c00cf0b4b0033c380c00cf08ef0033c1a4c00cf09350033c036400cf) (ReplayFast.packedGroup 2 0x85c00b402170e330085c0014021709010085c003c021700670085c00e402170db30085c205c021701710085c204c0217081f0085c206c02170a310085c02fc021709570085c0cac021703270085c0c8c021705750085c02cc021705730085c211c021700dd0085c200402170b3d0085c25a40217))))
def a4 : List (Nat × Nat) := [(7,0x1e00e40700240108070), (22,0x1e00e40700240108018), (38,0x3811970aa811e06a829013c0610178080032004), (49,0x1fe0bc05c02cc102031), (51,0x7f83c01aa09004202000e206102800c0032010), (89,0xba00e006a826010006102f0140090030010007402200e), (95,0x19741aa08003881840bc05001800bc040011), (102,0x3b583540f8078), (109,0x7003540c0018), (110,0x7e035410808003881840bc05001800bc032011), (133,0xf0072038013c09004202000c2030), (149,0xd6265e2fc84b81e00ba05b019006000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd670002c0c8c000b09350002c0c9c000b032b0002c2574000b0a530002c2b9c000b03b10002c12c4000b04bb0002c2364000b04830002c0cf4000b0df90002c0224000b00850002c022c000b03bd0002c0da4000b04f50002c27ec000b07e30002c224c000b04f30002c2b4c000b04f70002c1d8c000b00e10002c2cc4000b0b650002c0cfc000b0c2b019d400061b66000180c2800061c66000180028000605da000181778000610420001841880006150a0001848080006001e000180168000600020067824f8019e168a006784b68019e14a20067867f8019e06560067849a8019e064e006783cd8019e0646006782bf8019e00ce00698039801a602ee006983fa801a60ffa0069846d801a601ba00698019801a600d2010b805f80ee201bb049f006ec25b401bb032b006ec0c9c01bb0323006ec255401bb0391006ec0d9401bb0483006ec207c01bb081b006ec248c01bb08f5006ec26b401bb0cd1006ec203c01bb0847006ec341401bb09ef006ec1b4401bb013501f8401ce093e007384b6801ce065600738193801ce0646007384aa801ce0722007381b2801ce090600738418801ce104200738528801ce168a00738409801ce103e00738412801ce1036007380c8801ce030a007382ba801ce15fa00738716801ce18f2007383c3801ce12d200738274801ce139206d08033c001400cf00010033c127c00cf096d0033c0cac00cf03270033c0c8c00cf057f0033c003c00cf0db30033c061400cf079b0033c20c400cf08210033c2d1400cf0cff0033c00b400cf01710033c207c00cf081b0033c38cc00cf00670039c05e400e705670039c173c00e709ad0039c334400e708470039c1fd400e707fd0039c341400e70cd70039c27bc00e7080f0039c04d407e1006780028019e00020067824f8019e12da006781958019e064e006781918019e0afe006780078019e1b66006780c28019e0f36006784188019e1042006785a28019e14a20067849a8019e19fe006780168019e02e2006784808019e150a0067840f8019e05de006781768019e1c66006784578019e00ce007380bb801ce0fea007383fe801ce11b600738034801ce07720073805f801ce12460073847a801ce135a00738668801ce0c8e007381e6801ce108e00738682801ce19ae007382d9801ce0d5e08f68034c1ff400d307f50034c127c00d3096d0034c0cac00d303270034c0c8c00d309550034c0e4400d303650034c120c00d303c30034c179c00d306830034c204c00d3081f0034c206c00d308af0034c069c00d3097d0034c2afc00d3072d0034c37bc00d306e90034c03440a510067824f8019e12da006781958019e064e006781918019e12aa006781c88019e06ca006782418019e0786006786d98019e030a006784188019e1042006785a28019e19fe006782f38019e0d06006785288019e02e2006784098019e103e006784118019e104a0067840d8019e0322006780d38019e0aea0067857e8019e1c5a0067863c8019e0f0e006783f18019e12d20067855f8019e09d2006786668019e1aa2006784e48019e1376006783ca8019e0dd20067867b828620003002d0000c05c400030db30000c003c000308130000c00140003097f0000c0cb4000303290000c24040003081f0000c20c4000308210000c208c00030e330000c069c000301850000c000400cf01870033c01a400cf00650033c01ac00cf079b0033c15fc00cf032b0033c19b400cf03710033c361400cf096d0033c294c00cf07e70033c15a400cf09990033c1f6400cf01790033c0ec400cf04b10033c158c00cf08ef0033c0d6400cf01990033c362c00cf00630033c120c00cf0bfd0033c0cec00cf00e10033c03a400cf05190033c0ffc00cf0ba30033c066c00cf00c10033c161400cf093b0033c0d2400cf07f70033c2df400cf0131034340006005a000180b8800061b6600018007800061026000180028000612aa000181c880006091e0001833d8000612020001854280006103e0001841880006104200018412800061036000180c88000605de00018176800061c66000180008019e0352006780878019e0222006780668019e0906006784e08019e0762006784838019e12da006785288019e06560067849a8019e064e006781918019e0afe006783ce8019e00ce007380bb801ce0fea007383fe801ce11b6007380398037608da00dd805f80376124600dd82b980376135a00dd866880376101e00dd8423803761a0a00dd84f780376068200dd809a80fc2017f062100b0401ce115e007384b4801ce0e5a03408033c0cac00cf03270033c0c8c00cf01850033c15d400cf0e2d0033c1e1c00cf0e270033c11ac00cf09690033c27240681000180168000602e20001800780006000a0001848080006150a00018176800061c66000186d980006030a0001803380006102e0001801c800060216000180bb800060fea000183fe8000611b60001805f800060656000181938000606460001806e8000608da00018000801ce1246007382b9801ce135a00738668801ce0c8e007381e6801ce08e2007382d9801ce02de007382a0801ce055e00738094801ce00e606c88000c0c9c000303230000c205c000309550000c0644000302b70000c1884000300b30000c241c000304e70000c15c4000303210000c23bc000302930000c00e4000308310000c2084000302ef0000c0bb400030a510000c0584000305b70000c0a3c000302910000c13840003000d0000c2e34000305890000c00040307009300c1c006407e50161814980586115e016185cf80586074e016181a2805860032016182128058615020161823580586075e067e8059c00e4016708170059c05c401670957005940376007200dd805f80376065600dd819380376064600dd840b80376102600dd840f80376103600dd84aa80376032200dd80d38037612fa00dd84b48037601ba0161847780586120e0161824180586157e0161804f80586093a016185c6805860b120161805182692017f096d005fc23bc017d) (ReplayFast.packedGroup 3 0x2d819e800b61822002d8278800b60ada002d86a3800b60642002d846e800b60b6e0d788007c36cc001f0b470007c23cc001f03910007c123c001f08fb0007c1654001f04bb0007c13e4001f0b330007c36fc001f000f0016c255c005b00390016c2f1c1751000f825d8003e12de000f81958003e064e000f81918003e1666000f84798003e0722000f82478003e0d82000f86d98003e102e000f83ef8003e0fd6000f843f8003e156e000f847d8003e02c6000f82bc8003e197a000f862d8003e006e000f82ba8003e1a3e000f86928003e01460e728002c36cc000b0b470002c2634000b032d0002c0ca4000b03250002c1fac000b087f0002c2adc000b08fd0002c23ec000b01630002c15fc000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x698195801a6064e00698191801a6197a006982ba801a60d5600698033801a60aee00698045837a200cf08170033c1aac00cf0c5b0033c0cf400cf026f0033c120c00cf07770033c028c1229002d847d800b611fa002d8548800b6131a002d8196800b60652002d8192800b612ba002d8529800b60762002d8256800b6095e002d82b1800b60906) (ReplayFast.packedGroup 1 0xb611f6002d847e800b61522002d840b800b60fbe002d83f5800b610fe002d855b800b611e6002d80b1800b6005a))))
def a5 : List (Nat × Nat) := [(0,0xf00720380120084), (2,0xfe078024010a0800308140060010), (7,0x1fc0f007002141000700308140060011), (22,0x3f81c80e004f021410007103701840a00300178080030011), (51,0xd5e55407f03801980c804001b80c205e02800c005e02000f8074022004), (89,0x2e803801aa08003081780a00300178074032011), (95,0xc6855407f83901bc0da06b03401900be05d023810805001d80c004001d00c804401c004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5847d8001614420005843f80016109e0005855b8001611fa000580b1800161b66000585a380016026a00058002800360352000d80078003612de000d819580036064e000d8191800360afe000d8016800360212000d86c9800361ab2000d819e800361562000d842480036107a000d8346800360616000d82418003614be000d80068042e004a010b80bb8042e021601298491804a615ae01298403804a60fe206868085c25bc0217032b0085c0c9c021703230085c15fc021700390085c0c2c02170db30085c205c02170d230085c23f4021708f30085c0a4c02170b9f0085c35f4021700210085c0064021700570085c05fc021700dd0085c11b4021702b70085c1884021705f90085c1d24021703a10085c118c0217050505d440376052600dd818580376107a00dd81938037610fe00dd8427803760fda00dd84508037618ae00dd823580376143200dd851680376084a00dd815d803760e1a03a08012c0cac004b03270012c0c8c004b01850012c15d4004b0e2d0012c1e1c004b0e270012c228408d5000d84b7800360656000d8193800360646000d83ef800360fd6000d843f80036156e000d847d800360af2000d865e80036001a002583f980096189a0025844881a1a001b00370006c205c001b096f0006c0cac001b03270006c0c8c001b0d230006c23cc001b01630006c15d4001b000d0012c2ea4004b09150012c009401bb0057006ec18fc01bb0c45006ec11ac01bb02d7071340036006e000d840b800360656000d843f80036109e000d84798003602c6000d84cb80036001a00dd804e80376004200dd8012803760a1a00dd831f8037608da00dd8450811aa005b00010016c0014005b000f0016c25bc005b032b0016c0c9c005b03230016c15fc005b01a90016c04d4005b0db30016c2d1c005b08f30016c0e44005b048f0016c23ec005b0a210016c1f7c005b07eb0016c21fc005b0ab70016c23f4005b01630016c13e4005b06c10016c2ccc005b054f0016c040c005b078f0016c2124005b083d0016c1a34005b030b0016c297c005b002d006ec01a401bb0575006ec0374021709230085c2b5c021708070085c1fc40d0d00dd859980376065600dd819380376064600dd82bf80376007200dd86d980376102e00dd869080376014600dd800c80376004200dd818580376109200dd847e80376052600dd86be8037602fe00dd806e8042e0cb2010b81d28042e032a010b81558042e152a010b836e811aa01bb0039006ec23cc01bb0391006ec123c01bb06c1006ec0cac01bb0327006ec213c01bb08fd006ec2cb401bb009d006ec1afc01bb0735006ec1cf401bb0a9d006ec094401bb0a19006ec19e408d900698045838b2005b05790016c32f4005b0c5b0016c15d4005b0a690016c22440d0d000f86d4812ea000b00010002c04d4000b0db30002c2d1c000b08fb0002c2884000b01850002c0014001f08170007c003c005b002d0034c01a401bb00dd0085c255c0217010b0094c1a940253096f0094c04a402c3032b0193404d611fa0135847d804d611e601358431804d6138601358417804d6105a026e8085c2adc021708930085c23ec02170a210085c0014021700390085c05c40217000f0085c36cc021708170085c2d1c021707eb0085c0614021709570085c042c026b032b009ac0c9c026b0129009ac0ec4026b0de3009ac120c026b0847009ac2b4c026b033d009ac11b4026b0c07009ac0214026b0d57062f404a6156e01298449804a602ee0129801c804a61aaa012985d4804a60d56012983a7804a61ab6012982b9804a608e60129850c804a61092012985698298a021700390085c205c021708fd0085c23ec0217095d0085c2b9c02170bab0085c388c021706710085c120c021700a30085c1da4067900dd801c803761b6600dd840b80376168e00dd84c680376065a00dd8194803760fd600dd84278037611fa00dd847d8037611e600dd819180376064e00dd81958037612ba00dd85298037615ce00dd81d8803760ac600dd84e180376090600dd84ab80376067a00dd85d58037612c600dd86a9803760e9e00dd84f580376031600dd81b780376141a00dd819d803760fce00dd862b815aa00d300390034c205c00d307eb0034c23f400d308fb0034c23cc00d301630034c2a4400d309570034c01a401bb032b006ec0c9c01bb0323006ec15d401bb0073006ec2cd401bb06a5006ec2ac401bb074f006ec355401bb008b062f401ce12ae0073801c801ce102e00738716801ce01160073819e801ce04de00738241801ce105a00738485819c200d309570034c00e400d308170034c23f400d308fb0034c257400d30a530034c2b9c00d30bab0034c388c00d305630034c120c00d3033d0034c304400d307690034c16fc00d300a30338400b6131a002d8196800b60652002d8192800b60fbe002d83f5800b610fe002d855b800b611fa002d847d800b611e6002d8016801a6112600698034801ce006e0073865e801ce064600738193801ce0656007384ae801ce14a600738573801ce0762007382b1801ce138600738241801ce067a007384b1801ce011200738042801ce06e6007381b4801ce13f6007383f1801ce15a604228034c05dc00d308170034c1f7c00d307eb0034c21fc00d30ab70034c23ec00d308f30034c01a400e703230039c15e400e70cbd0039c248400e708030039c0f4c00e701930039c28bc00e700a30039c038400e70aed0039c135400e709970039c24b400e7089d0039c11cc00e7019b0039c217400e708970039c2cd400e70bef0238401a6156e00698449801a6131a00698196801a6065200698192801a60fd60069843f801a611fa0069847d801a6064e00698195801a612ba00698529801a615ce006981d8801a60ac60069846c801a609060069819e801a612c600698044801a6010a006981b9801a606d2006984fd801a60fc600698569801a60e46006986bc813b2005b098d0016c0cb4005b03290016c0c94005b002d0034c00c400d3068f0034c351c09e1) (ReplayFast.packedGroup 3 0xab70016c058c005b04f50016c351c005b0d3d0016c1a3c005b018b02e3400360002000d847d800361442000d8479800360722000d83ef800360fd6000d843f80036156e000d847e8003602c6000d86d9800360b2a000d825d800360e4e000d8562800361666000d84b7800361a46000d81ab80036126a000d819580036120e000d846480036064e000d8191800360afe000d8006800b6197a002d801c800b612ae002d8690800b612160b2c8006c23cc001b05950006c12ec001b0d230006c241c001b0db30006c058c001b0b330006c24d4001b03910006c123c001b06c10006c00dc001b06ab0006c347c001b0b2d0006c028c001b07790006c39cc0be1000580008001611e6000581c880016091e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9350051c204c01470ab70051c23cc014704f50051c174c014705c70051c38f401470e3b0051c062c014702ab0051c0da401470bd505ad400b6156e002d80168028e0ffa00a3845d8361a005b08fb0016c23f4005b057f0016c0c8c005b03270016c0cac005b095d0016c2b9c005b08d90016c359c005b098d0016c0cb4005b03290016c0c94005b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3250051c13cc014708fb0051c23f40147057f0051c0c8c014703270051c0cac0147095d0051c2b9c014708d90051c12c4014703b10051c294c014701630051c359c0147) (ReplayFast.packedGroup 0 0x51c26340147032d0051c0ca40147))))))
def a6 : List (Nat × Nat) := [(2,0x3f81e00e407002400c2030), (6,0x7803901c009004001c00c2030), (7,0x6b107f03c01c0081), (18,0xcb855407a029013c09403701780a00300178064022004), (22,0x1fe0e4070026412008504001c40dc06102800c002000e), (52,0x15500fe06e02f014006002f00f8064022004), (57,0x6af2aa03f81980c804001c40dc06102f014006002f00f8064022004), (81,0xff072038013c098048021410007103080c005e010), (110,0xc6855409704702300fd07c82ec13e08503700c005e0280100074032011), (154,0x7f02140c205f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd83d18003619be000d82ce823520017098d0005c0cb4001703290005c1fac0017084f0005c23f4001708fb0005c36cc001701850005c061c0017000b0006c0cac001b095d0006c12ec001b00650006c01ac001b057f0006c19b4001b03710006c1f9c001b056b0006c2c84001b0aab033e4002e030e000b83f58002e109e000b847e8002e1b66000b80c28002e064e000b82ee8002e197e000b83f38002e0ad6000b85908002e1556067c8002c0004000b08fb0002c2884000b08f30002c0e44000b07df0002c1fac000b087f0002c2adc000b08fd0002c058c000b0db30002c0014001708af0005c002c001b01a90006c29bc001b0a890006c0034005b08130016c36bc005b04830016c1924005b03b10016c25bc005b09890016c348c005b032b0016c11b4005b09070016c0c9c005b046b0016c0c8c005b00810016c15fc005b06a30016c2be4005b00570016c00b4006f0039001bc38b4006f0b9f001bc29941ab5002d8236800b60656002d8235800b60102002d8193800b60646002d82bc800b6197a002d8401800b6006e002d8629800b618e2002d850c8313a001b00010006c2adc001b00050006c002c001b01a90006c2a24001b0a6f0006c23cc001b03910006c1f7c001b07eb0006c21fc001b08fd0006c23ec001b01630006c36cc001b04bb0006c1c9c001b0ac50006c2ccc001b096f0006c0d5c001b09350006c0cac001b046d0006c2324001b03270006c11ac001b03230006c0204001b057f0006c2be4001b00570006c0034005b0cbd0016c00e41a41000d86d98003602c6000d859980036126a000d801b8347a001700050005c0004001708fb0005c2884001707eb0005c213c00170ab70005c23f4001708f30005c36cc0017000d0005c204c0017002d0005c028c001701710005c00e40017010b0005c04a4001701770005c1ff4001708bb0005c06d4001705c70005c25bc0017032b0005c0c9c001703230005c35a400170d5b0005c1a8c0017017f0005c1f9c0017056b0005c0a4c00170c870005c0cfc00170a190005c0afc0017009f0005c02540017000b0186404a611fa0129847d804a6025201618429805860b7e0161841581bba025300390094c05c402530db30094c205c025308130094c22bc025301a70094c2adc025308fd0094c23ec025308f30094c0614025309570094c16fc02530b350094c20b4025306ab0094c1d3c025309eb0094c04a402c3032300b0c35b402c3047300b0c1a8c02c3057300b0c1f7402c307d900b0c2af414c5012986d9804a61026012984c6804a6065a0129855b804a611fa0129847d804a6064e01298195804a612ba012982e3804a61c76012980c5804a60ffe012981b4804a6175a0129873c80dca02170db30085c0004021708fb0085c2884021700050085c00340217002d0085c028c021700390085c204c021708af0085c1fac0217084f0085c2adc021708fd0085c042c025301770094c1ff4025308bb0094c06d4025305c70094c35740253096f0094c0cac025303270094c0c8c025304710094c356c025307e70094c15ac02530b9f0094c2864025300d106404042e11fa010b847d8042e021601298429804a60aea01298191804a6064e01298195804a612ba0129857382362021700390085c36cc021708130085c21fc0217084f0085c2adc021701630085c042c025303230094c15d402530e2d0094c062c025308bb0094c06d4025305c70094c10bc0253096f00124042e1b66010b84ab8042e0072010b840b8042e1026010b855b8042e11fa010b847d8042e131a010b81938042e0656010b84ae8042e14a6010b85d58042e0b8e010b871d8042e0ce2010b83ff8042e00ae012a8051c36cc014700010051c23ec01470a210051c00140147000d0051c00b4014708130051c23f40147010b0051c028c0253012900b0c214c02c305bf00b0c20ac0ddd01298016804a6102601298085804a600620129840b804a60fbe012983f5804a610fe0129855b804a611f601298479804a6030a0129809480586064e01618191805860af20161865e805860aea01618352805860d4601618401805860d56016184b7805861752016186b2805861cd2016183a68058608e2016184fe80586067e0161849480586108208ba8094c26340253032d0094c0ca4025303250094c2adc025308fd0094c23ec0253032b0094c2574025304ad0094c12bc025307230094c171c02530e3b0094c16dc0253056f0094c351c0253018b0094c0da4025303210094c0d8402530e6702b64042e131a010b81968042e0652010b81928042e10fe010b855b8042e11fa010b847d8042e0ffa010b845d8042e036a010b86c38042e0af2010b81918042e064e010b81958042e12ba010b82e38042e02f2010b864a8108a01470db30051c0004014708fb0051c2884014700050051c00340147002d0051c205c0147098d0051c0cb4014703290051c0c9401470ab70051c23f4014700310051c028c021708530085c15d4021704f10085c0c8c02170d470085c0c9c021708dd0085c39bc0217032b0085c2ed402170e710085c0dcc0217095d0085c294c0217005703aa4028e005a00a380188028e102600a383ef8028e0fd600a3843f8028e156e00a3847d8028e030a00a380518042e064e010b81918042e197a010b82ba8042e1af2010b87348042e08d6010b87358042e0f0e010b8630811b20063098d0018c0cb4006303290018c0c94006300310085c1a3c02170d4702784028e11f600a3847e8028e065600a384ae8028e096200a381d88028e14a600a3840b8028e102600a384c68028e065a00a381948028e064a00a3855b8028e02c600a386bc8028e1c7600a381b48028e17be00a382788028e1a8e04ee8016c204c005b098d0016c0cb4005b03290016c0c94005b087f0016c2adc005b08fd0016c23ec005b01630016c15fc005b0d670016c0c8c005b09350016c0c9c005b032b0016c2574005b002d0051c028c021707fd0085c06d4021705c70085c05e40217058f0085c325409ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5000cc2d0c003308fd000cc28fc0033049f000cc25bc0033032b000cc0c9c00330323000cc15fc0033002d000cc23cc00330391000cc2adc0033084f000cc21fc003307eb000cc003400330d95000cc35640033030b000cc212400330163000cc2ba400330ab9000cc243400330b45000cc330c00330069000cc15d4003301a9000cc041400330101000cc24d400330497000cc061400330293000cc2e7c00330d7d000cc008400330019001bc014c006f0057001bc05fc006f0d7b001bc0374006f0473001bc286414c5002d824f800b612de002d8195800b6064e002d8191800b611e6002d81c8800b606ca002d8241800b60786002d847d800b611fa002d85a2800b61986002d8574800b6156e002d8457800b6005a003780bb800de0ffa00378532800de117600378643800de1ab600378374800de19d60037828d809aa005b032b0016c0c9c005b03230016c21fc005b084f0016c2adc005b08f30016c058c005b05750016c2bf4005b0e2d0016c0094005b018b0016c0b94005b02e10016c0b74005b08bb0016c06d4160d000d8193800360646000d85a2800361986000d80b8800360bce000d83418003615d2000d81c88003606ca000d856380036030a000d855c80036121a000d86088003612c6000d82ba800360abe000d8042800361126000d8408800360772000d83f18003615a6000d816b8003615ae000d82b380036173e000d80688003607fa000d86f9800360332000d8239800361366) (ReplayFast.packedGroup 0 0xcc36cc00330001000cc23ec00330a21000cc002c0033))))
def a7 : List (Nat × Nat) := [(2,0x1e00e407002400c2030), (5,0xf0072024010a031), (6,0x1abcc680fe07203801a80cc064029012808804001c40dc06002800c005e011), (12,0x1e00e4070024004001d), (22,0x3fc1c80e004281c40dc06002800c005e011), (24,0x7002781200850308084030011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36e8006c0cd4001b03310006c0c8c001b03270006c0da4001b032d0006c0dcc001b00810006c0cac001b096d0006c28dc001b0d1b0006c22c4001b08af0006c1ae4001b03290006c0c94001b08b50006c05b4001b04f10006c15b4001b08030006c2014001b0c490006c29f4001b0dad0006c2c8c001b03710006c1f04001b0cb701d640016064600058193800160656000581978001606660005839380016072200058000800160976000584b680016146e000581a68001612e6000584ae8001612e2000586d98001616320005819a800160662000581968001606520005819280016116a0005800280036115e000d8458800361a36000d8006800e602f200398584800e6112a003981b8800e606de003982d1800e60072005386d68014e03ca005380298015e06d2005780418015e056a005780238015e15f200578030819ca00a708470029c22bc00a701a70029c0cbc00a703330029c197c00a704bb0029c282400a703390029c25b400a70db30029c2a2400a70abd0029c1fdc00a700370029c17c400a700ef0029c03c400a7060f0029c1554143d00398584800e602f20039851b800e61a3600398458800e6115e0039845a800e60b3600398589800e6022a00398478800e607aa003981d1800e6180600398165800e6107600398437800e611160039833f800e60d0200398219800e602b2003984c7800e60dc6071a8006c1654001b03230006c0c9c001b032b0006c0cbc001b03330006c1214001b065f0006c12ec001b0a090006c0ce4001b09750006c241c001b0db30006c25c4001b09350006c0d34001b09730006c2574001b09830006c25b4001b0b190006c125c001b03350006c0cc4001b032d0006c0ca4001b03250006c0004001b0dcd0006c02bc001b00f30006c003400730033001cc0dc400730037001cc29bc00730a89001cc0dcc00730369001cc02040bbd003780d3800de0fee00378521800de0c0605f08019c312400670a9f0276400360976000d819180036064e000d8195800361306000d8197800360666000d82ca8003612ea000d8483800361b9a000d807980036015e000d8056800360e4e000d832f800361412000d819c80036069a000d84b98003612e2000d84b6800361b66000d858c80036066a000d819880036065a000d8194800360002000d80198003606d2000d854480036001a003783fb817c2006703230019c0c9c0067032b0019c0cbc006703330019c0e44006709350019c0c9400670c1f0019c0adc006706970019c13c4006700510019c200c00670c490019c2c8c0ce5000d804e80036034e000d83f1800361512000d83fc800361486000d815f800360592000d8301800360aa6000d839c80036120a000d81b880036018a000d80d1800360bb2000d81a38003602e6000d809882772000b04bb0002c0c8c000b03270002c0cac000b096d0002c0cd4000b03310002c0004000b002d0002c0da4000b0d990002c12ec000b03350002c0cc4000b03230002c0c9c000b032b0002c00b4000b03690002c2824000b03390002c13e4000b032f0002c0ccc000b07270002c36cc000b09710002c24d4000b00010002c25b4000b0a370002c25cc000b09750002c2574000b0b190002c1ae4000b032d0002c0ca4000b05950002c22d4000b00050006c05e4001b0b090006c2254001b03710006c0dbc001b000d0019c00cc006f008b001bc0064006f0cf3001bc17c4006f0851068e400ce09760033819a800ce066200338193800ce065600338016800ce06d200338504800ce06720033827c800ce1b66003384b8800ce126a003384b6800ce065a00338194800ce064a00338278800ce09de0033853b800ce1472003381b9800ce138a003380448328a00330327000cc0cac0033032f000cc0ccc0033008b000cc2f04003300fb05d0400360002000d85848003602f2000d825d800361412000d819c8003609f2000d8197800360666000d82ca8003612ea000d84838003612da000d851b80036069a000d84ae8003612e2000d84c180036066a000d819880036065a000d819480036064a000d819b80036116a000d80ba80036013a000d82cd800361006000d853e80036022a000d81ea800360746000d80b48003605a2000d816780036074e000d800c8003607a6000d8006800ce028e05f0800cc1f8c0033002d000cc36cc003304bb000cc25c400330935000cc25b4003302db000cc0064006701430019c062c1945002d825d800b61412002d819c800b609f2002d8197800b60666002d8393800b612e6002d84ba800b612e2002d86d9800b6010a0e0a800cc0ba4003302db000cc0b8c003308b7000cc04fc00330143000cc055c00330843000cc0f7c0d6d000d84018003607a6000d81f1800360326000d80a28003602de000d820b8003606c6000d807180036111a044c8002c12ec000b03230002c0c9c000b032b0002c2824000b03390002c13e4000b032f0002c0ccc000b065f0002c1654000b09750002c241c000b00010002c25b4000b0a370002c0d34000b095d0002c260c000b0db30002c2c64000b03350002c0cc4000b032d0002c0ca4000b03250002c22d4000b0dcd0002c02ac000b00ad0002c372c000b08030002c2014000b01150002c2d64000b0b230002c3834000b03d50002c0dc4000b05a30002c0dbc000b008b0002c0224000b016b0002c182c000b056d0002c088c000b0d4b0002c1894000b05f10002c0eb4000b060f0002c185c000b00c7050f400061b66000180008001602c6000584798001611f60005847e80016156e000584278001610fe000583f5800160722000585108001600160005800280036093e000d85a180036147e000d85a28003615d2000d84b7800361986000d819580036064e000d8191800360afe000d8016800361572000d800680066121a00198034800660352001986ca800661ab2001982ba8006610920019841e800660616001984498006614be0019801080066006600188010c15d4004309230010c2b5c004308070010c1fc40d0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x390029c0da400a7024d0029c2b2c00a70cf30029c03ec00a701a50029c2f0400a70d4b02f8400e61b660039825d800e612e20039849a800e61b32003982ba800e60df20039868a800e61472003984e2800e6194600398677808da001b018b0006c022c15150005825d80016066a0005819880016065a00058194800160b2a0005800080016116a000586d98001606460005819380016065600058197800161632000584b6800161306000584b88001612ba000584ba8001612e60005819980016069a0005851b80016120e0005832f800160e4e00058002800360352000d86e38003614de000d85448003606e6000d81b480036001a0039860f800e602f200398584800e6112a003981b8800e61352) (ReplayFast.packedGroup 2 0x730579001cc22d400730a37001cc2d6400730803001cc12ec00730335001cc0cc400730595001cc36cc00730185001cc0cbc00730983001cc25c400730975001cc25cc00730a09001cc00b400730333001cc24d400730339001cc197c00730727001cc13e40073000d001cc38340073))))
def a8 : List (Nat × Nat) := [(0,0x7803901c0090), (2,0x1744aa80f007203801980840380184060018), (6,0x17401a808403f80fc05e018), (12,0x74038118d8bf20d405d82000fe07903701900a803001780a403e00e), (16,0x2e804001bc0bc05c02cc03c01c), (22,0x32e95501fc0f004001c0076030), (25,0x2e903fc1920ad0488238038018), (27,0xed673f0be04041fe0f0038018409a02d), (28,0x65d2e815501fc0f007203501920a804882101000700308178060018)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3845e8028e103200a386d38028e097600a381918028e064e00a381958028e141200a3819c8028e09f200a382ca8028e065e00a381998028e090a00a383938028e0cbe00a386d98028e12e200a3849a8028e066a00a3844d8028e068600a384b98028e130600a386e18028e168e00a384188028e092e00a381988028e065a00a380bc8028e0fde00a384228028e1b9600a386f68028e03ca00a386ce8028e183e00a381b48028e0fca00a380aa8028e0cfa0e16803cc12ec00f30323003cc0c9c00f3032b003cc282400f30339003cc13e400f30595003cc0cbc00f30333003cc121400f30727003cc197c00f30db3003cc25c400f30935003cc0cd400f30005003cc226c00f30343003cc25cc00f30975003cc260c00f30dc3003cc2d1c00f30001003cc206400f30831003cc125c00f30331003cc0cb400f30329003cc0c9400f308b5003cc05b400f3002d003cc0da400f30d99003cc014c00f301e5003cc022c00f30e09003cc05e400f3059b003cc1f4400f30c39003cc33cc00f3036f003cc069400f3001907104014e0fc60053840c8014e10620053844d8014e116a005380c28014e1006005384028014e0b72005385ac8014e0fd20053870b8014e119a005383f28014e05ae0053859c8014e196a005380158014e0b66005385a48014e0dfe005386638014e0b6208e28015c0b5c005707e50015c1f8c005702cb0015c1d04005706f70015c179413b10005800080016000a002b82bc800ae100a002b8029800ae0056007980d4801e600f200a384aa8028e0b9600a383c78197a00f301a9003cc279c00f30053003cc36fc00f30db3003cc2d1c00f308b5003cc200c00f30b23003cc201400f3016d003cc28dc00f30827003cc371c00f30115003cc197c00f30661003cc0f5400f30333003cc254400f30953003cc05ac00f3032f003cc24d400f3032b003cc0c9c00f30c7f003cc11cc00f3006f003cc015400d5006f8236801be00ae006f830d801be031609ce8035c24d400d701a90035c1f8c00d70d990035c22f400d70a830035c15d400d707e50035c14b400d7046b0035c01740a690053845a8014e1006005385918014e100a0053825d8014e1b66005386248014e0072005384aa8014e104a005384118014e1042005384b68014e160a005386828014e155e005381c88014e0cbe005383938014e07a6005385628014e14a2005381958014e02de005381ab8014e067e005380b38014e0dce0053849a8014e064e005384648014e08e20053801e8014e0532005381588014e081e0053802f8014e089e005382018014e110a005384448014e0096050e801cc3124007308af001cc2014007308b5001cc28dc00730827001cc22c400730115001cc36b4007303d5001cc0e8c00730b13001cc300c007302cb001cc23c40073083b001cc21bc0073088b001cc19fc00730681001cc278400730159001cc06d4007306e3038d400ae116a002b82bc800ae1006002b8591800ae100a002b824b800ae0976002b82ca800ae02da002b86d9800ae030a002b85a3800ae1b7e002b801c800ae0322002b84aa800ae1036002b8412800ae1046002b8410800ae12da002b8582800ae090a002b86a2800ae07a6002b851a800ae158a002b8528800ae1482002b8195800ae02de002b80b3800ae0dce002b849a800ae064e002b8238800ae007a002b8029800ae0056006b83e7801ae151e006b8235801ae0abe006b8527801ae00be04548029c0e4400a7048f0029c197c00a705950029c36cc00a701850029c308c00a70a8f0029c157c00a709670029c2fdc00a70e7302f8400e61b7e003986d9800e6168e0039845a800e60af200398401800e6164600398402800e602da003980c2800e6146e00398413800e61976003985ac800e6022a003981ea800e602d60039801c8014e0656005381938014e18fe005383e98014e00a6006b802a801ae0e0a006b8030801ae00ae006b853c801ae139e006b80c582c0200af046d002bc15d400af0e27002bc21540c35005584028015602da0055819580156064e0055863f8015605320055808a80156030a005586cc801560f02005582ba801560df200558235801560a620055842a8015600560055865380156111e0055851c8015609920055815480156194a005580b780156025a0055802e8015600c20055803c8015610b6005583508015600de0055829b80156053e070a8029c15e400a708050029c05b400a7032b0029c0c9c00a70c7f0029c22d400a701150029c0f5400a7016b0029c36cc00a70b470029c200c00a70b230029c165400a701850029c014c00ab0a73002ac261400ab0861002ac09f400ab000d002ac186c00ab046d002ac366400ab0575002ac015400af0573002bc357c00af0d15002bc129c00af0be9013c401560fc60055845a8015607aa005580c28015602ea005581d18015605a2005581678015600ca005582988015617ee005585df8308a00a708b50029c15e400a708050029c0f5400a7016b0029c2d6400a70dbf0029c36cc00a70b470029c200c00a70b230029c061400a70053002ac11b400ab0705002ac015400af00f9002bc02b400af0937002bc106400af030f002bc064c00af0195002bc351400af0599002bc027400af027d002bc144400af000d002bc0b040815005384028014e02da005381958014e064e0053863f8014e1b7e005386d98014e168e0053845a8014e1006005385918014e030a0053845b8014e1b32005382ba8014e10aa005380298015e0ae6005786538015e1abe005784478015e094e005780b78149a00a707e30029c22d400a703d50029c05ac00a70db30029c2d1c00a701850029c05d400a702bb0029c0e8c00a709810029c186400a701690029c0b4400a702cf0029c014c00af00570035c216c00d70ca50032c1f9416f5005786d98015e10aa005786df8015e168e005781d38015e007a0057828f8015e0a4e005780578015e002a005785c18144200a707e30029c36cc00a7018b0029c022c00a700870029c2dec04b9) (ReplayFast.packedGroup 3 0xa3837c8028e05a600a3808f8028e08820b48803cc36cc00f30b47003cc000400f30005003cc206400f30831003cc226c00f30497003cc12ec00f30335003cc0cc400f3032d003cc165400f308b5003cc0c8c00f30327003cc0cac00f3032f003cc25c400f30973003cc282400f30343003cc0ccc00f30935003cc0ce400f3065f003cc121400f304f9003cc01e4014701a90051c1e440147078f0051c041c014701030051c21240147083d0051c0c2c01470ac10051c1a3401470da70051c22f4014708df0051c028c015709870055c349c0157049b0055c1ebc015707db0055c0bcc015702f10055c385c0157083b0055c1f940157084b021a4028e109200a381858028e11be00a3841e8028e0002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3430051c00b4014703330051c24d4014703390051c1214014704f90051c0034014700a30055c0da40157023f0055c093401570acb0055c33cc015706450055c02bc015705f30055c11ac01570dcd0055c29e40df100a3825d8028e141200a3819c8028e09f200a384c18028e100a00a3844d8028e1b8600a384188028e0fc600a386cc8028e1c1e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x89b0051c370c01470db30051c2d1c014708310051c125c014704bb0051c0cd4014703310051c1654014701850051c0cbc014709830051c25c4014709730051c28240147) (ReplayFast.packedGroup 0 0x51c2064014705790051c2014014708b50051c16e4014707e90051c2d640147))))))
def a9 : List (Nat × Nat) := [(2,0xaa80f007203801980840380184060018), (21,0xef07202ec1700b705702a011603a), (28,0x7f83c01c80d40660264122084), (41,0xc6c5d1072033417609904882100fe072037019009203a017804801c004), (42,0x32e1740aa80d406482ec15009904882100dc06101800bc05a021), (43,0x65c2e802e813c06e01780b405200c), (50,0xbc05d82dc15409a), (53,0xdd86342e815501a80bb05c024410808103701780a802f01680a4040004), (55,0x65c2e803501740a004c82100dc02f01680a401c00c), (60,0x1744aa80fe07803901c00840380184060018), (81,0xcba5d02aa03f81e00e406682441080800380184060018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa381938028e065600a381978028e066600a383938028e072200a386d98028e097600a384b88028e126a00a3819a8028e113600a381a18028e12e600a384c18028e163200a382ca8028e1ca600a384588028e066200a381968028e065200a381928028e030a00a380418028e183e00a3834b8028e02f200a385848028e0b3600a3802f8028e187200a3808f8028e06de00a382d18028e0e2e00a384df8028e13a600a380b38028e098a01f08047c0004011f00050047c2064011f08310047c0054011f0d1b0047c01e4011f01e50047c0c8c011f03270047c0cac011f032f0047c0ccc011f065f0047c22c4011f08af0047c069c011f089b0047c12ec011f03350047c0cc4011f032d0047c0ca4011f0db30047c0614011f07e30047c2a24011f07f90047c1fdc011f0a430047c07c4011f008f0051c23140147036f0051c38d4014703730051c20441969008f84188023e1512008f83fb8023e03e2008f81918023e064e008f81958023e065e008f81998023e0cbe008f80d38023e1486008f83fc8023e0fc6008f845b8023e0002008f840c8023e1a36008f80f28023e0976008f819a8023e1136008f81a18023e1306008f86d98023e1632008f82ca8023e1ca6008f81988023e065a008f81948023e064a008f845a8023e02f2008f842b8023e108a008f86e68023e1c12008f82768023e01d2008f80798023e010e008f839c8023e087e008f81b98023e16ce008f80d18023e06de008f816b8023e169a008f83a08023e079209cc803cc0c8c00f30327003cc0cac00f3032f003cc0ccc00f3065f003cc12ec00f30a09003cc0ce400f30335003cc226c00f30343003cc36cc00f30b19003cc20c400f308b1003cc22bc00f30001003cc206400f30331003cc0cb400f30329003cc22d400f30185003cc200c00f30805003cc16e400f30b59003cc1fa400f30371003cc168c00f3036f003cc01e4011f03690047c26e4011f03730047c1ffc011f09d30047c321c011f0be10047c17c4011f02db0047c10fc011f00e70684401e609760079819a801e6066200798196801e6065200798000801e6103200798402801e60b72007983f4801e606de007985ac801e6064600798193801e6065600798197801e606660079832f801e6072200798504801e606720079844d801e6068600798418801e61b66007980c2801e61512007985ab801e60fee0079838b801e606e60079837e801e60be200798073801e6017a0a44800ac0004002b0005000ac2064002b0831000ac226c002b018f000ac1ae4002b0497000ac22d4002b016d000ac36cc002b0185000ac2d1c002b0dc3000ac01e4002b0579000ac200c002b0805000ac2d64002b00a3000ac02ac002b032b000ac0c9c002b0c7f000ac11cc002b0299000ac0374002b08eb000ac2544002b0953000ac2614002b091d000ac24d4002b00ef000ac11b4002b053b000ac01bc002b02b5000ac05ac002b09bf000ac2d24002b0167000ac1b9c002b0169000ac1834002b003d000ac2214002b046b000ac100c002b0451000ac29e4002b0a8f000ac017c002b0061000ac01fc002b008f000ac303c002b0015005bc389c016f040f005bc104c016f081d005bc02dc020305910080c0a74020303b50080c1bcc020302c301c4403be035200ef83f1803be150600ef845e803be0fca0964806ec20c401bb0391006ec197c01bb048f006ec0cf401bb0791006ec1e3c01bb0a7106da402ae106200ab825d802ae065e00ab8504802ae066600ab819c802ae0cbe00ab827c802ae0f2200ab83c7802ae14e20db48051c2064014705790051c2014014708b50051c16e4014707e90051c2d640147089b0051c370c01470db30051c2d1c014708310051c05b4014701850051c028c0157032b0055c0c9c01570c7f0055c11cc015702990055c02ac01bb046d006ec14ec01bb00d1006ec01bc01bb00c5006ec05ac01bb0835006ec26fc01bb0167006ec1b9c01bb060d006ec00f401bb046b006ec100c01bb0a79006ec017c01bb007f006ec389c01bb06f9006ec103c01bb0847006ec0e7c01bb017301da40346030a00d1842a80346126a00d1854780346106a00d1842d81732018b08190062c22d4018b05790062c2d64018b032b0062c0c9c018b04730062c11b4018b02b50062c0614018b053b0062c20c4018b08050062c05b4018b0c7f0062c063c018b04970062c01bc018b016b0062c20d4018b09bf0062c2d24018b01670062c1b9c018b01690062c1834018b003d0062c11ac018b04030062c29e4018b0a8f0062c0174018b00af0062c01fc018b0e270062c11f4018b04c70062c24e4018b04cd0062c1644018b00150062c0e14083500ab8402802ae106200ab86cc802ae015600c5837c8031605a600c5808f8031608820b488055c20c401570d990055c15d4015700ab0062c36cc018b08550062c1f8c018b08b70062c2064018b08b50062c2d64018b03270062c11cc018b08050062c16e4018b07e90062c200c018b089b0062c370c018b0b470062c1654018b01850062c031401a309510068c216c01a308370068c220c01a30ca50068c09d401a308cd0068c1f9401a302d70068c2ce401a30c230068c2f8401a3017d0068c00ac01a301390068c049c0b6500c58418803161b3200c582ba8031610aa00c583f180316100a00c580b680316064e00c5863f80316103200c5845a8031616b200c5823980316053200c582dc803160fd200c58401803160d7200c582b880316064200c580c28031616ea00c5802e8031600c200c5820280316133e00c580b78031602e600c581cf803160ae600c583a380316068a00c5838180316059600c58235803160fca00c5816b8031608ae01388055c20c401570d990055c1f8c015708b70055c2064015708050055c22d4015705b90055c1fa401570b590055c200c0157089b0055c36cc015701850055c062c0157008b0055c1e1c0157025d0055c0b5c01570b390055c2f840157002b0055c16cc01570b490055c1bfc01570cc70055c16c411c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9ff005bc20ec016f04b5005bc200c016f0375005bc0c7c016f0d1b005bc226c016f016d005bc1f8c016f0a89005bc1fe4016f0b57005bc299c016f07f7005bc028c016f032b005bc0c9c016f046b005bc14c4016f0c7f005bc11cc016f0787005bc0aa4016f0299005bc0aec016f0c65005bc0de4016f0a61005bc21dc016f031b005bc0e0c016f037d005bc0c74070100a3825d8028e066a00a384c18028e141200a381a18028e1b9a00a3819c8028e015200a380748028e09d600a382f88028e087e0e5a8047c0054011f00050047c20c4011f00790047c028c011f01ed0047c2a24011f01a900474028e000200a380028028e103200a384188028e002a00a3868d8028e00f200a380f28028e0646) (ReplayFast.packedGroup 2 0x2f6097600bd86d9802f6065e00bd858c802f6130600bd8704802f6066600bd80c5802f6010600bd832f802f6047e00bd868780932016f0805005bc22d4016f0db3005bc2154016f035f005bc0c5c016f036d005bc2064016f0b59005bc16e4016f07e9005bc26bc016f0185005bc22bc016f0831005bc22c4016f))))
def a10 : List (Nat × Nat) := [(10,0xaa80fe07803901c00840380184060018), (60,0x17441fe0f0072038019a09904201c00c2030), (71,0xba255407803901c00840380184060018), (81,0x65d07e03e01e00c805b02a0100070030817804001f), (85,0xcba0fe078039019a09904702040e0061), (91,0x55407f83c01c80cd05d826412208404001c00c205e018008003e01d), (94,0x1974aa80ff07803801a80ba05602a0100070030817804001f), (98,0x32e1740aa80cd05d024410808003701840bc030017808003000e), (104,0xcb85d02aa02e81580a804700bc03000f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x995000cc19dc0033002b000cc20a400330459041d4005600020015825d80056066a00158198800560646001581938005606d2001586cc800560fc60015845a80056104e0015819580056065e00158199800560cbe001586e38005614120015819c8005609f2001580c6800561226001584b8800561306001586df80056146e00158196800560652001582ca800561b66001580c28005602f20015842b80056108a001585ca800561c1e001580538005601d2001580c5800560116001580448005603fa001581b9800560a9a00158408800561672001581b8800561012001580038005602d60015808d800560996001583ae80056068a0015846980056054a0015866d800560c2a0015807182852000f07e30003c2044000f08090003c0b5c000f0b2b0003c044c000f05c50003c20a4000f05bb0003c00ac000f07410003c20ec000f015d0662400160b2a0005800080016116a000586d980016030a000580028001e0e56000785788001e0e42000783e18001e146e000784018001e100a0007865d8001e16b2000783f48001e0f8e0007800380056115e0015801c8005611620015868d8005600f20015868b800561136001584ff800560bda00158729800560e220015836f800560ae60015837c8005610760015842a80056066600158197800560656001581938005608e60015815d80056002a00198236800660a760019871380066099a001984d58006600fa001983ff8006617d6001980c481aa2002b01a7000ac36cc002b0a89000ac2d5c002b07f7000ac290c002b046b000ac17c4002b0601000ac039c087d000780028001e00020007845a8001e15e20007851b8001e0f860007865d8001e0fd2000783e38001e16b2000784028001e0e42000783958001e1b66000780c28001e168e0007858a8001e000e0015844d8005613fe0015800a800660e220019838f800660dbe00198006800660666001984c280066065e0019819580066064e001982398006605320019800c8014e08da0053829d8014e056a005385e88014e087a005382098014e02d6005380cd8014e137e005381f68014e02ce005380ca8014e011e005385478014e00a600ab86da802ae0f2200ab853881e3a011f032b0047c0c9c011f04730047c11ac011f05310047c2c04011f005f022a4014e08da005381958014e064e005382398014e0532005384318014e030a005380bb8014e10aa005382b08014e01f60053802f8014e015e005382468014e098a005381878014e1c4206f8800cc22d400330af1000cc28dc00330cbb000cc1fa4003307c7000cc2d6400330333000cc0cbc0033032b000cc0c9c00330473000cc0a640033089b000cc063c00330805000cc200c00330db3000cc0614003308b7000cc1f8c00330d99000cc17b400330855000cc2594003307e5000cc0b5c00330b39000cc2f840033002b000cc16cc00330b49000cc1bfc00330cc7000cc16c411c50015858a800561b66001585a380056116a0015857880056146e0015865d800560fd2001583e38005616b20015825d80056066a0015819880056065a00158194800560b2a001581918005606e200158193800560656001581978005612e2001584ba8005612e600158055800560666001581c8800560e4e001582428005609220015800a8006606d2001984dc80066010a001985d78006606e60019807d8006614f200198575817b2002b0595000ac0c8c002b0327000ac0cac002b032f000ac0ccc002b0487000ac1214002b04bb000ac0cd4002b089b000ac0d0c002b0973000ac25c4002b0af1000ac0cc4002b032d000ac36cc002b08b7000ac3664002b0053000ac21540bd90007858a8001e10c6000786d98001e168e0007845a8001e15e20007851b8001e0f860007865d8001e0fd2000783e38001e16b2000784028001e0e42000780c28001e0b02000784138001e11c2000784e88001e105a0007808a8001e1b8e000781ea8001e02d600078003800560e220015800680056066600158197800560656001581938005608e60015800a8006608da0019829d800660e0a0019815a82f42002b0711000ac0ccc002b032f000ac0cac002b0327000ac11cc002b016b000ac1604002b07c7000ac200c002b0721000ac2bc4002b0db3000ac0614002b0d99000ac17b4002b0855000ac00540033046b000cc14c4003304c9000cc2b2400330061000cc182c1541001586cc800560fc6001583c0800560fca00158345833f2000f07c70003c12ec000f03350003c0cc4000f032d0003c0ca4000f05950003c36cc000f01850003c0c8c000f03710003c0c9c000f032b0003c0cbc000f03330003c1c9c000f0007000ac1d4c002b0369000ac03e4002b008505d74001e064e000781958001e065e000781998001e0722000783938001e0922000782ca8001e090a000783908001e15e20007825d8001e066a000781988001e065a0007845a8001e1b66000786cc8001e0bda0007842a8001e01160007800c8001e15d6000782fa8001e01f6000782978352a000b05950002c0004000b08b50002c36cc000b01850002c0014000f08310003c2064000f00150003c22bc000f08b10003c346c000f0e530003c023c000f05790003c15d4000f08050003c27fc000f05b90003c2d64000f0d170003c2154000f083b0003c1fa4000f05730003c1be4000f0007006ec06a401bb0a6f006ec2a2401bb0a0b006ec062c01bb00b7006ec11b401bb0b01006ec0174099900b786d9802de10aa00b7825d802de0b2a00b78197802de163200b784c1802de12e200b784ba802de12e600b78199802de0e4e00b7860f802de047e00b783d580952000f00010003c2064000f08050003c22d4000f05b90003c1fa4000f0db30003c2154000f08af0003c20c4000f0d170003c2d64000f05950003c346c000f0e530003c05b4000f01850003c02dc000f00bd0003c0cac000f046d0003c14ec000f0e270003c0c9c000f001d0003c1b0c000f0c7f0003c11cc000f05070003c001c01bb077d006ec00f4074d) (ReplayFast.packedGroup 3 0xdbf0029c22d400a708270029c0c9c00a7032b0029c0cbc00a703330029c197c00a70dc70029c063400a704bb0029c244c00a709830029c153400a703350029c0cc400a7002d0029c0da400a70d990029c282400a703390029c13e400a709750029c0d3c00a70db30029c25c400a709350029c25cc00a70b470029c0cb400a705950029c061400a7018b0029c022c00a700890029c07f400a703730029c0b5c00a700190029c05ac00a701190029c0d1400a700490029c014c00f30551003cc025c00f3009b003cc0d5400f3077b019d4014e1b66005380568014e015e005381ec8014e0806005380638014e007e0608800cc1f8c00330811000cc2ce400330827000cc28dc003308b5000cc2c0c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53800a8014e09760053819a8014e0662005381968014e0652005381b78014e06d2005386cc8014e0fc6005385048014e06720053827c8014e0e4e005384b98014e12ea005384b88014e1306005386df8014e064a005382ca8014e1b66005381b88014e00a600798679801e616ee00798707801e6034a0079807d801e60aae007985e08388200a7) (ReplayFast.packedGroup 1 0x5380028014e0646005381938014e0656005380008014e116a005384138014e065e005381998014e0cbe005386e38014e005a))))
def a11 : List (Nat × Nat) := [(2,0x7803901c00840380184060018), (3,0x1ac0cba0fe07203781a00cc06482f81760b705802b815a0a8048823811803a), (10,0x1744aa80fe07803901c00d406602a01420840380184074019), (12,0x3901a80cc05f02ec16e0ae05602a014009d048823010803a), (41,0xba255407f03c01c80e006a03301580a804201c00c2030), (71,0xcb80ba05b02b81580a801f00c0052008), (91,0x65d2aa03c01c00ba05b02a00e006102f00c004001f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ef007cc15d401f30855007cc02ac01f3032b007cc11b401f30e27007cc0c9c01f3001d007cc0adc01f304cd007cc11c401f30029007cc017401f308ab007cc28ac16b900ef86d9803be168e00ef8002803be000200ef80c2803be01de00f982ba803e614f200f9807c80406065601018236804060a76010181938040608d6010182388040608e6010180408040605360101815a80406160201018047804060a7a0101803f804060b0e04b2807cc000401f30005007cc03bc01f30575007cc29e401f30db3007cc2d1c01f306b9007cc12ec01f30335007cc0cc401f308b5007cc0cbc01f30971007cc25cc01f30913007cc00b401f30333007cc24d401f30265007cc08fc01f3024d007cc098c01f30255007cc197c01f30c77007cc1d9c01f3007d007cc2f1401f30cf3007cc15cc01f301a50710403be1b6600ef85a3803be030a00ef80bb803be10aa00ef8017803be015600ef8195803be08da00ef8713803be0ac200ef8193803be00ba00ef8030803be08e200ef8239803be161600ef841a810f201570db30055c2d1c015700c70055c00b40157008b0132401e600a6007986df801e6104e007980c6801e600020079851b801e6000a007980b8801e6116a007986d9801e60fc6007986cc801e60aea0079837a801e610aa00798055801e60fce007983f4801e611ae00798658801e6132a007982b9801e601ce0079803c803be1b8e00ef8541803be0cbe00ef8330803be066600ef823a803be149a00ef8197803be005200ef8195803be0e6a00ef8193811ca01cf00010073c1fa401cf07e70073c36cc01cf08550073c22dc01cf0b470073c12ec01cf05950073c2c7c01cf0d9f0073c0b5401cf09bd0073c1c6401cf014d0073c052c01cf017d0073c19e401cf043b0073c18d401cf025b0073c096401cf0bf1056e401e61b660079842a801e60fc6007986df801e6168e007980b8801e6030a007981e2801e600f200e781658039e05a200e781678039e065600e780328039e08d600e781558039e0c6a00e785248039e008200e7842d80c4a01570db30055c014c015700010055c3664015705750055c2154015707e30055c36fc01570b470055c209c015700050055c22d4015700ab0073c06a401cf0dc70073c197c01cf03330073c0cbc01cf032b0073c0c9c01cf04710073c18ec01cf046b0073c204401cf07e5045e402ae00a600ab8413802ae000200ab851b802ae000a00ab80558039e01ce00ef83ed8289201cf00010073c001401cf0a370073c209c01cf00530073c02ac01cf01710073c366401cf06f50073c15d401cf0dbf0073c36cc01cf0b470073c165401cf016d0073c039c01df00c70077c0cac01df03270077c33ec01df04730077c03bc01f3033d007cc09f401f30661007cc274401f30861007cc18b401f300af0296403be065600ef86cc803be0aea00ef842a803be02da00ef8193803be19f600ef831d803be08d600ef816b803be0fca00ef8408803be055e00ef8239803be02e200ef837a803be0fc600ef845b803be030a00ef8071803be127200ef8077803e60ae600f9800c803e602d600f9808c803e601f20101823a80406184601018554804060d020101809680406097e0101852d80406060e0438807cc215401f309d1007cc226401f30345007cc21b401f3004905e5403be10aa00ef819b803be030a00ef8149803be170600ef8048803be08ea00ef8611803be155203628073c36cc01cf0d990073c15d401cf08550073c05c401cf06f50073c1f8c01cf08b70073c36fc01cf09d50073c061401cf018b0073c022c01cf00870073c0cf401cf027d0073c091401cf02530073c097401cf065f0073c198401cf09d10073c218401cf02990073c01f401cf02d70073c229401cf0d070073c15cc01cf00a50073c02b401cf00f30073c006401cf0d110073c05ac01cf01190073c0a1401cf03450073c214401cf077b0073c012401cf08870073c0a0c01cf03530073c1e24089500ab86d9802ae1b3200ab82ba802ae10aa00ab80b8802ae0dea00ab86df802ae168e00ab82ca802ae10ae00ab8422802ae0ae600ab8149802ae015600e780048039e018e00e781958039e064e00e782388039e055e00e7831d8039e012200e78073803be067a00ef813e803be0cc200ef85c1803be01520a4c8073c0cac01cf046b0073c0b5c01cf07e50073c204401cf08550073c22dc01cf03370073c061401cf00dd0073c038c01cf04750073c2efc01cf0c230073c2aa406c50091804882b8a01c700a90071c03f401c704050071c102c01c7016f0071c067c15b900dd83f28037613a200dd85c18037616e600dd8054822ca018f04bb0063c260c1c1100098149800261b7e000986d98002603160009804580026010e0009813e80026048a0009812e8002613a20009843080026013a000985c18002616e600098052800260bb20009800481d5a015702930055c36cc015708550055c3664015707e30055c36fc01570b470055c0634015708b50055c0614015700790055c0cac015703270055c11c4015704730055c0abc0157063b0055c11ac015708110055c1f94015702d70055c01f40157027d0055c022c01570cfd0055c0f6c015701670055c044c015705590055c05bc01570457009c401f610c2054c803cc36cc00f30b47003cc12ec00f30983003cc244c00f30e09003cc153400f3008b01294014e1b7e005384138014e031a005380008014e146e005380028014e09760053819a8014e0662005381968014e06520053845a8014e1b66005381918014e064e005381958014e065e005384c18014e1412005384898014e06660053819c8014e0cbe0053827c8014e1b8e005380168014e06d2005383f18014e1b3200538029801e60fd20079844a801e61962007980bc801e61c1e00798045801e603fa007986db801e60a9a03708029c0c8c00a703270029c0cac00a700010029c22d400a708270029c0cbc00a703330029c197c00a70dc70029c00b400a700050029c005400a70053003cc1f6c1449) (ReplayFast.packedGroup 3 0x16b03614040616120101854f804060fb6010182b980406144a0101814980406013a010183f7804060d6a0574807cc0cac01f30327007cc11b401f30185007cc14ec01f30473007cc0ad401f309a9007cc116c01f3046b007cc2f4401f30a790713403be00f200ef8029803be1b7e00ef8413803be000200ef851b803be000a00ef80b8803be116a00ef86d9803be030a00ef8077803e60fd200f9853d803e611ae00f98658803e60aea00f9837a803e6132a00f98055803e602d600f98713803e61b6200f9839b81b0a01df0db30077c2d1c01df018d0077c12ec01df03350077c0cc401df032d0077c000401df08b50077c061401df00ef007cc2c2401f30a9f007cc1f6c01f30573007cc289401f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa370029c001400a708b50029c05b400a70db30029c061400a70b470029c36fc00a70053003cc01e401df00ef0081c06a402070dc70081c197c020703330081c2544020704750081c0cbc020709350081c0cac0207046d0081c0c9c020701010081c03e4020704710081c33ec02070a7b0081c235c020709a10081c05e402070e270081c26540207) (ReplayFast.packedGroup 0 0xa708270029c000400a7))))
def a12 : List (Nat × Nat) := [(4,0x2aa03f81e00cc05d82b415008404001c00c203f010007c03a019), (41,0x15501fc0f007203801a80cc04201c00c2030), (62,0x2000c205e02680b403a019), (72,0x6102b80f807002000f806402800e), (85,0xcba55407f03c01c00d405d02000e006102f00c004001f), (99,0x65d2aa03c01c00d404001c00dc06102f00f804001f), (110,0x55405d82dc15a08404001fc0c204d017808003e01d), (113,0x32e058410007f037017807c03a01b008003e00e), (115,0x7f03c01c80e006482ec15a0a904682200e005e018007c03a019), (124,0x65c2e803501740ac04882100dc04d01800bc052004), (128,0xba00e406a032415a09104701840bc04d01d80bc03200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d0078c021401e30e0b0078c06a401e30d4f03c74014e0976005384b68014e0656005381938014e08e2005381918014e0b2a005384aa8014e090a005383938014e0722005380c88014e120e005386d98014e030a005386398014e0a62005382358014e0abe005386178014e0c8a0053831d8014e00b60053854d8014e0e6a0ad4801bc0004006f08b5001bc36cc006f0185001bc28dc006f0827001bc014c006f08af001bc22c4006f00370078c1f9c01e307e90078c235c01e30cb10078c265401e300750078c1f6401e30a130078c0b5401e30c150078c20ec01e3067f0078c0c2401e3030103d8401d6116200758457801d6104e007581e2801d6180600758165801d6059e0075841d801d610de00758445801d60fc20075833f801d60d0200758327801d602b20075821b801d607d20075847380f72006f0075001bc1654006f0001001bc28dc006f0053001bc346c006f0e53001bc209c006f018d001bc0014006f0171001bc22d4006f0db3001bc00dc01e30b090078c2a7c01e307db0078c03c40207032b0081c11b402070e270081c36c4020703270081c239c020703230081c15d4020705730081c21540207061f0081c04040207009f013d403c60b2a00f18729803c6097600f184c1803c6122600f180788040e0aea010382b98040e016e010383ff8031a01e3032f0078c0ccc01e307270078c0e4401e304bb0078c25cc01e309710078c36cc01e30b190078c0cd401e303310078c0cb401e303290078c0c9401e305950078c061401e303230078c0dbc01e303270078c0da401e30c1f0078c13bc01e300c70078c062c01e307ff0078c2be401e303730078c016c01e300590078c017c01e304a50078c14240d6500c781978031e066600c7832f8031e097600c785048031e067200c782ca8031e117600c786438031e17e205f0801bc01d4006f0595001bc0004006f0a37001bc014c006f0d1b001bc394c006f0827001bc0634006f0005001bc05c4006f08b5001bc36cc006f0185001bc26bc006f00370063c0cac018f046d0063c389c018f03270063c0c8c018f04710063c11cc018f05750063c1bd4018f02af0063c0a64018f02b50063c2154018f035f0063c3504018f03170063c15cc018f08470063c215c018f036d0063c0ddc018f03190063c02f4018f0a610063c21d4018f08730063c286c018f00c70078c11ac01e3066705aa4031e0d8200c784588031e102200c783ff8031e131e00c784e98031e06f600c786438031e085e00c783718031e0be200c781bf8031e059200c7830e8031e118e00c781b38031e08ea00c781b58031e072200c7839381262017b032b005ec0c9c017b0323005ec15d4017b0855005ec11cc017b0e27005ec11b4017b0185005ec015c017b0561005ec20d4017b005d0585400de0b2a00378729800de097600378489800de006e00bd82ba802f60dea00bd805e8031e016e00c780d4829ba006f032f001bc0ccc006f065f001bc12ec006f0a09001bc0ce4006f0db3001bc2c64006f0335001bc0cc4006f032d001bc0ca4006f0323001bc0dbc006f0371001bc168c006f0327001bc0da4006f09b9001bc0ad4006f0047001bc0dcc006f03bf001bc29bc006f00f1001b401d600a600758458801d6115e00758413801d600020075851b801d6116a007583f1801d60ff20075803a8031e0fce00c783f48031e11ae00c7845f8031e132a00c7803c8031e142600c7816a8031e182a00c7841d8031e0cfe00c780988031e060207b0803cc299c00f308af003cc1b8c00f303c5003cc300c00f302d1003cc228c00f3083b003cc21bc0cfd00758029801d6116200758533801d60ff200758544801d60b2a00758000801d6146e0075868d801d61ca6007580d3801d6104e0075835c801d6000a007580b8801d6116a007586d9801d6030a0075803c801d60aea0075837a801d610aa00758063801d6153e007583ed801d60ae600758512801d605260075842f801d61992007585c2801d6132a007580b5801d6020600758195801d6064e00758298801d608d600758238801d60556007582c6801d60f0e00758333801d60c6a00758013801d6008a0075803a80416012201058439804160e26010584988041609a6054a8081c2a24020701a90081c1fe4020704bb0081c0cbc020709830081c0ccc0207042b0081c321c0cbd00c786d98031e000200c7851b8031e00a600c7868d8031e116a00c780028031e104e00c782ca8031e1ca600c7803c8031e0aea00c7842a8031e02e200c7837a8031e030a00c780638040e0656010381938040e08e2010382398040e01de010382988040e08d6010382c68040e0f0e010380138040e008a0103802e8040e076e0103802481aca01df09af0077c2a2401df07f70077c22c401df0a670077c10bc01df07f90077c1f8c01df08b70077c0b5c01df08a10077c10c401df08570077c006401df07710077c046401df012f0077c1a0401df00650077c281c087100c780008031e146e00c7868d8031e02e200c7837a8031e0aea00c785448031e0fee00c780d48031e116200c785338031e0ff200c7845b8031e0b2a00c787298031e104e00c780c68031e097600c786d98031e030a00c781978031e163200c784c18031e141200c784898031e16e200c78063803be066600ef819c803be01d200ef8079803be010e00ef832f803be0e4e00ef8275803be0be200ef801b803be049600ef8143803be059200ef83c6803be056600ef804a803be102200ef816b803be0c2a00ef842b803be003200ef826e803be033e00ef8162803be147a00ef852b80d6a00f30a89003cc1fdc00f308b1003cc299c00f307f9003cc063400f30171003cc12ec00f30335003cc0cc400f3032d003cc0ca400f30db3003cc0c8c00f3036f003cc0c9c00f3032b003cc2c6400f30983003cc25c400f30a09003cc244c00f30935003cc0ce400f304eb003cc17c400f30be3003cc187400f30371003cc2a7c00f307db003cc07f400f30a25003cc18ec00f3085f003cc332406e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10b80458042e0c76010b85b58042e08d6010b80548042e1022010b83f28042e1a1a07628029c12ec00a7096d0029c0cac00a703270029c0c8c00a709550029c0e4400a7048f0029c1c9c00a7065f0029c064400a705950029c36cc00a70aaf0029c014c021707e70085c1fa4021701050085c1fbc021701030085c11b4021700850085c382c021701a90085c1e440217084903eb4041602e2010582ba804160dea00f08081c1fbc020707ed0462403c6126a00f181c8803c6011600f185b5803c600ba00f184f9803c60d7600f1802580eca00a70aaf0029c36cc00a709350029c255400a703910029c123c00a707270029c197c00a704bb0029c25b400a701910029c125c00a709af0029c014c01e3) (ReplayFast.packedGroup 2 0x10784aa8041e0722010782478041e0e4e0107832f8041e0322010786d98041e010a010785238041e1c160107808380332021703270085c11c4021703230085c241c021701850085c042c02370575008dc1fbc02370af5008dc1fb40237055f008dc2fdc0237080f008dc06a40ec5010b849a8042e120e))))
def a13 : List (Nat × Nat) := [(27,0xaa80f007203801a80cc04201c00c2030), (41,0x15501fc0f006a82b012208e03f81c00dc06403080c0032004), (58,0x3fc1c80e006a03401980b005702b015209c0470234110084), (60,0xff07803901bc0d006603241760ac04e023811a084), (94,0x32e15501740ac04f02100dc06101800bc052019), (99,0xcba0ff07803901c00d405f01c003a019), (119,0x7f83901a80cc05d82dc15c0ac0540260122084), (120,0x1d00e046af2aa01fc0dc06402a00c005e02d010007c032004), (129,0x5d82a413e091), (130,0x3a01c08d5e5d02aa02780fe06e03201840a803001780b4032004), (131,0xaa80fe07803540fe07003201840a003b018008003a004), (133,0x3b59c08d5e6342aa03f81980c805e02ec1600a804881fc0dc06102a014006002f0100074032004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10580bd8041600a60105819380416064601058238804160ae6010582ba80416055e010581498041610aa0105831d8041614920105809c8041603160105843480416185a01058082804b608da012d835a804b6099a012d804f804b6004e012d82fe809ca020b03350082c260c020b09710082c25d4020b03430082c024c186d005383ed8014e09760053819a8014e0662005381958014e06d2005381978014e005a005381998014e03520053832f8014e185a0790800dc226c00370dc3000dc36cc00370b47000dc05c400370185000dc13fc0037067f000dc065c00370053000dc15cc00370575000dc21540037001b0082c0cac020b03270082c11c4020b02af0082c18ec020b0a490082c2044020b07e50082c0b5c0cc9001b825d8006e1b66001b84b88006e1412001b850f8006e074e001b819c8006e009e001b800d80416117204f88029c12ec00a703350029c0cc400a7032d0029c0ca400a70db30029c061400a703230029c0dbc00a703270029c2b0c00a7032b0029c129400a709710029c0d0c00a70a1f0029c24d400a703a70029c024c00a7004f0029c14540805004d86d980136168e004d800080136006e004d840c801361062004d844d80136000a004d825d80136009a0053802980416020a012d8195804b608da012d8193804b608e2012d8239804b6017a012d853c804b60c96012d8235804b60ae6012d8040832da020b00050082c00dc020b089b0082c0004020b08310082c2064020b004d0082c014c020b09af0082c36cc020b0b470082c125c020b04bb0082c0cd4020b05950082c0cbc020b09710082c25d4020b09730082c2824020b03430082c0ccc020b09350082c0ce4020b07270082c1214020b04f90082c04a4020b023f0082c0934020b06450082c0414025b0a79012a404a6065e01298199804a60e4e0129832f804a607220129825d804a612e6012984b8804a61b66012985a3804a6006e01298418804a6000a012980b8804a600020129845a804a6005a0129808d804a60352012983c8804a60f1e012982ba804a610920129841e804a61b5601298185804a614f201298218804a60d0e02ea8029c36cc00a70b470029c12ec00a703350029c0cc400a7032d0029c0ca400a703230029c0dbc00a703710029c0c9c00a702af0029c0cac00a703690029c0cbc00a709830029c25c400a70a090029c0d0c00a7002d0029c26e400a703330029c24d400a703390029c024c00a700030029c0dcc00a7065f0029c1c9c00a704f90029c25ac00a707910029c1e3c00a702870029c021400a7035b0029c053c00a7063d0029c0664138d004d86e1801361b66004d85a380136030a004d845b801360fc6004d86cc80136009a005382ba8014e10aa00538029804a6065601298193804a608e20129831d804a608d601298408804a60fca0129816b804a616720129865a804a60056012982d9804a6198e012980a0804a6060a04388029c36cc00a705750029c215400a701710029c1bd400a70b470029c12ec00a703350029c0cc400a7032d0029c165400a7032f0029c25c400a709750029c25cc00a70a090029c0ccc00a703390029c1c9c00a704f90029c041400a7008b0029c11cc00a702370029c2e8400a7005d05b5401360fc6004d86d980136168e004d824b801360976004d819a801360662004d8196801360652004d82ca80136030a004d81918013606de004d81b880136064e004d819580136065e004d84c18013612e2004d84b9801361412004d81a1801360666004d849a801360672004d8049801360006004d839380136090a004d827c8013612d6004d8143801360c8a004d870b8013606b6004d8408801360fca004d859c80136196a004d817e8013605fe0b4e801bc0014006f0171001bc12ec006f0001001bc22d4006f0db3001bc00dc009b01910026c2554009b081b0026c2094009b08230026c2084009b081f0026c25b4009b03910026c197c009b07270026c28d4009b0ac50026c2944009b032b0026c0d5c009b03270026c2324009b03230026c013400a700530094c1f6402530b090094c1f6c02530a3b0094c15cc025301270094c06940253010d0094c3344025309990094c042c02530ccb0094c27240d0d010d825d8043612da010d819580436064e010d84aa804360cbe010d8238804361a0a010d808680cfa024f01a70093c290c024f0abf0093c26ec024f0db10093c1fbc024f07fd0407404360526010d84aa804360b2a010d80c880436120e010d804f804360cc6010d80868049e0592012782a88049e124e0a9a8029c069c00a704bb0029c25b400a7032b0029c0c9c00a703230029c255400a707270029c36cc00a703910029c0d5c00a708c90029c197c00a705950029c064400a709070029c05c400a708b50029c2abc00a701070029c014c024f07e90093c042c024f046d0093c046c024f05750093c1fbc024f07f50093c1ff4024f03cb0093c22fc024f080f0093c05cc024f05c10093c15cc024f01a90093c0a4c0eb1011b80418046e15f2011b802e82c2a021707e90085c069402170db30085c24d4021703910085c123c0217065f0085c1654021709070085c05c4021707e30085c1fe4021701030085c28a4021708bf0085c15d4021706f50085c0cfc021704610085c1e3402170bb30085c02a416d50053825d8014e12da005381958014e064e005384aa8014e0cbe005382388014e1a0a0053802980cfa020f081f0083c290c020f033b0083c212416790053814c8014e12aa005382ca8014e0322005384838014e021a005384cd8014e0f160a9a8026c12ec009b096d0026c0cac009b03270026c0c8c009b08210026c2944009b0ac50026c28d4009b09550026c1c9c009b065f0026c208c009b081b0026c0644009b05950026c36cc009b0a410026c014c009b07d90026c2c24009b07db0026c28ec009b05730026c041c009b046d0026c042c009b0e050026c0b54009b01030026c2c7c009b004d008dc15d40237046b008dc03dc023703c1008dc18cc0199) (ReplayFast.packedGroup 4 0x74c1f8c01d308190074c20c401d30a7b0074c12ec01d303350074c0cc401d3032d0074c0ca401d303250074c05c401d3092b0074c166c01d307e90074c226c01d30dc30074c36cc01d30b470074c165401d308b50074c0c8c01d303710074c0c9c01d3032b0074c0cbc01d309830074c25c401d309750074c25cc01d30a090074c0d0c01d303330074c0ce401d3065f0074c1c9c01d304f90074c03c401d304ef0074c168401d302bb0074c03a4020b02230082c0224020b0e0f0082c06a4020b07910082c1e3c020b04450082c3674020b0155033e403a6065e00e98199803a60cbe00e98049803a6097600e984b8803a6130600e983f1803a60fce00e982ca803a6119a00e983f2803a605ae00e9845e803a61a1a00e98586803a6014e00e98052803a601d20105802680416046a01058469804160a660105804f804160c260105833f804160ca2010580b980416068a0105809980192009b08cd0026c0acc009b07730026c2b7c009b016f0026c067c026d001b801b8006e1136001b86e18006e1b66001b85a38006e0002001b840c8006e1062001b80028006e02e2001b825d8006e0b2a001b845a8006e030a001b80268006e0fb2001b85848006e0fb6001b80908006e15ca001b85128006e07b6001b83f78006e02ce001b83698006e0776001b834e8006e02ca001b81658006e0036010582d38041605b20105816f8041605ce))
def a14 : List (Nat × Nat) := [(13,0xaa80fe07803901c00a804201c00c2030), (27,0x55407803901c00cc04201c00c2030), (38,0x5e02300be05c02dc16408003c81840bc0500248080032014), (41,0x31a95501fc0f407803341740ad04881c00c2030), (116,0x1744aa80fe078039019a0bb05602a41220840380184060019), (131,0x1dac1e00e406a82b00fc07c), (133,0x1abcba055407f83c01760a904881f40e006102a0140032004), (134,0x3fc1e00d505401f40e0061028008003a019), (141,0x740376955010806e0320184076030017807c032004), (147,0x1daccb80ff07a03701780b004e026012207c), (148,0xcba5d02aa03f81e00e407002e81480840380184076030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x971005ac2c64016b0727005ac046c016b0037005ac226c016b0343005ac0cb4016b0329005ac0dbc016b0001005ac2064016b0831005ac006c016b0d1b005ac063c016b0171005ac0c94016b0185005ac1f6c016b0ae5005ac2db4016b04ef005ac0eec016b00c7005ac17f4016b0165005ac062c016b005905ae402ae0c1a0e4e8022c1654008b00010022c00dc008b08190022c20c4008b001b0022c346c008b0e530022c22c4008b08af0022c226c008b00050022c05c4008b04bb0022c0cd4008b03310022c0cb4008b03290022c0c94008b08b50022c05b4008b0db30022c2a24008b07f90022c299c008b01a90022c1fdc008b00450055c24ac0157059b0055c02ac016b032b005ac0c9c016b0323005ac15d4016b0573005ac2154016b0293005ac02b4016b046b005ac1634016b05ad005ac009c016b07130138402b60fd200ad83f3802b6106200ad8544802b60fee00ad83fc802b60fc600ad845b802b6103200ad844d802b6116a00ad8466802b605ae00ad85b3802b6144e00ad833f802b6079200ad80ad802b60e8209cc8055c12ec015703350055c0cc40157032d0055c0ca4015703250055c05c40157059b0055c0004015707e90055c165401570e530055c36cc0157032f0055c260c015709710055c25d401570a090055c0d0c015700c70055c2c34015703330055c024c0157020d0055c07f40157020f0055c02a4015707270055c0acc015702c90055c13740157063f0055c0a1c015701990055c02d4015702050055c23e406b5004580b8801161b66004580c28011600a6004582ba801160dea0045842a80116014e0045805180116065600458193801160a62004582358011608e200458155801160f0e004582c6801160c760045826f80116008a00ab843a802ae10e600ab8049802ae1262050e8053c2044014f02d705f04014e09760053819a8014e0662005381968014e0652005381918014e06de005381938014e0656005384c18014e1412005381a18014e0672005382758014e0be2005383318014e0f16005380178014e053207cc800dc000400370037000dc206400370831000dc226c00370005000dc05c4003704bb000dc0cd400370331000dc0cb400370329000dc0c94003708b5000dc36cc00370b47000dc370c0037001b0029c1f9c00a707e90029c24ac00a70a7b0029c166c00a700a70029c1f6400a701210029c1a2400a704fd0029c0b5400a703db0029c0e3c00a701810029c181c00a7094f0029c239400a7083b0029c17ec00a7059f0029c014c015703270055c0c8c015705730055c15d4015708550055c02ac015b046d0056c389c015b04cd0056c017407f500ab8000802ae006e00ab840c802ae106200ab800d802ae14f600ab8053802ae0fd200ab816a802ae116a00ab8090802ae07b600ab8472802ae0bf600ab844d802ae000a00ab80b8802ae0fce00ab83ec802ae0d1200ab81c7802ae09fa00ab8303802ae129e00ab841d802ae0b3e00ab8029802ae064e00ab8191802ae0aea00ab82eb802ae097600ab819a802ae066200ab8196802ae065200ab8192802ae125600ab82cd802ae1b8600ab8504802ae025200ab8055802b6067200ad82a78099200a707e70029c0b5400a707e90029c1f6400a706890029c19a400a705d70029c20c400a704bb0029c0cd400a703310029c0cac00a703690029c014c015b002d0056c10bc015b01a90056c052407d500a780008029e006e00a7840c8029e106200a7800d8029e14f600a7825d8029e066a00a781988029e065a00a781948029e064a00a780028029e02e200a784958029e0b3600a7844d8029e1b8600a786d98029e168e00a780c28029e014e00ad8056803a60ae600e982ba803a610aa00e980748041608da01058713804160ac20105802e8133201d30db30074c2d1c01d304bb0074c165401d3032f0074c25c401d309750074c25cc01d30a090074c0ccc01d303390074c0e4401d307270074c13e401d3011b0074c03c4049900ad840c802b6116a00ad83f4802b60b6a00ad8418802b614f600ad8495802b60fce00ad86d9802b6168e00ad825d802b6066a00ad8198802b6065a00ad8194802b6064a00ad82ca802b6064600ad81b8802b6064e00ad8195802b606d200ad8197802b612e200ad84ba802b612e600ad8504802b6005a00ad8023802b6066600ad81a7802b6067200ad80d4802b6072200ad832f802b60e4e00ad827c802b61a1a00ad83c8802b60f1e00ad808d802b6010a00ad8433802b6061600ad86ce802b609de00ad846f802b60cfa00ad83a5802b602a603548053c0004014f00370053c2064014f08310053c006c014f0a7b0053c12ec014f03350053c0cc4014f032d0053c0ca4014f03250053c0014014f01710053c24ac014f059b0053c1f9c014f089b0053c370c014f0db30053c2d1c014f01850053c03a4014f05730053c15d4014f02930053c2154014f01050053c0cac014f03270053c11cc014f00a70056c11ac015b02ab0056c1e1c015b06350056c1634015b05ad0056c2924015b00410056c0174015b02750056c216c015b03a70056c012413e500a786d98029e10aa00a783f18029e0fce00a786e18029e168e00a782ca8029e119a00a783f28029e05ae00a7845e8029e035200a78053802b612a200ad841b802b6110600ad813a802b6184600ad8096802b602fa00ad80b7804e2014f02d70053c1f94014f08cd0053c0a4c014f0dc30053c36cc014f0b470053c1edc014f012d0053c09d4014f08650053c024c014f08a70053c122c014f00a70056c0294015b00ad0097c0a84025f05d50097c1d6c074d012d8466804b610aa012d8045804b60a4e012d8202804b602fa012d807b804b6169e012d80cf8102a020b0db30082c2154020b0dc30082c2d1c020b04bb0082c0cd4020b05950082c0cbc020b09710082c25d4020b09730082c2824020b03430082c0ccc020b03390082c16b4020b065f0082c1c9c020b04f90082c03c4020b008b0082c092c020b0d3b0082c1f941a19) (ReplayFast.packedGroup 3 0x5f10055c046c01570663011f4014e008a005382ca8014e00020053801b8014e1032005384188014e00360053868d8014e1ca6005384588014e1136005380028014e09760053819a8014e0662005381968014e0652005380b68014e1b66005381918014e06de005381938014e0656005381b48014e065e0053858c8014e12e2005384b98014e0686005381998014e126a005380018014e07220053832f8014e0e4e0053808d8014e016a005381b88014e0c1a005380558014e0446005380bc8014e14de005384e98014e131e005380d48014a016b0db3005ac0014016b04bb005ac0cd4016b0331005ac0114016b0323005ac0c9c016b0369005ac0cac016b032f005ac0ccc016b0391005ac25cc016b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8310055c006c01570d1b0055c0014015701710055c014c015706f50055c15d4015700450055c165401570e530055c22c40157089b0055c12ec015703350055c36cc0157032f0055c2c64015709830055c25c4015709730055c2824015703430055c02dc015703330055c0ce4015707ff0055c274c015703910055c197c015707270055c321c0157) (ReplayFast.packedGroup 0 0x55c0004015700370055c20640157))))
def a15 : List (Nat × Nat) := [(13,0x55407f03c01c80e004201c00c2030), (34,0x55407803901c00bb04201c00c2030), (41,0xba255407803901c00a804201c00c2030), (83,0xee07203781a80d006402f81760b705702a011c084), (85,0xcba55407803901c00a804201c00c2030), (86,0xff078039019a0bb05b82a4122084), (150,0x2ec16e08003f81b80bc030017808003e016)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72f0029c0c8c00a708b90029c1b6400a70c13029d40116162a004586d98011615e20045851b8011614f6004582f68011601160045845a801160fd200458658801160bd6004584e58011602f2004583f3801160e420045825d80116066a0045819880116065a0045819480116065e004584c180116008a005381998014e104e005383888014e0646005381938014e06d20053800e8014e148e0053845c8014e0676005380238014e0bae0370800fc0014003f001b000fc0004003f08b5000fc2bc4003f0011000fc1fa4003f0cb1000fc17ac003f0293000fc2c54003f0db3000fc28dc003f0a7b000fc17b4003f008b000fc2154003f09cb000fc05e4003f07e7000fc218c003f0b47000fc1c84003f08b7000fc007c00a7032b0029c0c9c00a703230029c1c4400a70053002dc1b7c00b705ad002dc11ac00b707e5002dc343400b700e304534014e0002005380c68014e1b8e0053808b8014e123a005384ca8014e00fa00538073811ca003f0b15000fc36cc003f008b000fc2154003f0863000fc1c84003f0af1000fc12ec003f0335000fc22d4003f0045000fc00dc003f05ad01a1400461b66001185a38004615e2001180b8800460f8e001180088007e00a6001f81958007e064e001f81918007e0e3e001f800f8016e1612005b837a8016e0b82005b807c8016e0c960580800fc014c003f032b000fc0c9c003f0323000fc1c44003f0985000fc36cc003f0b15000fc1f1c003f0011000fc11b4003f0085000fc0abc003f0863000fc2d1c003f0721000fc2bc4003f08b5000fc0614003f001f002dc15d400b70a79002dc14c400b7046b002dc2fdc00b70699002dc016c015708270055c1b7c015700030055c229c0157008f0055c06a401570ded03c84016e10c6005b834c8016e107a005b814d8016e1b8e005b87088016e1a96005b80768117a003f0053000fc0cac003f0327000fc0c8c003f0715000fc1a0c003f034b000fc1c44003f0953000fc1c74003f06bd000fc1c7c003f0db3000fc2c54003f07c7000fc0044003f046d000fc0214003f02af000fc218c003f0b47000fc2bc4003f0855000fc0164003f06df000fc024c003f0003000fc1b84003f06c7000fc16dc003f0493000fc0c84003f001f002dc15c400b70297045c401660656005981938016606460059823680166116a005980c680166123a00598080803e200a707c70029c004400a70db30029c2d1c00a70af10029c12ec00a703350029c0cc400a7032d0029c0ca400a703250029c165400a7032f0029c0ccc00a703910029c1c9c00a704870029c1c4400a704910029c16dc00a703230029c0c8400a703270029c0da400a70053002cc2c2400b3002f002cc0dc400b3056d002cc26e400b30a7901b94014e1b660053858a8014e09760053819a8014e0662005383e38014e0022005381978014e0666005383888014e0646005381938014e06d2005380428014e0b2a005382438014e0b6e005381908014e0e4e005381c88014e0922005384c18014e10c6005385a38014e0e42005385788014e065a005381948014e064a0053845a8014e030a0053868c8014e0bea0053841e8014e008a005381a18014e0126005380018014e12d60053850f8014e00a6005982b68016614f2005981b980166094a0059828a8159200a708550029c1b1c00a70a150029c007c0f590045825d80116130600458431801161b8e0e0c8008c2c54002308630008c36cc00230b470008c1c8400230af10008c22dc00230d990008c17b4002308550008c00bc0023008b0008c18ec002300370008c0cac002303270008c11ac002303230008c2044002307e50008c1c54002307110008c1c7c002306bd0008c1c7400230d0d0008c1a0c002309530008c26140023012d0008c038c0023034b0008c0a3c002300110022c229c008b05510022c124c008b0097048e400de162a003786d9800de15e2003786cc800de0bda00378045800de0fc600378431800de0e420037825d800de066a00378198800de065a00378197800de130600378707800de0666003783c7800de0e220037841e800de064600378686800de0fca0372800dc001400370171000dc12ec00370335000dc0cc40037032d000dc0ca400370325000dc165400370001000dc36cc00370037000dc226c00370831000dc20640037001b0022c346c008b0e530022c011400a70053002cc1fa400b3092b002cc166c00b30059002dc0cac00b7046d002dc389c00b70db1002dc0c9c00b708e7002dc0c8c00b70575002dc15cc00b70855002dc187c00b704cd002dc027c00b7005d002dc13ac1b750059825d80166066a0059819880166065a0059819480166064a005980b8801660b36005982ca801661ca6005986d98016612e2005981a180166126a0059802c8016e06d2005b81038016e045a005b81498016e018e005b82d68016e0ffe046a802cc0cbc00b30333002cc1c9c00b30391002cc36cc00b304bb002cc25c400b30935002cc25cc00b30983002cc2c6400b30335002cc0cc400b3032d002cc0ca400b30325002cc05c400b3059b002cc165400b30e53002cc307c00b304ef002cc168400b300c7002cc062c00b307ff002cc1a5c00b30223002cc016c00b300590055c17e401570427050a4014e008a005382ca8014e00020053801b8014e1032005384188014e00360053868d8014e1ca6005384588014e115e0053844d8014e0d72005380028014e02e20053845a8014e1b6600538029802ae0ae200ab82ba802ae0dea00ab8055802d608da00b5805a802de0fb600b78090802de15ca00b781ed802de075a00b786a1802de077600b785cd802de0ffe00b7856d802de059a083a805ac0cac016b0327005ac11c4016b0819005ac20c4016b0d1b005ac389c016b046d005ac15d4016b0855005ac22c4016b08af005ac226c016b0171005ac22d4016b0185005ac11cc016b0d41005ac15cc016b0857005ac047c016b09bf005ac059c016b03bb005ac023c016b095f005ac0b34016b07ff005ac2b6c1075) (ReplayFast.packedGroup 3 0x42d0022c1064008b019f0022c02a4008b00f30022c0f9c008b058d0022c068c008b015b0022c11ac008b07390022c19fc008b02d70022c17ac008b0b4d0022c114c008b0ae50022c2d9c01dd001f80008007e15e2001f868d8007e0bda001f80178007e0b2a001f87298007e02e2001f825d8007e066a001f81988007e065a001f81948007e065e001f80638007e0666001f82f58007e0e22001f845f8007e15ca001f869580dba002300010008c006c00230af10008c28dc002300050008c22d400230db30008c061400230b150008c0044003f07e9000fc29ec003f09cb000fc32c4003f05ed000fc05e4003f05eb000fc007c008b0d2f0022c011400a7032b0029c11b400a703270029c007400a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10022c2bc4008b0a370022c346c008b05ed0022c00bc008b0db30022c2154008b05950022c394c008b08b10022c22bc008b01a70022c1c84008b01710022c22d4008b01850022c2a24008b07f90022c06a4008b07f70022c290c008b05f50022c0acc008b00950022c0b24008b001f0022c0cac008b03270022c0c8c008b07110022c2614008b) (ReplayFast.packedGroup 0 0x8b))))
def a16 : List (Nat × Nat) := [(8,0x7f03c01c80e004201c00c2030), (13,0x2aa03c01c80e004201c00c2030), (15,0x1974aaa0ff07803901c00d005f01c00c2019), (27,0x32e95541fc0f007202ec122084038018406c020), (34,0xaaa0ff07803901c00bb04201c00c2019), (44,0x6ae32e03901a80c905d024410806e030817806002f014806401c004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb581cb802d613ea00b5855a802d6125e00b585de802d6187609108055c204c015708150055c215401570e1b0055c0cb4015708cd0055c1f94015702d70055c04b401570af30055c05bc015700fb0055c04dc0157019f041c4027e1026009f840a8027e10aa009f845a8027e065e009f81998027e0722009f851b8027e0126009f869f8027e1c36009f81968027e092e009f80c68027e013e00ab81b9802ae162200ab802e802ae01f600ab806c802ae015e00ab85e4802ae072e00ab84fa802ae156a00ab8497802ae119e00ab85de82442013f0a37004fc22d4013f0115004fc2654013f089b004fc2d64013f0803004fc1f8c013f08b7004fc0614013f08cd004fc1f94013f0b39004fc04b4013f068b004fc05bc013f03c5004fc300c013f0ac3004fc00ac013f04b5041d4006e0af2001b84018006e1a7e001b86d98006e10aa001b86cc8006e0fc6001b80b68006e0036009f83e98027e00b2005a8049c06a401270df50049c365401270d590049c369c104d005b819e8016e0906005b81d88016e12e6005b84b88016e102a005b86d98016e1026005b80028016e171e005b845e8016e01b2005b80c58147a00b30db3002cc215400b3032f002cc0ccc00b30815002cc204c00b30109002cc003400b30b79002cc03ec00b300d9002cc02bc00b30aad002cc233c00b30c3b0489401161b66004580018011610260045800080116008a005980bc8016616120059802c8016e06de005b82338016e0652005b81968016e0662005b819a8016e0762005b86d48016e0906005b86788016e0116033c802cc0c8c00b30d3f002cc36cc00b30855002cc000400b30a37002cc1f8c00b30003002cc204c00b308b5002cc016400b70827002dc063c00b70053002dc0cf400b70483002dc0ec400b70335002dc25c400b70913002dc0cc400b700bb002dc0cb400b70329002dc0dc400b7005b0049c03540127005f0049c2274012704c90049c147c012701a90049c0dcc0127018b04524016e0652005b81b88016e0fc6005b845b8016e030a005b838b8016e0c02005b84088016e0fca005b816b8016e1672005b865a8016e0056005b82d98016e198e005b80a08016e060a04388029c0c8c00a708550029c205400a708130029c042400a7008b0029c014c00b70e1b002dc02ec00b7032d002dc0ff400b700d905d04016606460059869f801661b660059842a80166065e0059819980166072200598247801660fc60059845b80166102a0059840980166031a005986fa8016600a60059819e80166090600598324801660762005986b080166066a005984b98016612260059806a8016601ae0059806c8016601ea00598198801660992005981968016606e600598194801660fca0059816b80166114a005981b8801660b4600598676801661a22005980d082c5a00a703230029c215400a708130029c022c00a70e1b0029c0cb400a703290029c2e8400a703710029c036400a70b3f0029c233c122500458191801161a7e00458000801161b320045800180116102a004586d98011610260045845a80116008a005384138014e031e0053800d8014e06de005381948014e065a005381988014e1316005387328014e127a0053819a8014e0762005386d48014e1c96005382418014e127e005380578014e17fe033c800dc36cc00370855000dc0cbc00370333000dc0e44003707e3000dc204c0037001b0029c06a400a7000f0029c042400a70d590029c0cd400a709710029c25d400a7033d0029c20f400a703310029c120c00a708bd0029c0cb400a707ab0029c1f9406e500458191801161a7e00458197801160666004581c880116102a00458000801161bea0045800d8011606de0045819480116065a00458198801161cca0045819a801161d06004581d8801161a960482800dc34fc00370db3000dc21540037032f000dc0ccc003707e3000dc205400370813000dc00440037001b0022c007c008b033d0022c120c008b06490022c0ec4008b0d610022c034c008b00df0022c1014008b0b2905d84007e10aa001f835c8007e092e001f840a8007e1026001f870d8007e09c6001f81968007e1742001f81b98007e00ba001f807d8007e01b2001f80578007e13ea001f85e48007e072e001f82048007e125e001f85de8007e0c520388800dc36cc0037018b000dc022c00370c75000dc001400370803045e400461b660011842a800460fc60011840a80046102600118466800461022001183f28004605ae0011845e80046000a00118045800461c360011809680046065a001180b78004615e60011809b8004601f6001180cf820e2000b032f0002c0ccc000b08150002c36cc000b08130002c0cf4000b04830002c1924000b03b10002c3584000b00e1069a4000e00020003845a8000e02da000386d98000e0b2a000380028000e02e20003800d8000e15e2000383908000e146e000380088000e1a36000382f68000e1ca60003842a8000e008a0003800f8000e0656000382368000e1c4e000381938000e00060053863e8014e1962005382f58014e1b220053830f8014e0ffe0053804f8321a0007032b0001c0c9c000703230001c1c54000706830001c0d2c000707110001c254c0007071d0001c1af40007071f0001c11b40007002f0001c36cc000708550001c2bc4000702af0001c014c000706df0001c024c00070003002cc1b8400b306c7002cc16dc00b30493002cc0c8400b30909002cc15c400b3005d05b44014e11d6005381958014e064e005381918014e08da0053845a8014e030a005380c68014e00b20053848e8014e10ea005384398014e0202005381d98014e08e60053829d8014e0cea0053815a8014e070e0053822d8014e00c20b68800fc36cc003f0001000fc2bc4003f0d1b000fc17b4003f0855000fc1654003f0e53000fc12ec003f0335000fc0cc4003f032d000fc0cbc003f0b19000fc007c00a703330029c1fec00a707ff0029c1c4400a70d2f0029c0c8c00a705eb0029c0dcc00a709a10029c18ec0f8d) (ReplayFast.packedGroup 3 0x1000dc22d400370003000dc0cbc00370333000dc0e4400370a37000dc011400370579000dc024c00370b59000dc32ec00370803000dc34fc00370db3000dc2154003707e3000dc205400370813000dc006c013f009f005ac0cf4016b0239005ac120c016b03b1005ac25c4016b0973005ac2e3c016b00d9005ac0384016b06cd005ac34d4016b018b045e4027e08e2009f845a8027e065e009f81998027e0722009f851b8027e0af2009f80498027e16b2009f84018027e1a7e009f842a8027e092e009f840a8027e1026009f80068027e1c36009f81968027e0652009f82328027e013e00b58413802d6031e00b58055802d606e600b58588802d600ba00b5807d802d601b200b58057802d61792))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b840a8006e1b66001b84098006e116a001b869f8006e008a001b82bc8006e100a001b85ac8006e0126001b800d8027e0f02009f837c8027e150e009f81698027e1b4a009f86d18027e0882009f819a8027e08e6009f837d8027e0662009f84ca8027e065a009f808f8027e0652009f81b98027e104e009f81a68027e08ca009f868a839020037) (ReplayFast.packedGroup 0 0x6e0002001b86cc8006e146e001b81978006e0666001b81c88006e0006))))
def a17 : List (Nat × Nat) := [(1,0x3c01c80e004201c00c2030), (2,0x32e84041fc0f004001f80e206102f00c0052020), (8,0x32e97e41fc0f006a02ec16e09104001c40c205e01800a404001f), (13,0xcba55407f03c01c80e006a02ec15008403080c003e018), (15,0xcba5f92aa03801a80bb05b02000fe071030817807c03001780a404001f), (41,0x65d2e883501760ac03f81c40c205e01800bc05201f), (44,0x65d2e815501fc0f0070035010807f038818406002d014808003e018), (45,0x65d2aa03f81e00bc05c024410007e03881840bc03001680a404000e), (73,0x1bb41fc0e407003501a00990470210102071), (85,0x17e41a80bb05c02dc10007f03881840bc03e01800bc04001f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab8045802ae021200ab8408802aa003f0109000fc2054003f0855000fc022c003f04e3000fc05c4003f0813000fc18dc003f004b000fc007c016b0323005ac02d4016f0473005bc2b94016f0573005bc2c9c016f0dd1005bc02a4016f00d3005bc0e5c016f0b0d005bc24bc016f068306fc402d6065e00b58199802d6102a00b58409802d616f200b5806c802d6015e00b586cd831ba009708110025c1f94009702d70025c04b40097016f0025c04dc009701390025c067c0097017d05644006e0002001b86cc8006e01be001b851b8006e065e001b81998006e0722001b80018006e102a001b86d98006e1026001b845a8006e030a001b805a8006e02f2001b85848006e01d2001b800d8012e016e004b80768012e067a004b80f48012e042e004b810d8012e0906004b83248012e008a004b81d88012e1ac2004b81148012e12e2004b806a8012e01b2004b801d8012e126a004b82808012e0806004b80258169201db0d990076c15d401db01790076c03a401db0b090076c205401db01850076c03b4024301050090c0cb4024303290090c0c940243036f0090c13c4024300450080404161026010584eb80416126a0e1a8080c0c8c020308130080c0614020303290080c0dcc020303710080c168c020304a50080c0aa402030c670080c2f9c020304e50080c0364020308ed0080c032c02030b3f048940116146e00458466801160fca00458022800aa01db01790076c03a401db0b090076c366401db0a370076c1f8c01db08b70076c205401db08130076c061401db018b0076c022401db00ed0080c0774020304f10080c077c02030c750080c0c94020302990080c00ac020308a50080c0ca40203018d0080c226c0203032d0080c24f4020309d70080c37dc020300cb0080c2d04020300d70080c0744020300190080c04640203016b0080c0d140203004901ec403b6011200ed80c5803b61b3200ed82ba803b6064600ed80bc803b601d200ed8584803b60fc600ed835c803b6102a00ed8409803b6030a00ed8401803b6134600ed80768040606e60101823c8040604320101819680406064a010182d1804060662010184eb804061bee010182b680406066a0101806a8040601ae01018070804061b4a010181d6804061682010183a3804060b560101849e80406074e0101840580406101a0101810a803ce007a03e08076c28dc01db00450015403a60fd209ca805ac0004016b0d99005ac037c016b0a37005ac0cbc016b0333005ac0e44016b0003005ac2054016b0db3005ac204c016b08b5005ac02d401d307e70074c1fa401d30cc10074c03a401db00b70076c07a401db04f10076c0c9401db03290076c0cb401db03310076c275c01db0e650076c0cd401db09350076c3a0c01db0e1b0076c079c01db018b062b403a6146e00e983f4803a6198200e982bc803a6116a00e98658803a60fce00e986cc803a601be00e98197803a6066600e981c8803a60fc600e9840a803a6102600e9842a803a601ce00e9819e803a603b600e98241803a6076200e9819a803a612e200e984ba803a6066200e98196803a6065200e98074803b6035200ed86ca803b61ab200ed8541803b6117a00ed83d2803b60fca00ed81b8803b603d600ed8588803b600ba063e8074c120c01d303b10074c0cd401d303310074c0cb401d303290074c25cc01d309750074c215401d305790074c204c01d30b910074c038401d30b870074c2e3c01d3018b0074c31d401d30ce301b84039e10aa00e782bc8039e064600e7840a8039e102600e780848039e011600e780558039e1c3600e781968039e065200e781b98039e064a00e782768039e1ba200e781cb8039e107200e782048039e0d0600e786e98039e12e600e786fc82e4a01bf0863006fc394c01bf033d0241402d6000200b5845a802d6000600b58197802d6066600b581c8802d6146e00b586cc802d6003600b5805b802d60aea00b5840a802d6016a00df81b78037e03ba00df81948037e16b200df81968037e042600df81988037e131600df87328037e066a00df87258037e01c20bf8805bc0424016f009300f4402d6003600b58000802d61b3200b5851b802d6065e00b58199802d60fc600b58001802d6102a00b586d9802d6102600b5845a802d6016a00b7819e802de000a00b780f4802de090600b78324802de100600b785ac802de076200b786b0802de117a00b7810d802de12e200b7806c802de03160b74805ac0004016b0d99005ac006c016b0575005ac28dc016b0003005ac2054016b0db3005ac204c016b08b5005ac027c016b00b5005bc24d4016f09d7005bc2204016f0883005bc25c4016f032d005bc0ec4016f0d49005bc0ca4016f0483005bc0c94016f04f1005bc2d64016f0da5005bc0dc4016f04ef005bc2cfc016f00e10739402d60aea00b58197802d6066600b5840a802d61b6600b58409802d61c3600b58271802d6065a00b58194802d6064a00b58278802d616b200b581b8802d616f200b5807d802d601b200b58057802d6107200b58556802d6113a00b58497802d6171e00b58637802d6119e00b580cf802d613be0912804fc3664013f0575004fc0c8c013f0a37004fc2054013f0813004fc0614013f018b004fc0224013f009f005ac00ac016b021d005ac0dcc016b074d005ac02ec016b032d005ac0894016b03fd005ac0cc4016b00e1005ac392c0669002b83f1800ae116e002b8408800ae05ae002b859c800ae196a002b8015802d60b6600b58663802d6028200b58182802d60cfe00b5817e82b62013f0d99004fc15d4013f0323004fc1f8c013f089b004fc027c016b01e1005ac0dcc016b021f005ac200c016b032d005ac27ac016b08bd005ac3994016b085101134027e1136009f86cc8027e0fc6009f84088027e117a009f80228027e09e2009f80f18027e064a009f84f58027e0652009f80f38027e065a009f842883992008b089b0022c1f8c008b08b50022c2014008b01150022c1a2c008b09950022c0e8c008b02d10022c0b3c00c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8c304d74021e1b66008780008021e00060087851b8021e1b320087806f8021e00360087800f8021e067a008782418021e07620087819a8021e0662008781968021e0652008784b98021e12ea008784b88021e065e008781998021e0c920087842a8021e02e20087845b8021e102a008784098021e1a76008785868021e187e008780c58021e010e00ab8054802ae01c200ab86b0802ae06de00ab811c802ae047a00ab8572802ae0ae600ab8614802ae16e60406800fc2154003f0171000fc2054003f0109000fc022c003f0105000fc0cb4003f0329000fc007c015704710055c0dbc015700ab005ac0dcc016b0c41005ac1634016b087d005ac0174016b00a9005ac03dc016b0bff005ac366c17a5) (ReplayFast.packedGroup 2 0xfc006c003f0171000fc0004003f0d99000fc037c003f0a37000fc0cbc003f0333000fc0e44003f048f000fc1f8c003f0003000fc22d4003f0db3000fc007c010f00870055c06a40157010f0055c044401570df50055c365401570d590055c38a4015708270055c20f4015704310055c1114015708bd0055c04ec0157013d0055c16740157))))
def a18 : List (Nat × Nat) := [(13,0x32e95501fc0f007203801a80bb0420184060018), (15,0xcba55407f03c01c80e006a02ec15008403080c004001f), (21,0x3901a80d006402f81760b705702a0108036), (34,0xe406a02ec16e0ae0540264122084), (37,0x2ec16e08003f81b80bc03601800bc04001f), (79,0x1c80d405d82a012208404001fc0e206102f00fc06002f014808003c018), (111,0xfe07002780c205f), (115,0x65d07f03801a80bb05c027013007f03881840bc030017808003e018), (116,0xe406a02a4140091), (121,0x4a00d003001780a4010007), (128,0x32e98d8ba255407f02d81580a804001c40bc05001f00c005e029), (130,0xcbe55404001fc0e205e02800f806002f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc31004bc2e3c012f0913004bc0354012f00d7004bc0364012f00e1004bc032c012f0775004bc1dfc012f0551004bc30cc012f083d004bc026c012f0b1704d14005e02f2001780748005e1b32001780b88005e0dea0017801a8005e005e001785848005e01be0017840a8005e10260017845a8005e02120017800b8025e0096009781968025e0662009784eb8025e020a0097819a8025e126a009780448025e0762009782588025e08f20097810a8025e0432009780fc8025e0906009783878025e18620097806a8025e01ae0097806c8025e01c20097849e8025e0aa2009785e78025e01360e208025c0c8c009703290025c0dcc0097036f0025c02240201001780848005e02f2001780748005e1b32001780b88005e0dea0017800b8012e006a004b80178012e1612004b851b8012e0fc6004b845b8012e102a004b84098012e02da004b80c28012e119a004b83f28012e05ae004b84528012e0056004b80c68012e1136004b80258025e0032009780b58025e02320097805a8025e01c2009782a88025e1066009780758025e0652009781968025e06620097849e8025e066a0097804d8025e012e00ed81d8803b606a200ed8237803b6090600ed83bd80cea01d7016d0075c02d401d700eb0076c035c01db00d50076c2c2401db032f0076c204c01db08b50076c1f3401db036f0076c168c01db00b70076c012401db03b10076c120c01db08d30076c0af41905004984b8801261226004981a28012601960049802480f62016f02af005bc30cc016f060f005bc2794016f086d005bc030c016f04b901a6402d6102600b58497802d61bee00b58196802d6065200b583e6802d606de00b58224802d6171e00b582ae8234a009707e50025c05e4009707e30025c229400970b090025c26bc009701710025c3664009708b50025c10c4009701f50025c07dc009701fb0025c2284009708cf0025c032c0097019d0025c035c009700f50025c30cc00970b610025c07fc0097085101004007e0036001f80008007e1b32001f806f8007e065e001f81998007e0722001f80018007e116a001f86d98007e003e004b83f48012e1962004b8025802d6067a00b58241802d6076200b584ba802d6069e00b5805a802de035200b786fa802de1b2a00b786ac802de104e00b78222802de02ae00b780aa802de0d0200b7833e802de154e00b7817a8271a016b033d005ac120c016b03b1005ac0cd4016b0331005ac0cb4016b0329005ac25c4016b0935005ac25cc016b0975005ac1fa4016b07e7005ac05c4016b00df005ac0cbc016b0333005ac22dc016b0815005ac2c34016b0c3f005ac02a4016b00e1005ac2274016b0199005ac367c016b021b005ac0dc4016b0473005ac2dac016b058d005ac062c016b0373005ac0b5c016b09cd005ac1edc016b02cb005ac101c016b06b103dc4012e0fd2004b86cc8012e0fc6004b840a8012e0212004b8025802d6010e00b58057802d6065a00b58732802d6020a00b580d08013a015f05750057c0c8c015f01090057c05c4015f08130057c0ca4015f03730057c0c94015f04ef0057c16841bad008782ba8021e0212008783f38021e0fc60087840a8021e0fca008786718021e101200878043802be01c200af8456802be114e00af804a802aa010f08130043c37dc010f032d0043c0ca4010f03710043c021c015f0bb9059d4012e0212004b840a8012e1026004b842a8012e0116004b80828012e065a004b80218012e009600af8069802be0b1a00af8593802be06e603228025c204c009701090025c010c009708150025c21540097008b0025c138c0097089d0025c24bc009701990025c367c0097004b0057c0dcc015f058d0057c0174015f00a90057c03dc015f09f30057c2c34015f03970057c13640b25004b80b88012e065e004b81998012e102a004b81918012e08e6004b85938012e18de004b80548366a008708cd00254007e0036001f80008007e1b32001f81978007e0666001f81c88007e091e001f83f18007e0006001f845a8007e1b66001f800f8010e008600af819e802be042e00af8241802be076200af819a802be066200af8196802be065200af8192802be014a00af80d4802be021e00af8088802be1bea00af86ca802be1ab200af8714802be104e00af841e802be09de00af8222802be117a00af86a6802be027a00af84618086a014b033d0052c120c014b03b10052c0cbc014b03330052c1924014b08150052c36cc014b08130052c2c34014b00e106b04010e1b32004382ba8010e01be004383f18010e102a004384098010e0212004380218029606de00a5819480296065a00a5873280296020a00a584f680296107a00a580c58029601c200a586fb822f2008701090021c3664008705750021c0c8c008701710021c037c00870a370021c1f8c008708150021c204c00870e190021c010c014b004f0052c0414014b032d0052c0ca4014b03730052c0404014b03250052c2b94014b04ef0052c16841bad004f80848013e0aea004f81918013e102a004f84098013e0316004f80448013e06e6004f81128013e065a004f841e8013e13da004f845e8013e01c20df68021c204c008701090021c205400870c270021c3864008702af0021c3664008705750021c05c400870a370021c0cbc008703330021c1f8c008708b50021c0614008708cd0021c2044008707e50021c22f40087002b0021c02ac008700a50021c03f4008700e10021c02bc008704950021c37dc0087089d0021c24bc008705130021c16a4008700870021c0cb4008701990021c066c008703290021c0c94008703710021c1f6c00870ae50021c1c04008704ef0021c1684008701650021c044c008708710021c2654008703d70021c05ac008701930021c132c00870bc30021c0fd4008708d30021c24d4008703a70021c010c009f047f0027c013c080500ab8084802ae102a00ab8586802ae078600ab8241802ae0bde00ab8469802ae1aee00ab839f8244a010f08130043c24bc010f04490043c234c187d) (ReplayFast.packedGroup 3 0x1f82238007e0aea001f856a8007e0f9e001f86028007e0e76001f84018007e188e001f81e98007e174a001f80668007e02ce001f83738007e007a09f6800dc25b4003703b1000dc120c00370191000dc236400370815000dc2f34003700cd000dc1cfc0037062705d24005e065e001781998005e0722001783f18005e0006001780008005e116a001786d98005e146e001786cc8005e01be0017800d8005e003e001780bc8005e1612001780178005e006a001780748005e002e0097810b8025e04060097810d8025e012e00eb80d4803ae1b2a00eb86d583562012f033d004bc120c012f03b1004bc25c4012f0935004bc25cc012f032f004bc0ccc012f0391004bc123c012f0815004bc204c012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f84bf8007e104a001f84118007e1042001f84188007e12da001f846c8007e065a001f85298007e1696001f81d88007e1b52001f849a8007e0906001f87018007e067a001f807f8007e01ae001f806c8007e01c2001f86048007e17fe001f83d38007e0316001f800d8007e02f2001f85848007e118a001f84d78007e18e6001f80258007e06e6) (ReplayFast.packedGroup 1 0x5e00060017840a8005e1b66001784098005e00020017845a8005e02da0017800b8007e0322))))
def a19 : List (Nat × Nat) := [(11,0xcba55407f03c01c80e005d82100c2030), (13,0x32e85801aa08003f81c40c2020), (33,0x1760b704001fc0dc05e01800bc04001f), (36,0x3581974aa812c04502100e204801800bc05a00c), (37,0x1974c6c5d12aa03f816c0ac05402000fe07102f014006002f), (39,0x1780b604f02440fe078038818407e030017808003c019), (67,0xcba0e006a02ec16e0b0054827810807f03881840bc030017808003c019), (82,0x19741fc0f004001f80e206101800a4040019), (85,0x65d0b0040413c07f03c01c40c205e024008003c019), (87,0xcba63607002d813c09c03f81c40c2030017808003c019), (90,0x1974ba217008082a013c08003f81c40a0030017808403c010), (91,0x34385e02500d0066024411c08003c81c40ba05802800c005e02d0148090042019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17000cc0cac00330327000cc0c8c003300190020c01b40083003d0020c010400e30c05037a401b612aa006d81c8801b61b2a006d85c083562008309550020c0644008309c30020c20c4008308210020c1ae4008303270020c0c8c008305710020c2054008308130020c06140083003d0020c15e4008300410036c040c00db0c630036c15d400db006b0036c11ac00db07870036c163400db00270036c017400db00a90036c034c00db0b0f0036c229c00db030f0036c24bc00db089f0036c1e5c00db086d05c6401ae0646006b8081801ae0aea006b84e1801ae102a006b8409801ae0fca006b858f801ae0086006b845f801ae08e6006b81d6801ae16c6006b807081d8a008303270020c0c8c008305790020c2554008303910020c123c008301910020c270c008308310020c2084008308150020c204c008301850020c11c400830c270020c010400d707ef0035c25f400d709a70035c1d8c00d700e10035c157400d700550035c11ac00d70bf70035c2f6c00d700890035c13ec00d70b81013b401560fde005583f18015618e60055857a801560fb609ae8020c2554008301910020c270c008308130020c2054008303270020c11c400830c270020c0e440083048f0020c20c4008308210020c208c0083081b0020c1ae4008303230020c15c4008305750020c004c00830c730020c010c008300350020c26bc0083026f0020c28ec008309eb0020c0eb400830b170020c025413f1003d8418800f61042003d8411800f6104a003d84aa800f6064e003d83f1800f61006003d8402800f6163a003d8582800f607a6003d8238800f602de003d80b3800f6003e003d8235800f618a2003d8298800f60552003d83f6800f61182003d84d7800f608e6003d8502800f608aa003d80c4800f601aa003d803b800f600da003d83af800f600e20b62800fc2014003f0b1d000fc31cc003f07e5000fc2304135d0019819580066064e00198191800661026001980b6800661b320019800c8007e02f2001f83e78007e0dea001f837c8007e01d2001f802a8007e05a6001f84138007e0882001f808f82d2200330327000cc0c8c00330d99000cc15d400330855000cc037c003306b9000cc15c400330813000cc061400330019000fc06a4003f0035000fc11ac003f0787000fc007c007b0579001ec199c007b063b001ec0aac007b058d001ec149c007b0471001ec00a4007b0027001ec0174007b0041001ec2684007b0b0f001ec1bc4007b064d001ec0fec007b03ad001ec0e9c007b00a1001ec2a94007b028d029f4007e064e001f80b68007e100a001f800f831fa006b07e3001ac2044006b07e5045e4007e146e001f81938007e0646001f84098007e116a001f80b68007e1006001f865d8007e0126001f83e98007e0722001f84a88007e12a6006a800cc3664003300df000cc007c00330327000cc0c8c00330575000cc215400330a37000cc1ae400330571000cc205400330813000cc22d40033016d000cc061400330019001ac05fc006b07e9001ac3304006b0cb1001ac15e4006b03ad001ac0a4c006b002f001ac11ac006b0787001ac199c006b02ab001ac1634006b0635001ac16b4006b065d001ac1564006b00a9001ac034c006b0041001ac216c006b0421001ac10a4006b092f001ac02341099002f8191800be146e002f83f4800be1982002f82bc800be067a002f8241800be1b32002f806f800be102a002f83f2800be19c6002f8239800be0a9a002f8017800d601c200358453800d6165e091c8017c1f9c005f07e30017c1f94005f08bd0017c0b5c005f08cd0017c22d4005f07e90017c32c4005f0a370017c22dc005f089d0017c227c005f01990017c066c005f00c90017c2734005f07410017c00bc006b0827001ac2b6c006b011d001ac0fb4006b015f001ac0bdc0719002f83f4800be1136002f808b800be04fe002f80aa81d0a0033001f000cc0cf400330483000cc366400330a37000cc1ae400330327000cc0c8c00330571000cc205400330813000cc22d400330185000cc004c003308cd000cc1f9400330045000cc00ac00330579000cc226c0033002f000cc038400330419000cc064c00330019001ac2b94006b03ad001ac10a4006b0b2f023a40066064e0019823880066064600198022800660af20019815780066146e001983f280066119a0019801580066113600198408800660fc60019845e8006605ae0019845b80066102a0019845a8006608e60019814c80066006a001982b98006610ae00198658800660032003d8092800f6147a003d8438800f607ae003d80cc800f60b2e003d80be800f61552003d85a7800f605f6003d80a880e2a006b0815001ac1ed4006b0b2f023a400be08e2002f8191800be0af2002f8157800be1136002f8408800be0fc6002f83f2800be117a002f816b800be119a002f819e800be102a002f8409800be02da002f844e800be125e002f844f800be0a26002f82ae800be0332002f823d800be0336002f8353800be08e6002f83e9800be15ca002f8380800be075a002f8089800be10e2002f8149800be132a002f81eb800be02d6002f80c9800be0996002f8245800be162e002f80b7800be0cca035c8009c0c9c002703230009c15d4002701850009c11ac0027078700094007e064e001f81918007e1b32001f82ba8007e10aa001f851b8007e0d72001f82b88007e092e001f840a8007e1026001f845a8007e030a001f80848007e0116001f80218007e08d6001f80098007e0fd2001f86608007e1962001f82bc8007e0cce001f81d68007e0556001f82c68007e0cba001f81498007e1492001f80548007e01a6001f807b8007e0b5a001f80488007e10b6001f82148007e0f8a001f84978007e092a09108009c11ac002708550009c0c9c002703230009c2054002708130009c0614002704710009c2fdc002705310009c18dc002709490009c0aa4002704190009c149c002705790009c017c002701930009c05bc00270013000fc2014003f0943000fc1b9c11e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b81b78016e06e2005b800c8016e00b6009780238025e01ae009784248025e0e6603148046c2014011b00df0046c0cbc011b03330046c1ae4011b08150046c204c011b00410046c0ca4011b03250046c0dbc011b03710046c0064011b00d50046c0364011b00e10046c28bc011b030f0046c064c011b01950046c128c011b00770046c15b4011b00890046c0eb4011b08470046c28f407310089840a80226085200898698802261226008984b880226101a008984058022601e60312803bc215400ef008b05bc40066102a00198409800660032089c8020c0cb4008304770020c02140209001981b78006606e20019805d80066167e001984678244a002f0003000bc0004002f0db3000bc0614002f) (ReplayFast.packedGroup 2 0x46c037c011b08150046c22d4011b0db30046c200c011b0b590046c016c011b00410046c02340095005b81918016e064e005b81978016e0666005b81c88016e091e005b833d8016e1b66005b819e8016e0906005b81d88016e066a005b84b88016e0662005b849a8016e065a005b81b48016e0652))))
def a20 : List (Nat × Nat) := [(9,0x6342aa02d815009e04882000e206102f00c005e020), (11,0x55407f03c01c80e005d82100c2030), (12,0x1974bf45d10b802b0150080038818406002f), (15,0xd505d82dc132091), (23,0xbf00fe07203801a80bb05b82a412208404001f80e206101800bc04001d), (26,0x8002ec16e091), (30,0x31a03f81c80d505d82b813209104202000e2030), (32,0xc6e55405d02000fe07102f014006002f), (42,0x1aa0bb05b82a013e091), (45,0x65d2e895501fc0f005d02e01580a804882000fc0710308178060020), (53,0xd5e5f82d303f81980c805d82dc15209104001c40c205401800bc040019), (54,0xfe0700354102071), (56,0xba00d505d82600c2021), (59,0xcba55409701fc0dc03001780b405201f), (68,0x65d2aa05802500e0043021010007103081780b203001780a404001d), (70,0xcba5d12aa03f81e00e006802e815009e04c82441080800388184060020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5730060c3744018300590060c1254018304090060c20e4018303690060c1a0c018303270060c2fdc0183046b0060c14c4018304710060c11cc018306390060c12f401830c670060c0e4c09c900b18401802c60fde00b18169802c60c0a00b18325802c615de00b1851e82a8a00b30813002cc374400b30dd5002cc125400b30409002cc20e400b30373002cc1a0c00b30dd3002cc11c400b30473002cc25c400b30c6b002cc018416e9000580238001601d600058197800160666000581c880016091e0005800b8001600060005840a800161b66000584098001600020005845a800160aea0005802c80016067a00058241800160c92000581d8800161cf60005812080016000a00b186b0802c601c200b185c8802c6176e00b184bc802c61c520208802cc011c00b30575002cc03ac00b30001002cc28dc00b30003002cc205400b308b5002cc36cc00b300a9002cc01ec00b30b59002c402a610aa00a98045802a609c600a98409802a6015200b1807e802c601c200b1805880306116600c1820280306092a00c1820480306125e00c18594803060c520592803dc15e400f70b71003dc366c00f70d7705e94016e10a20daa802cc36cc00b30003002cc205400b300eb002cc022c00b30105002cc005c00b30041002cc0ca400b30047002cc000400b30171002cc016c00b30369002cc0c9c00b30471002cc016408e5005b80458016e10aa005b80758016e1026005b802d801ee01a6007b807f801ee01b2007b8459801ee0812007b803d827ca00b708b5002dc28dc00b70cbb002dc201400b70803002dc03ac00b70815002dc215400b7008b002dc138c00b7032f002dc0ccc00b70813002dc061400b7092f002dc1d9400b7005b0060c15cc018308470060c0254018301a10060c32a401830c9b0060c344c01830d150060c388401830e1d0060c22f40183091f0060c119401830dfb0060c24fc04910095807580256102a0095840980256190a0095819f8025608ca0095869b82cea00b7032f002dc0ccc00b70815002dc374400b704cd002dc125400b70409002dc20e400b70ab3002dc02a400b70593031c4011e01d6004781978011e0666004780008011e146e0047800b8011e00060047840a8011e1b66004784098011e116a004781918011e064e0047802d8011e0fd2004780748011e14f6004786608011e19620047802380256067a00958241802560c92009581d880256066a009584b88025612e60095819880256065a009581b48025606520095860f80256064a009582778025609e20095859780256187e00958070802560192021a8023c03a4008f07e90023c0c8c008f03270023c03ac008f032f0023c0ccc008f08150023c0104008f03290023c011c012b0371004ac0304012b00c9004ac0384012b00f7004ac0254145d00c983f4803260fce00c9844e80326113e00c980cc80326033600c982a380326024608968060c2054018300410060c0ca4018303250060c204c01830cab0060c13c4018304ed0060c0414018308550060c3744018303690060c138c018304950060c20e4018309f10060c34cc0183001d0060c2acc01830a990060c0b040621004780758011e065e004781998011e102a0047802380306010600c180708030601ee00c1804a828ba010708150041c204c0107089d0041c24bc0107089f0041c233c01070b8f0041c066401070da10041c030c01070d9d0041c288c01070bbb019f4011e0082004781948011e064a004786558011e09e2004782768011e020a004781b48011e008e0083800e822e200b70323002dc0c9c00b700eb002dc005c00b70003002dc205400b70001002dc36cc00b70083002dc1fbc00b70a79002dc023400b7005b0060c20f401830e650060c0cb4018303690060c0ca4018303730060c0dbc018300810080402360fb60a248041c0004010700030041c005c01070a370041c0234010708150041c36cc010708130041c22d4010700c90041c03040107033d0041c0294010704830041c0904010702170041c0ec401070b0d0041c2154010700830076c25d4170d00c1819180306064e00c1807580306102a00c1840980306008200c181948030606de00c18613803061c3200c18076803060fb200c183ed8030615ca00c1807b80306018200f5807a8044e102200ae807bc205401ef0813007bc03fc01ef00e1007bc27b401ef0b0d007bc0da401ef0483007bc123401ef033f007bc2c94067500f58075803d6102600f5840a803d6184e00f58020803d6065200f58192803d6018200f58277803d61ba200f5824a803d60d0600f5807a803de020a00f78204803de107200f781b4803de1ba600f7815b803de18420912807ac204c01eb018b007ac021401eb08bd007ac37dc06d100c1844e80306033200c1840a803060a2600c1844f80306102600c184978030601d600c1819780306066600c1842a80306011600c180828030606d200c183b280306190a00c186ce80306067600c1826880306018200f5825c8244a01db08150076c010401db03290076c0c8c01db03270076c204c01db01850076c0dc401db00190076c03fc01db00d70076c036401db00e10076c125401db09ed0076c2c3401db06830076c0da401db07530076c021401db03950076c20d416b5008d807580236116a008d84018023616b2008d8046803b614f2005a8075c218c01d708790075c21ec01d7033d0075c120c1429005b840a8016e1b66005b802d803ae0082004a8064c0cbc019303330064c205401930db30064c204c019300df0064c023401930cb30064c032401d7033d0075c07bc01d701e90075c120c01d706490075c0ec401d709710075c25cc183d00c9819180326064e00c9840a80326102600c9802080326020a00c981948032606d200c981928032609e200c9842a8032609c600c9804b8032615ca00c98276803261ba200c9869980326003a00c9824a80326107200c984f880326156600c981888032605820a98804bc0dbc012f0813004bc0dc4012f0019004bc036400ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8150061c204c018701850061c03b401870ad10061c2fec018705730061c062c018708430061c20fc0187064b0061c0414018708270061c0da4018703270061c2fdc0187046b0061c14c4018704710061c11cc01870a2f0061c0c3c018702a90061c319c018704e50061c0a64018700cb0061c0654018704e30061c17fc018700c3007ac165c01eb0a23007ac2c6c142d00ed840a803b6102600ed8149803b61bae00ed811d803b6048e00ed8235803b6184e00ed861a803b6127a03688060c2054018300eb0060c0104018307ef0060c023401830a790060c0cbc018303330060c28dc018308130060c22d4018301850060c05c401830cbb0060c273c0183000d0060c20fc018301050060c02c40183) (ReplayFast.packedGroup 2 0x770085001dc0ca400770813001dc119400770473001dc0dcc0077003b0065c37f401970c67020e4025610260095849780256010a0095840a802561196009585c7802561a9600948061c0304018705790061c1fbc0187008d0061c29e4018701770061c03ac0187032f0061c0ccc0187))))
def a21 : List (Nat × Nat) := [(2,0xcba55407f03c01c80e006a02a013c0840400184060020), (29,0x1974c6c55407f02d81580a804001fc0e206101d80c005e02c), (35,0x65d2e895501fc0f007203801a80840400184060020), (44,0xcba6362aa038016c0ac05402000fe071030817807c03b01800bc04001d), (45,0x7e83e41c80e006a027411c084), (61,0x32e97402c00e004f026010007f03081780a0020), (65,0x32e85c01c80e006a02c012208e04001c40c203001780b4040019), (70,0xe406a02b4140091), (74,0xcba5fa0b803f81c80d406482b015008e04001fc0e206101d80c005e02d), (75,0x65d2fd1744aa80ac05402000fe07103080c005e01f), (84,0x32e95502c208003f81c40bc05001800bc04001f), (88,0x70035017809f04e8264122084), (96,0x32e9740aa80fe07203801a80ba054027c13209104202000fe07103080c005e020), (97,0x32e9740aa80fe07203801a80ba054027c12208404001fc0e206101d00c005e020), (100,0x2e00ad0548284122080038818406002f), (117,0x32e83f80c205f), (118,0x65d07002e816c0ac05402000fe0710308178074030017808003a019), (123,0x65d31a85c417408003f81e00e206102f00bc040019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d8074801761612005d802e8017e0076005f86898017e0c4a005f808a8017e104e005f82ad8017e19d20cac802ec022c00bb0855002ec204c00bb0077002ec25ec00bb08cb002ec036400bb0b8f002ec15741c41005980bc80166102a00598409801660f9e0059867d8016600ee0059806c80166113a0059846780166167e0059805d8244a003b0815000ec03ac003b0041000ec0ca4003b0325000ec03a4003b06b9000ec204c003b0185000ec0c8c003b036f000ec025c003b004b000ec0dc4003b0019000ec0c9c003b056d000ec0354003b00d7000ec0364003b00e1000ec007400b30369002cc1d4c00b30085002cc20d416e9001d81b88007601d2001d82d18007606de001d840a800761026001d845a800760662001d84eb80076066a001d849a800760762001d824180076003a005981d680166004e005981d5801661862005982a880166127a005985e78016601360e208013c28dc004f08b50013c32ec004f0d130013c1894004f033f0013c059c004f00b90013c0ac40821001d84eb80076102a001d8409800761682001d83a3800760b56001d849e80076074e001d840680076101600f28002c0004000b0a370002c005c000b0db30002c000c000b08130002c22d4000b01850002c0014003b01a9000ec003c003b0109000ec043c003b0111000ec0cd4003b0331000ec0cb4003b0047000ec0cac003b046d000ec0c9c003b0323000ec0074004f07e90013c29ec004f09a10013c3304004f00df0013c15d4004f0e270013c15cc004f0db10013c2154004f04cd0013c0174004f0dbb0013c1584004f0c13027d400760656001d81938007608da001d840980076030a001d823880076003a002783f78009e14f2002780468009e08d6002782988009e0a76002782398009e0102002782608009e0552002782548009e0532002780678009e00be0414800ec0cac003b0327000ec11c4003b0323000ec11b4003b0a37000ec204c003b08b5000ec0614003b00df000ec15d4003b0e27000ec2154003b0059000ec2d64003b0ae5000ec15e4003b0573000ec0abc003b061f000ec0a4c003b001d0013c1334004f00a10013c1954004f00270030c017400c30bc30030c0fd400c3028b05ae40166065600598193801660646005982ba8016610aa005987138016601be0059823680166146e005984ea8016610260059845a80166030a0059829d80166017a00598239801660ac2005982bc80166056a0059814c8016600ba00598030801660126005981df80166099a00598484801660722005981a9801660ae6005984a0811d2008f01a90023c0cbc008f0a090023c0ccc008f03390023c0e44008f04fb0023c17dc008f0df50023c024c008f08490023c0c2c008f083d0023c209c008f068d0023c237c008f0a710023c00a4008f06810023c0f94008f05c90553400a6107a00298178800a60d5a0029821a800a61096083a8002c0004000b0a370002c005c000b0db30002c000c000b08130002c22d4000b01850002c00140053032b0014c11b4005303270014c0c8c005300290023c1fa4008f00e90023c29ec008f0cb10023c037c008f05750023c389c008f05730023c2154008f04cd0023c0174008f00d30023c03240ac100298195800a6064e00298236800a61026002980c2800a608e2002980148011e0fde0047853c8011e011a004782358011e0a76004782398011e0102004781548011e09520047815a8011e0532004780478011e16aa004780308011e00fe004783a88011e0e160a7e8014c00a4008f033d0023c120c008f032b0023c0c9c008f04710023c0c8c008f046d0023c28dc008f08150023c204c008f08b50023c037c008f05750023c389c008f0047002cc215400b30b59002cc2b9400b30579002cc15cc00b302af002cc309c00b3061f002cc0a4c00b30091002cc20cc00b30099002cc027400b30463048e400a6065600298193800a608e200298236800a6102a00298409800a6030a00298431800a6010a00298014801660fde0059853c80166011a005985fb8016608d6005982988016616020059829d8016608e60059849c80166061e0059814d801660982005984d4801660a460059826b8016601f60059803f80166056a0059870f8016618da005982408016610fa0059820f80166092a005984fa81b3a0053046d0014c0214005308630014c0cac005303270014c11c4005303230014c28dc005308b50014c15d4005308550014c011c00530b590014c2b94005305790014c15cc005302930014c0adc0053001d0014c1334005308b90014c00a400b30027002cc1c3400b308ab03ab4011e0656004781938011e0646004782ba8011e10aa0047851b8011e116a0047805e8011e08e6004782bc8011e018a0047802b8011e104e004780b58011e022a09948002c0004000b0a370002c005c000b00030002c2054000b0db30002c204c000b08b50002c03ac000b00470002c001400b307e9002cc03a400b30a7b002cc330400b30cb1002cc15d400b30579002cc15cc00b300590054c0cf4015304830054c0ec401530b910054c25cc01530e7b0054c038401530c3f0054c0324049d005982ba80166102a00598054801ea000b00470002c03ac000b032f0002c0ccc000b03910002c123c000b00170002c000c000b08150002c0004000b0db30002c001400b307ef002cc023400b300590061c0cf4018704830061c0ec4018700c10061c0384018709790061c2edc018704fb0061c2c940bed00c1819e80306090600c181d880306066a00c1819880306065a00c181948030612e600c1819780306066600c18324803061b6600c1840980306171e00c186b08119200b307ef002cc023400b30a79002cc03ac00b30815002cc204c00b308b5002cc010400b30329002cc030400b30579002cc030c00b30085002cc0164019705730065c192c019708270065c00ec01970e1f0065c0254019700ff0065c035c019700d90065c0384019704950065c20e4019703950065c243c01970b0d0065c0b1c0b25) (ReplayFast.packedGroup 3 0x3f81b8800fe064e003f828f800fe06d2003f8028800fe0986003f8201800fe007e047e800ec0cbc003b0333000ec03ac003b0001000ec0014003b0179000ec03a4003b0b09000ec005c003b0003000ec2054003b0db3000ec204c003b08b5000ec05b4003b0041000ec0ca4003b001d002cc15d400b306f5002cc1be400b30855002cc022c00b304e3002cc041400b30059002ec0c9c00bb0369002ec017400bf0465002fc25ec00bf0e1f002fc232c00bf0643002fc12e400bf0e3f0710401761b66005d800180176102a005d8075801760116005d808280176002e005d80008017602da005d80028017600b2005d81938017606d2005d816980176116a005d851b801761976005d80208017602f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd130028c045400a30d090134400fe0906003f81d8800fe066a003f8198800fe065a003f8194800fe126a003f8144800fe0d8a003f8409800fe0646003f81b7800fe0b46) (ReplayFast.packedGroup 0 0x28c0a6400a30e250028c189400a3))))
def a22 : List (Nat × Nat) := [(2,0xaa80fe07803901c00d40420184060020), (14,0x65d2aa03f81e00e4070035013c08404001fc0c2030), (19,0xed6128072035016e0a004e826412208403880c0052024), (20,0x8003f81f60f907a03b81bc0d7068033417408e), (31,0xed46af2e8955025c12c05d02b015007103200c005e004), (35,0x1ac0cba0fe07203801a80d005d023810808103f01f00f0071), (40,0x68832e84a01fc0e006a03401740b1050027813a09904a024411c08403f00fc07403601800bc05a029), (96,0x19742e00fe07802b015008003f01c40a0030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1863 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1863 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1863 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1863 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1863 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1863 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1863 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1863 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1863 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1863 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1863 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1863 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1863 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1863 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1863 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1863 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1863 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1863 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1863 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1863 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1863 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1863 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1863 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1863 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1863 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1863 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1863 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1863 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1863 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1863 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1863 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1863 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1863 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1863 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1863 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1863 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1863 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1863 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1863 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1863 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1863 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1863 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1863 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1863 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1863 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1863 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1863 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1863 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1863 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1863 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1863 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1863 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1863 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1863 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1863 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1863 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1863 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1863 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1863 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1863 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1863 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1863 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1863 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1863 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1863 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1863 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1863 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1863 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1863 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1863 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1863 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1863 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1863 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1863 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 1, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1863 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4737) : outRef i%2≠0 → outRef i/2<1863 ∧ newAt (outRef i/2)=i := by
  by_cases he0_37 : i<2368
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
      · by_cases he27_32 : i<2048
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
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
        · by_cases he32_34 : i<2176
          · by_cases he32_33 : i<2112
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
          · by_cases he34_35 : i<2240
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
  · by_cases he37_56 : i<3584
    · by_cases he37_46 : i<2944
      · by_cases he37_41 : i<2624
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
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
      · by_cases he46_51 : i<3264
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
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
    · by_cases he56_65 : i<4160
      · by_cases he56_60 : i<3840
        · by_cases he56_58 : i<3712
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
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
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
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
      · by_cases he65_70 : i<4480
        · by_cases he65_67 : i<4288
          · by_cases he65_66 : i<4224
            · have h := routePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := routePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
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
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4737 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4737 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4737 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4737 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4737 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4737 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4737 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4737 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4737 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4737 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4737 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4737 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4737 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4737 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4737 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4737 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4737 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4737 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4737 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4737 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4737 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4737 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4737 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<4737 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<4737 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<4737 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<4737 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<4737 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<4737 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 7, newAt (1856+i.val)<4737 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1863) : newAt i<4737 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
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
      · by_cases he18_20 : i<1280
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
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
