import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa1cd2130da920f0d9d20ca21e872429c1ec07ad09d07a509a3ce86c91c80cada26a886a1c6885a1c0bcd0d64bc80d603572f14bc40d5a86f26301dd0770980076c1da25f497c0af82bc152c1c106f03370cd453b14c8531107040910201100c843200c7c2e00b7c2d10b2c2ca069c1a4 else 0xa3428c1a2b68a0a23287739713c33a7d466579544b5ba144f5ce57344dd4dde4df0df84e155704dd166d37bd37ba36a8aca27e88ba1d8b9747d0ba94870bd32f4a8d9a2fe8aba22a875251094541f495d26690ab26447981e813651e78779463478f4a7a8cda2fa8aaa276889a1d289c) else (if page < 3 then 0xa28dad3a4b0e0a6889a253824d033400d023434d0c2d68b592d5d9172d6191964629081f707cc1f3c7c91f55a0c1f287cd65aa8f6a3768b0a1e852414b45291590563682c42a10a04270dd19340dc592c64ae878646c2ea63181f863358c305698ab05658a5055989f62768eba3968db else 0x6089bf96095c2da4fe93ca3ee8f1a3aa8e2a3228b5a29e893a1fe93ba4ce8faa35e8925a2d6985a2969d6bc1bb7a4ea8f9a3828a5a2455825631ac7562dac6563a90fa3e28df69c5ba24e653ab4e5d3ad68e13984ebda3b4b452e3660db7947551e264919206dd9922a3de8eda37a8b1)) else (if page < 6 then (if page < 5 then 0x851e29383d60f48cea113844a260835a38f849227d838631f84262518876087823e0888bce08c7ffe2f2800a1e78bd62f68bba2ed7da62947bc62238891e52794621a7941e4f885e2167b8a09178edf5681f5ff27659ff47fcdf447d01eeb7bddee77895e23602180a606580b603181b else 0x8e7a3a695d239a8ea639c97d23a48eb657b8e7665f8b7163758f16385a9d6ab5a925d4994e5fe881551388a222d91c222788ae46c567646e931216494c217d928a4a1862e56c92ca160949609595ae094919e438802e43793edf869401f847e0df817c01efb7bf5e68918de66799645e) else (if page < 7 then 0x9d2e74e8b3a7ce9d3674a86da1b59e3e1af9d1e74686ca76f9dba07667c1a486959a446941a458279a466955a4e694600f9c6a00e9c627179c5a7157e39f8d9d81f8a9d7675c7c15f049c527129c45f029c2e70a79c5e709cc1e6d9ca272762dd8be62f5de762edde6779586b61b9879 else (if page < 8 then 0xa0da84499d66769a0a7ec9a167eea0c67e3990e7e4a0b284298167d5981a60e9f527d6a0965c097127a0953255b9e2e78aa0ba4dc939a7599d524e49d624e39d5e821902e40e90427aa90327a6903e3bb8ef27999e5a3688de23679e023708dd277e8dce7e89f762c78b462c69d4a7bb else 0x5f967066245c517139c4870cdc2f7059c126ff9bd36f05bb86eb1b9e6e15b5a6c55afd6bc5ade6b29aab69cd984649976e5bed5ef52f94a44edd2e5488d1e442e10553dcce24343cbdf2688918159c42e0bc81fa05866f6a0166f7a01a809a01e80ba0366cca006802a0d66a39a92834)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2924a482900a3c28eca3528bca242888a1e2868a162854a0c280c9c026d888821dc870207c662197465b1968659194464f1914643190863f18f463c18ec63818d863118c062f18b462a18a461b186460f183860b18185ff17f45fb17e05f217c05ee17b45e9179c5af1660595164c573 else 0x44ad125448911f447511b4461117441d1064414fe43f48fcb3f14fac3e54da0367cd943618d7c35a0d5034acc8d3230c8b320cc8131d4c7431a8c673194c603178c5c3164c583150c523120c4730e8c3830d4c333074c1629fca7b29e4a7829dca7229bca60297ca5b2954a52293ca4d) else (if page < 12 then 0x6579959654d95163fd8fd63f18f663d58f4637d8db63617a45e8d7a05e6577e5df177b5ddd7755dcd76f586d612582160157f94f853dd4f153994e353153404ce53374cd53264c913234c7931c4c6d3184c4130f4c3930c4c253084c0528149fd27349a1266498524f44fd13c44cd12f else (if page < 13 then 0x2f74bdc6b949a16345ac162a48816bbccfc33ed2c959556542d415e42d3d1bf5510b455508917415090c244904e244504d24414b952dc1474100f9d3e44f9024249012190824205c8160d6c3290c981e007781a9046410e0d90145043c0f7a5f697aa5ca96c6f95bde6cb9b286c9db23 else 0x8d6e6558d426548aca4cf98fe5ed931e5ec875a1f4910a1ea9a961ee90fa64287b643d98ee5d787b243c97565d39741dd190cddb48795db18789f877d21f467cf5e5378f5e2b78a5e267885dd376cdd977645d8a7621d857605e2f762dd7d6df5c0e52f1c05700922248850b642d1b94))) else (if page < 16 then (if page < 15 then 0x9d5a5179628e8298dce539d161d741c8ef45c7d72550ce1fd64367c3a06e843941a50a94268309422765a0b6737a0924729cd6822a08243f9c92723a052823a05e8138c1e7649fae3059fa67629f9e23388be7349f4e2319f3e7329f367209c7e7ba9f427bd9ee5d748d7253a8d166a2 else 0x4d3929445457e05939b4a6a05abe3268a876e49b936dc5ae36b89a9a6a659666fddbaf6eb805b641dc2b7099c2c5f8e6d05e199ec994565297a553b7135c43a5e6974a5ce96ba5aa969a59e966a596964a58e962a58695f00f57147a762a58181e199869fbd98705b499f4b9c9892788) else (if page < 17 then 0x9a2ded597616ae1351d7671596179544a4527251204c444ee937597e05ad7556d8697087c0a5375f0c9b2a209cb2a017a67bb223c7821f4d88de05d71fc05700ddc677ef0e9e05e9fcb9b1464e5b3c95c68c194d5b5a96d68c4e0c4e6cf0b3a65f331fe8f8b003c811009c01f2395532 else (if page < 18 then 0x9a7e69d890a2417a59ace8c3e31080c1e7581725b89e943f08ff23f47b59e9779d1f948fca3f696c25b496ca6307151e9c9afa03980b202d71dde1b91fe480714e0b982ea76b7f45fcd9081c9594565139bd27ef71313c477ae62e18427e609d2977562901f9c0959f8f446167d2d705 else 0x138c4fd08b82080e08254225024d0e7c8bd0e9e193772ddc87a49d9a84725369a126277a61eac99ea54799ee031877a1c87e9ddfa8df255e883e3f89e9025a7e9a6d6958a8039a7237f75fa0b77ac5ebc9161fe69c11f3593c60b691da0b882cd8c27b3a63998ce62f8b9a7f89a6e6c3))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x7afa0647d6e66f3ab82678115ae09842641979645a78464f47ca9d4e993e7e5992de0974567b7695c21324954431b88cf3596c8b422495d2070ccf80d2c8d17b612d59a4824e36258d60ad15cf5b696d166684eb0a38ff840542910a343e557255ca57582095c8172213944e450fd435 else 0x5f8965054d13506425a82436db1c57e86d38d5667e69e5ab36a16674247242d0ec53762eac1f30dbe77077b9e5793d588469296c841bdb1609a88bb0e88b483fd0a9456f43802ee5207065cbb40660bb542448c2966dea3935e2e8953e5b68fdc1c452edf3c442a2d5916666d999e670) else (if page < 22 then 0x222e1f905c84471b0232205f8fefa5d424c1ff5f604e002b7023a2550e69b5f02c003b19cda3401e5a747cdcfed073088d701e97839746855c4ddde4431b5b69ea2cb68744c868602156b4660a1324b6a080a62b77c9b886a19a1b6c667b36dcd34f5f85908681196765a1296454dae4 else (if page < 23 then 0x8fb566959b034712a047f12f0ddd05bcb44119e3da0d1958d18946237ee9a1f4e695e239e9fb808946bd8e662aa86e623e0d39bf37f4e0c341d9b60a5c4fee223821c0914f075570c636a3429a42b90ad0ad466543712405e3de5a6d20000687247b73500b21bf02b663a18e95b66325 else 0x1cd472e1de81fd14d4cce46440c1095c26b2e8de1e1dedfbb40043c759e033d258034f561d5bb2a8c8b012ae4c834241e21a7e3a7549a5e3419491e2a89eb32a41c406fb979e16d4632173859c27b4bfa27313134d3577f6fa5eaa9e14ff101b824802104d512d026c5974f1159a0f79))) else (if page < 26 then (if page < 25 then 0xf15aae84f9d701599b870754b6b099522486f90d614613a5139dd806e041659f163e3987c69e625953c01c409b52a50dd5d51a3e41750b9578e0515cda41592b5dd8111939f68b9a3a43f13ae976647a7551b650a58386124ccb4116c37c1aac79087fd410081935301d0ab91b3089a else 0x3e3cd12718d6f2735536793354318f483e098d051f7ed045c96a67d78ead76508cc48a52044718f763496adda4912c21c4520e59a571c7da9f1db63395da108f59c1f9ce459b41fa3d86ac1b86a07c22419c88a9058e61b77c681e9f1975277c174d572e428521df123a7664c9a25a0e) else (if page < 27 then 0x9a361306fd59237d8815c82f9ecc8f55b5c90ca5da612dbc21b09dd97cb4dfd05f489f9a6445d2e3e60c1d6e7cc8f3c70a9a4027b01f1514a0760336abcf0d63753be01d83284c1e3ae9ce9395134da3284c661886fe6092be8c9665746665de11212a25a782a10db03270c641fa0f8e else (if page < 28 then 0x80ddc7a7b65cc477f1ccb7e49cc62055ccd7161f36059070e62a21fc7a914055c226d812697005c256463ab64d8087452886053c2882c4f375ea7b893c9b8d3b1d056139946f91d546d9a69dad136939011a9387875422a8120e8193bcfc46ad970282c873377566f92a3620761da197 else 0x70aa55a9bca0df895e3965e75b31a04636e02080b513ecf194e2d49f1efd471939e15e721d475032a4ac2c41eb22c8c2263d3a38b3d58f493d50f5784de77f3d349583d307773d1a1fa611188798c986758ca5444eee2b3718a7b40164e8a01609cd2ffc9ef2978a7a4d0d3127328a54)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x93542221284aa102bc3f310f43420e404f7479955259723de24686eb91e62a6061432a127e6b9146c3899ae136306e4a8b2dfda2c32eccea56966b17f8445e72bd1a8235e37a4df478760520cb88020e59d464f339d549e07363198ddd81e8db1801909212f8110d0b0cfd57f1bbdb2d else 0x6fd1bf25e7e33c4f8668f51ba1e48770e8743e490f15e850913a08906185c91501a70872854567b0a4df7dfdfd75284260842d6f56e3a96e6c7a8126e25f187d2628702b405415b007e71b44a20179d772eb044c1aa047701107760d78b0b2eb46e814293f02bd93d810f84543a61d1d) else (if page < 32 then 0x49162039a7a4262b2861376e488f33b86a12dc8702549d62f43fcf5b3a911f3072d6fd4311f284dcdb3943846177b9046f8b1471b8979ca02be13c902f40e91e294a57651c861e7dc609c89e409f61872185183d7df249a61cd4db2671ab50df545c516d4708abc56a9b5dfdd2d24913 else (if page < 33 then 0x8a2227b611e3e88f9e5799559b3696023917f81b5ea02a0fd9df23723c261c38b423eea09a5cf8cde7b674f657a8fc62b57f8a58b72da0498731d6a8efa79288c24629e79c006ffe8109e4e4e09e7de159f267d9941e5858ee67b2a03d0df60107bd603e4e552614bfa5ee8085245490 else 0x77f5cac021d168887e0eb8f41ce27449d9874465d27dc80936e023b53d3e5cc9b7d639770203a8f863299dca79199a4e2a02586630cb46c168ac1b312a666c6da9b6b438dce6757dd458fae6149dda6959a59d5c8f5e5967d3a594925e6eb9ac269471adc5d847655275b64a37066668))) else (if page < 36 then (if page < 35 then 0xe71b2b24882f89c78bde66a2665029e3f9867e3d99b71812612183c9a02673774184075ad84a71d046598758109b665a3611a6e4967905874414025bcd4b87a4546c75ed45a4dacab48930e231a467011e38343a5790e44300cef6ba295d2714753073a6e387003481b653fa4ff0f5c else 0x615174b8f7043196d5bf62fee6158c323338cd47d753306df4ea50ca96646e55739b4c11544bb0ae0cd476704741cbdf0c047180e14b268a0a2631b09421029bbc68b9b550f84f80dbf43ecfec199088c0144af7982dab807f98413910e0d683416284d25100185b8468794077d3e478) else (if page < 37 then 0x885089e73ddc1d5cf80d857849677259d2a614918973d98508ae42a757a09557361cae60be73b712dcd71f5a50e1a1df2f1f4ddef62ba5f89965b5d94b948468cc5230b054ff9a380ba7aa635920b9ab2511d40022d4ac9702066c4ba066f6155aa46c747381111aad95743f263cd6ee else (if page < 38 then 0x60b2419014c6be1afc769174170422743010b3a4cb51e182d1ee8a811edd7016c9a2c9324e32b8d362c29e1146775300cc1a4970c32f1b2a78d5d4a8c086fb39405064d51b7b726c1f92f04bb1964610146ec8c63a4d2cb78d1ce3637210f02b0e5676f04d19b7a6dd01e206716799e2 else 0x297e4a625340190063054982a027047311900d739840b139ed82963801445c5674f0222183027c08912e80ed01de12860ac1f114d02ba11e447a021448712804a31be4f449c30f43))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x60184d839c18553e469d96468ba48ff82ff5238a9c974a9d95669b5600000ce3344cfb3b9ceda51d8b6770746a1a04450f8ae62e660bcabd2e1582e9ea65e712901ce5dccae93b6c2be62ba38734a056334a4748033473001813321cd185060b615e1d4c69f8324ea139a20cb613e0ca else 0xa7669d9a7669d9a7669d9a7644dba76547b76cc45510cc4517085c1b19f86b4775567ca765764a76637061f29d91d0985a972e75d02c187e02105d9a7669d920c938a0abdc47a765b52a765929566e24b13729d9a7669d9a7669d9a76624e202c7ad8b0549e0a429d93e529d99b02427) else (if page < 3 then 0x50155ffa764cfc788e08437fd38e0bbe9d98cba2a1a765dd3a7669d9a7669d93dae9d9a7669d956be7ac786c5218f227bfa76656b623980f992c67199704a66188062a7665aa9011d7e01c1bb78f2637191a18384eb20eba76548a347cd15130a21aa76541a14d9c9a116e9d9a7669d9 else 0x746a9d9843a9d9a7669d9a7669d9a7661467475651a7669d9a7669d9a7669d9a7669d9a766108895a9d9a7669d946f69d9a7669d9a765cc38d48d7ea765f75a766059a7669d9a7669d9a7669d918ea9d9a764ee2a76608560a69d97d469d9a7669d9a7669d9a7669d918fc1d0a766431)) else (if page < 6 then (if page < 5 then 0xa7662f2a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a766299a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a76541c506e9d9a7669d9a7669d9a7669d9a7669d9a7669d982229d9a7669d99cee376a7669d9a7669d9a7669d98441d0e else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d99d8e9d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7646cc) else (if page < 7 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d943629d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else (if page < 8 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a764453a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7660f6a7669d9)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d990069d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9) else (if page < 12 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else (if page < 13 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9))) else (if page < 16 then (if page < 15 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9) else (if page < 17 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else (if page < 18 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9) else (if page < 22 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else (if page < 23 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9))) else (if page < 26 then (if page < 25 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9) else (if page < 27 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else (if page < 28 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9) else (if page < 32 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else (if page < 33 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9))) else (if page < 36 then (if page < 35 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9) else (if page < 37 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else (if page < 38 then 0xa7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9 else 0x29d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9a7669d9))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x25a111d603b01780afb01780ac017ac07602d015de02d015802fb01780b40572908cca42239c06e02f013ee02f013801f380a404e007ce037014809ef014809c00fb80bc05202781030810404304042019008e1010807c0230404201f00ec7c23b1f08cc7c2231d08cc742236c07601f00df601f00d802ed80ec03a01bb601d00d802fb00e806c0176c03e01d00df601f00e806fe01d00d802e32111ae03700f805eb807c02e007dc03e017003d701b806402f5c032017003ee01900b801eb807c032017dc03e01900be20110068026200f0068026780bc03e00f9e02f007801e7807c01e0079e02f007802e7807c01e00b9e02f008803e7807c02200fbc03e011007cd016807401b3403a011006da01d0088037a01100680166804401a00bb402200d005f402200d005d9024806401324052019004c9014804401324032011004d20190088026900c802400f48044012007,0xa8e0a780a4a0a1d09ef09c20995097f0969093b090e08e008b208850858082907fb07cd079f07890773075d07470731070306d606a8067a064d061f05f205c605b005820554052704f904cb049e04700443041603ea03bc038e03600332030402d602a8027b024d021f01f201c60198016b013f011100e300b50087005a002d0000) else (0x141096d042534108fd0423b4108cd0422340060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e00418208102080c70410204101cc08104072031c1040810407b0204101e80c70410204101fc081fc08203ffe03f01b80bff01b80bc03ffc07e03b017ff02080fc03ffc08203f017ff02080fc06f0407e037017ff02080fc0770407e03b00fc101f80ec05f3b097cec23f3b08ecec2333b088ce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d5d81ec07602bbb01d80ac037ec07602b00dcdc25f37094cdc23f3708ccdc2233603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d6e07701b805edc0ee037013db80dc04e017820310168047880c405e011e204101880be080c405e011c405e029008c101880bc053880bc05a0118203101780b65e12d9784a65e11f9784765e1199784465a11d,0xb7d0b670b510b3b0b250b0f0af90a950a3109cd099e096f0940091108e208b308840856082907fb07cd079f07710743071506e706b906a3068d06770661064b05e70583051f04f004c10493047d04670451043b042503c1035d02f9029502660237020801da01ac017e0150012300f500c8009a0084006e00580042002c00160000)) else (if page < 3 then (0x16108ec081840ba059af8577f817c09e01ffe05f02b813ff817c0b604fc205f027807fe817409a01dba05502680770817409a01dfa05d02d8077081740b601df2059024806708164092019b20550248067c81640aa049b20570248067c81640ae049c205902b8126a2147e2061028804788144092011e2051026804688134092011e20510278047881840a204fa204f02480468813c09a011e205102781369e141a784be9e11fa784469c06e02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0de04f007e7817c09e00fcf02f814409fb409a045006d1026811401b34096045006db027812c017ac0b604f025cf026812c017ac09e04d025db027813409749088f9034816409344092045004e9028812408f9c09e047003e702b813c08f5c09e049023e2815408a005c5032815408b8a04d0228017140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212f,0xb250b0f0ae00aca0a9c0a6e0a400a1209e409b60988095a092c08fe08d008a208740846081807ea07d407a60778074a071c06ee06c00692066406360620060a05f405de057a051604b204830454042503f703c9039b036d033f031102e302b5029f02710243021501e701b9018b015c012d00fe00cf00a000710042002c00160000) else (0x10207f03c8106040fe079038c081fc0fa0418103f81f40f37f0bedfc2e37f0a0dfc2777f09bdfc25f7f094dfc23f7f08edfc2337f088df42e37d0b0df42837d096df4233fc0f605b01dff03d81ac077f40f605b01dff03e81ec077fc0fa07b02dff03e81ec0d7790b8de428379097de423b7908cff03b815c06ffc0ee06701bff03b819c0afe40ee06701bf903b819c0affc0f207701bdc4293710a0dc425f020710378147881bc0da069fe06f02780bff81bc0ce02fde06b02780bff81bc0d602ffe06f035813f881bc09e02ffe07103780bff81c40de04fda06502680b7e81c40da02dfa0710368137e81c40da065f206902480a7c81c40d2029f20710348127c81a40ca049f20710348197c81a40ce049b08506c213bb084bec211f,0x8e508b6088708580829081307fd07e707d107bb07a5078f07790763074d07370721070b06f506df06c9069b066d063f061105e305b5059f05890573055d0547051904eb04bd048f04610433041d040703f103c2039403660338030a02dc02ae02800252022401f601c8019a016c013e011000e200b4008600580042002c00160000))) else (if page < 6 then (if page < 5 then (0xe10608284123c20c1050826784142099048e08284132091e1060828413bc20a104e82470414209d048f0828413a099a104e8264123c20c1050827f8414209f048f0828413e099a104f8264123c20a104f82768413e09d048d0827c13a099bf04f826c12f3e09b04b823efc14209f047d0827c12e08fbf050827c1374209f04d823f7413a095046ee82f413a09bdd04e826c11bba09d04d8256fc17609f04ded82ec13e09bdb04f82741377609f04e826e7c13a09b045f08364142099d904c82541137e0b704f825f5c16e09f04beb827c12e087b704f825c10fae0b704c825f5c132097043db826412e087d704f826412f6e09f04c825ec412208f044e782bc13e08fcf04f823c10f9e09f047822f3c13e091047d0827412208dcd056823410b9a09d0488236b413a091046d6827411a08bad0488234117620a9048822724152099044d48264122089c9048822410f32091044821e040e2061020c081e40c20418103c81c40830207d0308106040fe061020c081fc0e2041,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3fc17e0af04fff82fc16e09fff05f82dc15f7e0b7057827ffc17e0bb04fdf82ec15e09fff05f82ec16f7e0bb05b827ffc1820bf04fff830417e0afc105f82bc13ffe0fb05f82efe817c0bc05d82c815409abe05e02ec1640aa04d00ebe817c0bc05d82c813403afa05e02ec1640aa04d00ebec17609b01dfd82ec15603bbb055826c077f60bf05d82cfec17e0bd05dff83dc17e0b7f605f02e016e0b2053025bd817c0b805b829812c036f705b829c12fee0bf05b825fdc17e0b7053df82dc14e097f705b82cc12f7e0b7059829fdc1720b701bdf82e416e0a7f106082c4153820b10548247c41820b1056e082c415a091f105882b4153820b105682a7c41620af048f883041620aff105882bc153620af0548247c41620af056df82bc14e08fef05f82c415f620af053823efc1620af053f682c415a0a5ed05682ac11bda0ad0558297b41620ad055f582ec15608beb05d82bc157760af055822fac15a0ab045d782b415608be905882a4113620a90528226c41520a7044db82bc14e087e705b82a414f6e0a9053821ebc1520a7043db82bc1520a7,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a2009ca0974091e08ef08c0089108620833080407ae0758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x3841b20d5064fc83641ae0c9e106c835c133f20e106c835f841b20d7064f883841a20c9f1068833c123c20d10678247c41c20d1067e8833c192091f1068833c193c20d106783274419e0cd048f8834419e0cde1068833c19bdc0de068033c1940c60477703781a00cf065031809dde0cf047813fbc1be0cf027e7831c11e04fef067831c09f9e0cb047813f3c1960c7047e8833c11e04fef068833c09fa20cf063813f4419e0cb027ee833418a08ded06e833418ba20cd0628237b41a20cd062ee834419a0c5ed066832c18bba0cd0658317ac19e0cb045ed833c19608beb06d833c1979e0cd065822fac19e0cd065ed833c19a0cbe90648314113b20c90628227a41b20c9062f483441920c5d9068832418b920c70628227a41920c7062ec832418e0c5e7067831c10fae0cf063821f9c1ae0cf063e7832418e087e7067832418fae0cf064831f9418a085022f2835418a045d5066831408bca0c90628217541920c5022ea832418a085cd064831410b820b105081070417e0a1020e082fc162041,0xc0e0bdf0bb00b810b520b230af40ac50a960a670a380a0909da09ab097c094d08f708a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x8083f41f60ed8083f41f60f5fb075836c177fa0fb06d82eff41f60eb05dfe83ec1d60dbff07e83ec177fe0fd07d836ffc1fa0fb075c041f20f506cc041f20f705cc041f20f706cc041f20f7074c041f20f707afb839c1ae0b7ff07b839c1aff20f706b82dfe41ee0e705bfc83dc1ce0d7ff07c83dc1affe0f907b839fc41d20d1058f883b41d20b1f1077839c19ffa0ed06682b7f41e20ed056fe83c41da0cdfd07683ac19bfa0f107683afe41d20c9054fc83c41d20a9f907883a4193e20e90728327e41d20e7054fc83a41ce0c9f1074839c153e20e90738327e41e20e9073c041c20d1050c041c20d9050c041c20dd050c041c20dd068f083741b20a1e106e83641a3c20df06e82877c1b60cf04ff0837c19e09fff070837c19fc20df06d833ff41ba0cd04efe83841ba09de106e833413bfa0e106e8337841ba0d504efe83741b609dfd06e836c19bc20dd06d8277f41c20dd06dc041f20e106cfc8364192099f90708364133c20d90648267e41c20d9064fc83841b20d5,0xbcc0b9c0b6c0b3d0b0e0adf0ab00a810a520a2309f309c3099309630933090408d508a608770848081907ea07bb078c075d072e06ff06d006a106720643061405e505b605870558052904fa04cb049b046b043b040b03dc03ad037e034f032002f102c2029302640235020601d701a80179014a011b00eb00bc008d005e002f0000) else (0xcf062830409e045020f14189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051cd026e48126fc07f7a03db901cd980cec40635e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcb805e5402b1e00f8d006c480261c00f0a0058083e41c20c18083e41e20e18083f41c20c18083f41e20e18083f41f20e18083fc1e20e18083fc1f20e18083fc1fa0e1ff07d83dc17f0107f83dc1bf0107f83ec1bf0107e83d41dbfa0fb06e82f7f41f60ed05efe83ec1ea0ed,0x70806bf06a90693067d06680653063e0629061405ff05ea05d505c005ab05960581056c05570542052d0518050304ee04d904c404af049a04850470045b04460431041c040703f203dd03c803b3039e03890374035f034a03350320030b02f602e102cc029c026c023c020c01dc01ac017c014c011d00ed00bd008d005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x1980c004c0130080018c8060026009004000c7802e813007001d00632017409802400e8031800ba04c0100074018f805b02600f003600c6002d813004001b00633015c09802600b8031800ae04c010005c018fe05602600fc02c00c7802b013007001600633015809802600b0031900ac04c0120058018f805402600f002800c6002a01300400140063e013809803c00700318009c04c0100038018fe07801f80e0013f006401c0090013f806001e0080013f804c01e0030013fe07e02400fc07c0087c02400f00730087f03c012007e0380043f01e009003e01c0021f00f004801e00e0010f807002400f00600087803801200700300043f819809003f0130021f00cc04801e0098010cc04801cc098010e006602400c004c0087f032012007e0240043f019009003e0120021f00c804801e0090010e006402400c004800866032012004c0240043f818009003f0100021f80c004801f0080010f806002400f00400087803001200700200043301800900260100021900c00480120080010cc05d024009803a0086002e812004001d0043f815c09003f00b8021f80ae04801f005c010f005702400e002e0086002b81200400170043e015809003c00b0021e00ac04801c0058010e005602400c002c0086402b01200480160043f815009003f00a0021f00a804801e0050010f005402400e00280087002a012006001400430015009002000a00215c0a804800b8050010f004e02400e001c0087c026012007800c0043801300900300060021980980480130030010c00480100026010,0x11e5119c1153110a10c11078102f0fe60f9d0f540f0b0ec20e790e300de70d9e0d550d0c0cd00c940c580c1c0bd30b970b4e0b050abc0a730a2a09e10998095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000) else (0xf806402a00f004801470032015006002400a3301900a80260120051fc0c005401f8080028f806002a00f004001478030015007002000a3301800a80260100051900c00540120080028f805b02a00f00360147802d815007001b00a38016c0a803000d8051fc0f003f01c0047e00c80380120047f00c003c0100047900c00240100047900ae02400b8047900a802400a0047f80f004f01f00e001ef807802780f007000f78038013c070030007be019809e03c013003de00c804f01c009001ef005d02780e003a00f7c02b813c078017007b8015009e03000a003dfc0f004e01f80e001cfc07802700f807000e7c03c01380780380073e01c009c03c0180039e00e004e01c00c001cf806602700f004c00e6602700e604c00e7c032013807802400738019009c0300120039980c804e013009001cfe06002700fc04000e7c03001380780200073c018009c0380100039980c004e013008001cc8060027009004000e7c02e813807801d0073c017409c03800e8039f00b604e01e006c01cf005b02700e003600e7c02b81380780170073c015c09c03800b8039980ae04e013005c01cc0057027008002e00e7c02a013807801400730015009c02000a0039fc0f804c01f80f0018f804c01e00e6018fe07802600fc07000c7e03c013007c0380063e01e009803c01c0031f00e004c01e00c0018f007002600e006000c7803301300700260063801980980300130031f00c804c01e0090018cc064026009804800c7f030013007e0200063e018009803c0100031e00c004c01c0080018,0x11d8118f114610fd10b4106b10220fd90f900f470efe0eb50e790e3d0e010dc50d890d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09e10998094f091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 12 then (0x7c03300f00730267c03c01980780380133e01c00cc03c0180099e00e006601c00c004cf806401e00e6048fc07803200f80700247c03c01900780380123e01c00c803c0180091c00c80398180091e00e006401c00c0048f806603200f004c0247803301900700260123801980c80300130091fc0f806001f80f0040fc07c03000f80780207c03000f00730207c03c01800780380103f81980c003f0130081f00cc06001e0098040f006603000e004c0207f032018007e0240103e01900c003c0120081e00c806001c0090040cc06403000980480207e03c017407c03800ebc01c00ba0380180075f00cc05d01e009803ae006402e80c004801d66032017404c02400ebf01e00b603e01c006df00f005b01e00e0036f007002d80e006001b78033016c07002600dbe01900b603c012006de00ba05b01c0074036fc07802b80f80700177c038015c07803000bb8015c07303000bbc01c00ae038018005dfc0cc05701f809802ef806602b80f004c01778033015c07002600bbe01900ae03c012005de00c805701c009002ee006402b80c004801766032015c04c02400bbf81800ae03f010005df80c005701f008002ef806002b80f004001778030015c07002000bb301800ae026010005d900c0057012008002ee005d02b80c003a0177c038015807803000b3c01c00ac0380180059f00cc05601e009802ce006402b00c004801666032015804c02400b3c01800ac0380100059e00b605601c006c02cf807002a00f006001478038015007003000a3e01980a803c0130051c00cc0540180098028,0x11ff11c3117a113110e810ac1063101a0fd10f950f4c0f030eba0e710e280ddf0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 13 then (0xf605b00ddf02d806ef81740b7dc0ae017ee057023f702c815ec815408b6c027cc0b7f407a01d8203d00ec101e80b7e80f40770407a03bf203900cf902080e6080e403304072029f203901bf203700cc101c80dfa8057a8096500afa015f404bc80579012e6015e4067d80dc0676809400b680a404b5808e7011ca023aa01d00af4032015cc027b009dc0275009d601b005cb006802eb006802e3805c00f3805c00f3802400f1401a0058a009002c600b8c00b6005e005ed4757e8072ddd86d9d846affe07e03c00fc07c0387e03e01e007c03c01c3e01c00780398183f01e00e003e01c00c1f00f007001e00e0060f007001cc0e0060,0x7b0078f076e074d072c070b06ea06c906b506a10680065f063e061d05fc05db05ba05990578055705370516050204ee04db04c804b504a2048f047c046904490429040903f603e303d003af0390037d036b035903470327030602e602c502a50285026402430230021d020c01fc01e401cc01b4019c0153010a00ce0085003c0000) else (0xc105e8277f417a0bbbd05d82770417a0bbf905c8267e41720a9f906082e7e41720b7b905b82a7041720b7f405e02e01640a404a7a8257d414b4a095f505ede8256f414bea0b9b904adc8296f4173ea0b3b304ad98296f4167720b3bb05b82cea414a085ad05482975412a085d504c82566412a0859d04c82572c15608bcb046822eac11a08b8f046822e9c12e087a7047821f1c112087a7044821e5c1120878f044821f1414a085c504a82171411a08595046821714112085a50448216541120858d04482162c10f1608587042f903a8197e81e40ebcc067ec0e7dc0e7ec0d602bde06b015f7033809f4819c04fbc0d2067,0x78c076a07480726070406e206c0069e067c065a063805ef05da05c505b0059b05860571055c05470532051d050804f304de04c904b404920470044e042c040a03e803c603a403820360033e031c02fa02d802b6029402720250022e020c01ea01c801a601840162014d01380123010200e100cd00b900a500840063004200210000)))) else (if page < 16 then (if page < 15 then (0x1c50728327f01e00ed07503301590007883b01d00d0057d0018008002080f80600208003e41ec0f107282e2800c0040010407803801780838a0cd064fa03041760b705202525c06e01f00c005e02a0135800c205e02e01600a0020bf01fc0f4076037017807d7e04001fc0f407602f00fae008003881b00d00500186f02f814009f04d025b8a04d024fe83d41abfa0f5072fe83e41ebd60cb055fd83ac157de0eb055fd83bc1d7da0eb055f683ac197de0ed075fb839c18fee0ef073f4839c14fd20e7063fb83a41cfde0e9073f2831414bda0e5062f4839418bda0e9072f5839fac1cbce0e5fb06d826fec1b60cbfb06f836f741b609bfb06e836f741b60cbdf06e836fdc1ae097d7063825fdc1ae0c7f706f835f641ae097f706c835f641ae0c7df06c835f741aa0c5d906a8317741b20d5db06bed83575c1abc80d4066032018a084fd05e8277f417a0adbd0568277f41820bd,0xaa10a7e0a3509eb0994094a08e608c3087a082307cc0775071e06c7067e065b0639061705f505d305b1058f056d054b0529050704e504c304a1047f045d043b041903f703d503b3039e0389037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000fb00e600d100880066004400220000) else (0x6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c002065e31a82e8075c08dda0e00306da35783581a805602a6d836183580ad6a0afe09c00e5a82bf8260031cf8e2a0e603372c38b83980cdc58dda0e403270236c83680b5bb0d860da02d6da35883500a9b60d5e0d402a6b03438330099d58e820f003874038b83a80d5cf8e2a0ea0355540450210014004d1065d0640123b483f81f007e03c76907e03e00f8078ed60f803c71419c040e28338181c502701038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9cf8e2fc50ddbc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c0840030012fc08003f81e80ec04f01f5c027c13a09904b0222000e106082f81780b004cf702ec1600af053023b981ac0c8063821a000f9072836018a0b8dc05c827413408c8003e41ec0e506282e38a0cc064027012001c0084001fa0fa07c83701773a03d00f807803b015006a000f907a039c1c20c905c7141ca0cd,0xbc30b910b5f0b2d0afb0ac90a970a4b0a1909e709b509830951091f08ed08bb08890857082507f307c1078f0750071e06df06a0067b06580635061205ef05d905c305ad05970572054d0535051d050504ed04d504bd04a5048d0475045d0445042d041503fd03be0367031e02c7027e024201f801bc0172011b00d1007a00230000)) else (if page < 17 then (0x4001fa0fa07a033418a0bcf9074038419e0c90630223880b3e282ec0778004101f00f007003001780a804c0200077e83d41980c80628213201500980448218109c00cc06402e80c003a8003f41e80f106e02b7301900ba04c00e8031c5066032013809800e00638a0cc06403001500400147141980c806002b808002e9700f806e03001780a805200e8003c41dc0ec06802a78a065026f141f009003c0040014006e2010407fd00dda06a0330193811ac7901980c806282578a0c004c0214080018f107203501a20cf0628212d30270039698130018b5009c04c0070031c507c033019009803c00638a0fc066032018007c0207203501980c505482441130007c03841b80d40680320140098d604f026012e086bb05b82c015e0a6047022fc41a20cf0600284138098ee05f02bc1540a604766027012008d0450213901680a8037011006402e00a0025540050018009a00cc050027012208e0450220109b80bc050027413408ca003000e204101f00f0070020aa8085005001af01600ad0550290119c406082ff8012006a03301900c0010be02000fa074036017007936037819c07c03801b80c802dd58e06071037819009f5c03e01800ba05a02a0132f808003e81e80e206501e6ec357f5638183900fe06f032013f761b0c0be04f00ff4038b81bc09e02fe0068030016009e04e024411c08c01050018008003f81040780370107503681980cb0457203501980c805a02b0150044012b781c80d4066032008b901680ac05401100480140060025bc0e405a02b01500257b011004801400600254404401200500180092d03a00f007003201200531b17e416c036,0x12db1284122e121811f5116b112210d9109010460ffd0fa60f4f0ef80e940e4a0e270dd00dad0d6e0d560d1a0cd00c7a0c550c300bf10b9a0b430aed0a7c0a4009ea0994094b09020893086107f107a80744071206c906a6065005f90595054904f2049b0483042a03eb03ac032f02cb028f022001d60167011d00d3008900320000) else (if page < 18 then (0x10007e83e81e80ec05e4001fa0fa07a0370179f00d906b0350190098e006c83581a80c804c5c028013209604a0222f008003c81d80d0058e006e83681a80cc04e7e03741b40d406602737817c09f04d025811da00b00488238118088ee05802bc1540a60474001e20ee07603a01610007883b81d80e80684b00d803001680a80190007083781b80d80504001c20dc06c0340141d00d8068032418c088d805c026412c09404468028012208e0460223401600a00488238119c20de06e03601a00a08003841bc0d80680282000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e3201300900448218109b00b805002641280888003fc1ec0ee06f02fb7817c0a004f825811d7c0a004f826812c08ede050027c1340960476402a013009004482131814c096047022010fe00e907303901900a8f807483981c80c80545402601200890430213801a20ce0660320121e00d10670330190090fc07803b41d40e40667602f01600ad0520233b01780ad0550290119d80bc05802b41540a4cc056027012008d0427e03c01da0e406602b3c01da0ea0720330159fa0fa07c83701830007e83e81d80dced610007d03d81dc0de03f65e31a850018008001f00f0070030e2832410b0007f83e41e80e706c02e38a0d5057024005c010ed46db06d4600c205701b8080032008e80703bc02000f2074038819c06f0007d03a01ac0760300168093a01b00d00648318189c505b80dff41c20de06e03401820a0b604800d8021940bb056827411c08b8003f81f40dc06c02f016c09a03e,0x122d11e311991150110710be1074102b0fe20f990f500f070ebd0e730e290ddf0d950d4c0d030cba0c710c280bde0b940b4a0b000ab60a6d0a2409da0991094808ff08b6086d082407db07920749070006b7066e062505dc0593054a050104c50488042f03bc0399034202f802d3027c0264020d01aa0161013e00e800b900700000) else (0x12e01f00c005e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800c8003c41d80cf05782477018a0bc04e826810b8a0bc0500274134085b705782a41480910446803141400910470216000e106f033413a0918003f41e80eb05d82b6000fd07d03d01d80bb8003e41ec0f406482e38417009904b0250111b00c105b827c1320888003f41e80ec06e02ee000fd07a037019a0ad8003f41f40f406e02ef8417c09f04d025811de80dc06c0354188094dc05e028013a09a04a6e028013a09a04a02333815c090047822810d800bf05d02d815c09efe06002fc1740b60577b03781b00d7063025a000e106f03701a00a08003841bc0dc06c034230058010006402c008bc05002741340940464041fc0fc07c03c0181fc0f007783a81cc0ae8083f81f80f80780382000fd07a03b01b80bcfe06002fc1740ae04f62029012808c0440217c01800b105702a0121d00b80548298148088e805c02c01520a40447b03b81d00e7063029bb01b80d00668310119d80dc06803341940c4ca055026811c08c045fd03b81d80eb06502abc01800b105602a0121e00c005882b81580a8f006002c415c0ac0486002c415c0ac05402428c06602b0138090047d8068032418c0c40444001f20f607a03a01710007c83d81e80d805c7c83d81e80e806c02e3e81bc0dc06d83281350007f83e81ec0ee06f7e83e81e80ec06e02f2000ff07d03d81dc0be,0x12ed1296123f11e81191113a10e3108c10350fde0f870f300ee60e9d0e540e0b0dc20d780d2e0ce40c9a0c510c080bbe0b740b2a0ae10a980a4f0a0609bd0974092b08e20898084e080407bb0771072806de0694064b060205b90570052704de0495044c040303ba0371032802df0296024c020301b9016f012600dd0093004a0000)))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then (0x73832416e0a90520223b817c0af05502a411d760a004e825012208b8003fc1fa0f406682ee800bb04001040760208c016008201d00c8023781820b704f826411d7a03f01f00f606a02d7f83f41f20e805bc001fa0fa07602e7f81ee0e606b02db9816c0ae054029f9815c0a8053821ba81740ae05602afa815c0ac055822b901580a80528213f81f80fb07502ebf81f80fb075036bf81f60ea06d02eb5816c09804b821b5013809804a8213f01f00f50720353880cf027e0014008203e01e00e006002000880300118008003c81d80b004101f00f004001900b4001e20ee07403401800ae05402400611e03f813c07c02000f80680233a05d01fc0b603e01d80c803b7e03f81d80dc05b02780f807718034812408a03801000640291802480e004001900b0052f008003c81d80e206501c46006e02000c8050022007be02000fa07402d80ec03b1c02e00f004001d00a002e3807b02d80f004001d00a7c839c1b00d006783241117c03e81e80e807103080b6000fd07a03c41b80cd05e4600b003800c8058028008af01800be05a02b013803d5003801800a204e02601229006802c01400920460045e010007903b01d00b0038be02000fa07a03a01b00797c04001f40f407402e00f2dc07e03801bc0d40660274b80dc03e01800bc04c00e9401a007002901300900112803400e006002901300925806c01e00c005a02a0124a00d003801800a40480089400e006002901300900112c03600f006002d0120032f007903b01d00d005801c5e010007903a01a00b0038bc02000f207603a01a007110028008002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e9701b807c02f015009801d2e03700c005e02a013003ae008003881b80d80680185c010007103701a00a0030,0x1467141e13d5138c134212f812ae1265121b11df11a21166112a10ee10b21076103a0ffe0fc20f860f4a0f0e0ed20eaf0e250d9b0d1d0cb90c550bf10b8d0b360adf0a880a3109da0983092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x32e030008197017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c01471607203800c8060cbc0c005d0100075c409404600b004101480640230007e83d01b60bb04eff83f41f20dc05df0235781680ac054e046c306a81680adc08d5e0d702d0152000fd07a03841b60bb8c016006e02000e806402dc406c83541820a48e00f004001d00d00640197e04001fc0ec05e02780dc05fc509d01e807c03c01d80dc0353605b01d807c03801b80c800f3a05d01fc0d603e01e00ec06400b8003f41c20de06c033c19bc50668217b81bc0d0067832812e087cb05702b0157c40608106000e106e036019e0a0027df010007d03601840aa03c97013c07c03001780a804df00e003c01a80cc0640304600b0037010007c0320088e013407802000e80680291c02e00f003e01d00a0032f007f03c81c409203700cca009203801800a404c0248f013c08203700f80680337804001e40ec07402480e220049018008002200e0064ec0f405e02e016c09401abf81e80dc06c035812805519023009802c00e004001e3a07a02f01700b604a00d47408c02600b00380100078f81e80bc05c02d81280354103b01b80d0067023009a3805c01d808003e01d00a4001e20e50678314161b00c1050026412c0888003e41e80d806482a7e81c20db06783341350007883b81d00d0056f883b81d80e807082c3e41c20de06e03401411802c007c032011003df010007d03d0170067780af05682a411808bcc06402d81500360146a83141780a004e826bd81e20e7067832414dfa0f4078838419a0bb8003f41f40d506282ee000fd07d03e419a0bb,0x12b2128d12681243121e11f911ba117b113c10fd1099104f10130fd40f950f560f0c0eb50e780e210dbd0d590cf50c840c2d0c0a0bb40b850b620b0b0ab40a5d0a0709b00959090208ab085407fd07a6074f06f806a1064a05f3059c054504ee0497044d040403ba0371032702de0295024b020101b8016f012600dd0094004a0000)) else (if page < 22 then (0x554009fc838413a09904b7400e283200e405a02b015002400a003554088014009a030010006402200eaa8110027813406002000c80478419e0bb057827c13b55009a011006801ba01bb4047cf8ddb1801c00800320130047803901800b405902b0150090012bb056828013a094045df810007f03e81b80bc03b017d540248044014009aa804f008803c009f20e105b827c13a099aa8110028013c08a0300100044019da8d5e06a0330192aa044009e04d02280c00520200088012aa044009e04d02280c004001100300123005802480e004001900a0047a01bb40fe06f032013fab1c0caa812e037019007c03001780b401c004d5e0e003001680ac054bb050027412808c045f6a357808e2004f02480c0040011003f02357804f811abc0e7da8e074006001fc08203c01c00c00411e02f013c07c02000f80580237e04001fc0e604f01f7603141780ad05502171a03e41e20ee06802bc06c028ed46af03901a80cc064d6205a02b0152000f907083781b80d004cf0235781fc0be054027c780b604f01f00ec04001f00770235781840be054027c4009e0300100044018008e046af03c81840b4059ff07e83e41b00b78f01840b603e01d808003e00ee046af03c81680b2019f006002000e80680280110070030011fa0f907403841b00b8d5c1c5042eae0e2819758835c0b4054d620d403f817c0a804fe800e003501980c8060dd80da06b03538a03900c97ec15c02ec6e0c002065f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051b6c1b405a,0x11ab1193115710d710640ffe0fb50f760f510f390eef0e800e370dd30d940d550d0c0c990c5a0bda0b5a0af60aaa0a1009c4097b095608ff08da08b5089d083907d5078b074206dc0690065e060705bb0557050b04b40468042c03c8037c030102b80293026e023c01f001a40172014d0128010300de00b90094006f004a00250000) else (if page < 23 then (0xe284041f20e106f037019a0a0bf02000fe07603701ac07c03bbf02000fe07d03b01b807c03b9700f8076030017809802200b8f015c09e03e010007c03200e9701b808203e01780a802200e8f017807c03b010007c03a00ee2038010007103000c005e01fe406a03300b404a012005001be81e40e206e028012406001988013c092030014808002200e8003841bc0d806683141412c01d80c005a024008802ef008003f81e40e806801bfe02e812004101e8043f013809002080f4021b80c104e8264119bb00fe05f02a013f9f1c540de04f017f802d813007002080e70010007103701b009e04d02080f8060020dc05e028013a0990466e02800f806002f013008002200e00444009e04901800bc040019008c001c20c105e02e01600af04ffc83d01ce0c905b8267880f9048c001f20f607a03801be0d405c02623803b016808003a019005eb107801c3880fd07a037019a0ad05202337017809d04d02501232e03881ac07c03b01800bc04dac40d4066032757358eb1011eb1009d001c00c004001900b005002200e004554088014006002f0100074022008e201fc0fa020bf01fc0f406e02b813c07c037cbc1c4060027008001ce0468706701fc0be054bf45d109402b015003701800980118d015c0a801b809f1b174415c0a801b809eaa009c01a00a004d7e0480042fc03c41d80bb05500b00518d01820b101700b31a87101600730300103880f90608274132087d620e00305540148044014009d5e0e003f817c0a804f8003e41e80f007203601900b80547c839c1900b005482901300900425540a7044010806e02f013c09a0450180080022004aa8110027812406002000e8046aa006402200a004eb032e8714098048d5c1c50260122f808003e81cc0d803cfe07e03c01c20cf066830013e09d,0x1490142c13c813641300129c123811d41170110e10ac10480ff10f9a0f430efa0eb10e750e360df70dae0d240cdb0c5f0bfb0b970b4e0b2b0aba0a630a3e09da0991092d08fb08e308cb08b3083707c40794073006e40698062505e6059a055b053604dd049e0452040803e303a4035802e7027701d0016a012b00ec00ba00700000) else (0xaa8110027812406002d0100046aa04400a004f01680a40400119701b809e03e01b80bc052011aa811802c00dc0400190050022aa044009e045018008002200fbe047010007d02d80ec04001dbb03f81e40e203b01b80bc053c80b405602a007003001500260010407c03000e806402c00897816006002901300800320089d01fc0d603e01d80b40359e0c905b82bc12c088043ca00d004901b80bc052011ec05682a814009d04d02325004901b80c005e0290124700b803b010007c03a00cbf01fc0fa06e02f01040771c01d808003a014008802f8a13603b010407603700b47009a03b010007403200bbc02000fe07903a016006f7803c81d00e206102480e23805c02080ec03e01d00cc600b005701b80800320148f017808203700f806401dec0ee073833c1920b7054df010007d036015403b1802b8124040019003c700fa04d00e8064023f20d7067832416e09ff906b82ec16e09f01b7b83c41d20d606482da5007903280c00520268c016008201d00c805a3005801b807c03a019f906482a414c0a40444700b804100e8068033cfc1fc0fc03f01f39f83f81e007e03874107803000e0040ba409c04800700219781800900200042e9027812001e0085d204c0240030010ba409e04c007803174813c09c00f0072e9027013001c00c5a706002b808002eaaa0fe05701f805d5541980c002601039f83f01e007c0387c838413a0990447e83e81e20e1066f03011eb12aa04781a805e02a00f804001f00e8038009550220084028013c08a030010004401155025c06e03380f8076030017803800980080037010407c030017809804000ef403e01e00ec06002f015009803400e94046016e06801b80c005202000c8022000fe07d03b01b00b804f01f00ef801b00c005e827813809904b0082fc08003f81d80da06b01f00eff01e00ee06f03501900ac022,0x153c14d61470140c13a6134012dc1279121711b4115010f910a3104c0ff60f9f0f480ef10e9a0e430dec0d950d3e0ce70c900c390be30b990b4f0b050abc0a730a2a09e00996094c090308b9087a083b07fc07bd077e073f070006c106820643060405c505860547050b04cf04b7041d039d031d02a0022401a6013600c600620000)))) else (if page < 26 then (if page < 25 then (0x4700b802000e8068019ac0cba1c502ac001c20dc06c03241400918003f41d80e4066032018a0bc042714180051007e5f0e281963005801c0080032014003eb103c81680b2019c002c010407c03000e80640119701740ae05600afe41ae0b8050027c132094bf40a504280b0051ac425c07b03b81b80c803e01800bc01dac40fe06f03200be5c03e01d80c005e02d013003adc14009f04c822010bac038a085032eae0e2801758197438a0d5d621c507f83c41c20d80648282000f907a039c18e0b88c016009204100e806402397c18a04c02401179f1c5427413605d02d80de03e01e00ec070037dd855408f01780a803e01b808003e00e00255402780bc01e0049b02d80de06701f00e006e032bf45d1076030415402c01463405b02b808203fe7c71503f81bc09f280328114070030014809b1a02d815c0a8013f802d815007002080e7641ae0be050027c11d8d816c0ae03f810407fd00e605c02d81600ae0548293e41ca0c505c02d81600ae054e282e016c0b005702a410b10038812406002000c804401dabc1fc071037819005fabc1fc071037819009fc541fc0fc03e01c40de04ffe05401c40de06401780a38a83f81f807c03881bc05f0007f03e41ca0e106282e016d0007c83d01e00d806403141700a88003e41e00e4066032018a0b80540213ab1c0c1cc0e403301926c12805b01d807c03701800a404c008bc05c01f00f004001f00e806801c00cdc05e01f00c005e026010007c02c00ec005d010407603801900c005401f00ed5408802100a0049018008003a0110074901e00c005a02a012008002200e0065b01d80bc04f01f00dc05201f00c8046aa071025c12c032810405e02d008ed82f01760b205882bc14009f04b76a35785c010007d038813c092030d0030014809804001100700300116e08003f81ac08203b01b80c005f55025c06e01f00bc05a0290070013000e804101f00c806002400e80670008203e01e00a404c02400c80467812408203700f8068032014,0x16cb1681164f15f815871557153214db149c143913fa13a4136512e512a6124211f911c711a21170110a10c01069102a0f900f030ec40e600e070dc80d890d320cf30caa0c610c150bb20b4f0af90a950a4909fd09a4094e08f50891082007a2075606d8065c05e0056304e3046703ea037703070294022501b5014200d200620000) else (0x5d22d4808ae9169c13c02200f5d827c1360860427141f80cc064027008203de806402e01600ad0548260120084bf40ac048010406202f8003e41e80f106c02e01537004001c40dc06502800c3fc1c20de06a830414100071037014009a03c01800b404800c8003f41f20f606c02e32e04b81740ae05601b807c0300076e02f013e09d04c82322004f02680c004001d008803bfc1fa0f1074034019e0b0fd07c83d81e80f10740363f41bc0dc06d832817609fc680b605701fc07f7807c038010007c03201600a0038011780b803e01d808003e01d00a003afc02b0150041018c400c204d01800b40400110074001c20de06a83141410007e83d019a0ad04eeec0e281680ad00070835419e0c5050013e3c06102780f804001f00d003a000f907a032418a0b805002641298d015c0a802080c6000f107703b01920c50585e010007d03c81a00ae038d5c1c5028813c023ab838a0d5e7c06a0330192800c002080f807803701800835707140c2051027f102000c105076b076037018207c03c6b032e87141980c8e2833019009804800600213605b01d807c03b01c00dc04d0007083781b80c906282835707140abac0cba1c5032eae0e2839620050018007402200e0047f03c81c409203701000640280118c01600920290100064029ac0cba1c5002fc83d81ca0e106282e32f871410b97c38a0e5cbe1c506adf907f02d815c04101feb032e871410b740b6057010407f7804001f40f206802c00e3341960c505e02c015a0a4c680ae0560104063dc0e907382c015e0ac047022b0010007f03b01b80bc04101f00f0070020fe07d83bc1b40ba8003f41e80f1068833418a0bcd6065d0e281840a204f,0x1347132212e312a7125011e01194113d10e6109d10200fd60f630f1a0eb60e600e0a0db40d750cf90c8a0c4b0be70b9d0b530b210aca0a6609f509b6095f090808c908a40872080e07cf079f0753071406bd0659060205dd05ab0586052f04c00469043703ee03c903a4037f0333030102c5026e021801d9017600ec00b0004c0000)) else (if page < 27 then (0x4001fa0e506e031417900070836019e09f048f0307801c35881e40d4069024f101b60be050027412808be2813400bc507803801a20ce0487883941700b00548223880f106082838181c80d40660327203141580a8052c001fc0f907a03a01cc0b805b76b07f03f0102041d5c0ce05d02b815809c04801bb57155038a11002780c0040019008e082d81600ae0548217b41620ae055822b8803f00fd54022807402200d003460092037010007c0320148003f41e80eb06e02f22004902080b403a0110074e817403e01e00ec04601a8003fc1f40ee06f02de5806c01e00b4054024008ff03e01ee0e906b7f83841b00d006783041412c02080b405402900e8046000fd07a03ac1960bc8882000f20710248080032008eac7032aa04b80dc06401f00dc06002f0070013d817c0b7053025806dac0cba1c5072f101bc09f04d025811d97c38a0558003f41e80e006783341800b0056827812208e0107141e00e5038013009140060018408203e01d80e0061d58e0655409701b80c804101f00bc05200e0024e817403e01e00ec06400d005e5c05f827c07402ee202fc13f97c38a0cc06475638181bc0c804f017e0010407c03c01c00c005e023010003bab1abc1e007f037819009fc5070835413e0918003e41ca0d706282e3601820b704f82641290007f83e41e80d805bdd004801b80a004f01f00dc05e0290100066aa83f813807e00e55507803300e004cba00900085550640300090040aaa0c00540100051740130018ed45a702d01580a95541fc09803f0062e8027803d74013801caaa0c004e0100039fc0fc07c8300023740b4e022,0x1287123d11f311ce118f1138111510cb1082105210130fd70f730f340ece0e5b0e120dd60db30d670d100cc60c6f0c180bce0b770b3b0ae50a8e0a4409e0094608fd08cb0881085c07b7076d0709066f060b05cc05a90577052b04ae0455041803ce0385033b02ae026f0230020b01cc018d0168012900ea00c500a0006100250000) else (if page < 28 then (0xf7070035017c0a004f825811dbc0be050027c12c0890426282a412208a044cf824411e084ec05d82c015a08c04367827c11e084d006682a414009104702333c12208f04257e2aa804b3c15e08f042450218109940bf05d82b413e08e046022f2f871400b4006001fc082038018007402397c18a071028813c08bec0de06b833c19209904b6c028013209604465f0b8031410007d038819009e0450186b10bf035010007f03e81b80c805402780fbf41f20d106483141831e030817808203e00f805801dac42fc0e406a01fc0f206402a013c08203ed6217e072035010007f03c81900a804f01f7e836c17c0bb059027c075ab816c09e04e02600bc04f02080ec0410007c83d01c20c9054d802800e006002000c805002200e00453819c06e02f013c09a0460077e838419a0c10568246800c0030810407c03c01c00c38a10007c83d01ce0b7059025a5c06702780f806002f014803be41e20e906a033018a084d841c506a7d03b81d80eb067833415597c38a06a03371028008003f81040417e8ba20ac05400965c07101f00bc0540260077802b815809002080c7b81cc0be05b02c015e0aa0547802b815009002080c6000fd07c83ac1b80bcc506082e815c0ad04882165c03e01800bc04600ee0617007f03c00d806802080be200500248104052020008803b2e02cc08203f017fe83e41760b805902901298007f0280104078038018008002200e0046f02dc14009f04d023b0010007f03b01b80bc04101f00c0041fa0ee07603ac1940bb0554e817407a01f00f0076023cbe1c502d015afc07f03d01e40ec06e02080fb880c105702b01500a00486b032e955038a11002780c0052020008e282e01600a90530217f41f20f607403063804d01d808003a01a00cf141ec0b805b82c814c096e283e41e20ec072034019e0b0020f141e20ee0728300160091,0x153014cd1477143b140c13c31394133e130f12ea12bb12991236121111ad1161110b10cf104f0fc20f790f150e880dfb0da50d250cdb0c5f0bfb0bb20b4e0aea0a860a300a0b09b50983093908fa08a3085a07f707ae0764070e06c4065e05fa05bb056504db0492041503bf0368033602d2027b01fb01b20176011f00c800570000) else (0xe7e0fe07c01f80f1fe0fd07c83ac15bfa0f90758370183fa0cd04e8264123fa0db04f8274133c407e836c15409faaa0f006001c0081abc1c00730307d83dc1de0e48003841bc0d80680277ab1c0caa812e037019007c03b01800bc01c004eac7032aa04b80dc06401f00bc0520110024b80fe04f01f00c005e02a00776b0e203f81f8020e200fc05f8d015c0a804800c71a02b8150031008df80560240082031fd07c83d81e20a9fd06682b4152091e806c034019e0c905482281098d015c09002080c6e815500d003b01b80c005a029013008804001d00c8013880f105682a78808003c81a00b00410100067c41700a90530290111c40bc04601000790340184040019a003e01b80bc054029010004401c008ba009c0480104043fa0e106c033c1920a004fdd004f0260082021ba009804801040437401380980208087f41f209c04c81040430006082f01700b705782801230007e83ac1b60cdf904e0240082021e2830010007602080ec06e03000b5d204f0270120041010cb80dc06702780f806002f0148046e902701300900208087601aa0b7050026412dac43880fd070820408397c38a041f907b03d01e20d805c65f0e2827c083d60db05f02ec11603afd07c83c41dc0d006482b758830010007f03701900bc05402080f006e030fd07d83e41b20bb04cf101f40bc050027c12c0860427d837c1ac0d4ba009801b808802e00a0027e03e41e00c102080c00415f806e01900b80280097401820a100e0062e8030414201e00e5d0060828403c018aaa0c804c0120031748aaa0f004c01c00318d8aaa0f005701c005d5541800ae02000babc13e08f0425550600260080018,0x131012d112951259121d11e111a411651133110410ba10200f930f2f0ef00ecd0e8e0e4f0e100dd40d980d350cf60c420c120bae0b650af40a780a3909e309a40965092608dd0879083c0800078f074306d20686063d05f105cc05830551050804b2041803cf036b033c02e3028d0241020201c30184014500f900ad006e003f0000))))) else (if page < 34 then (if page < 31 then (if page < 30 then (0x4001fe0fd07c83b81bc0d706282a7000fe04101c00b403a0110070022c015c09e04101f007c03a0190076b032e87140bc03b01b807c03a019aa8110028012405e02901000440093a09602e80f404101d80bc05a00cd005001800a404802000c804401db80a003e01800bc05a020008802f000a004101f00f00520190088032b80fe07903880f806e02f014803a000f2071032814007803001680aafc08003f81e40bc05b01d80defc08003f81c40b604f01f00eff41c20d706a034019e0c90504f02680f807601f00e806402d1e03f813c07602000f8074023dc0ed07582f816c0b005782a3fc1fa0f9072036c1800b604cd540e204b825002f014804400d4007603000e806402200e005de02e00f807601f00e806401d0007f83f41dc0e406f035017d55038812e04281b806002f0076e01f00ec05e02d01480380190007f83e41dc0e406f035017dc40bf04b810007f03380c005f8004101f00c003a019007801e7813408203700f8074034019fe04f01800bc05402000f806b8a0fe07803800de060027f1427406b01d80dc03e01d9601b009a03001680a403b4005f828410004101e00e2000ff07e83901a80cf05f4001fa0ec07582c015a08c88014008202d00e804401dbc0bb05b828013e08e0427101000790328104060029e201fc0f206502080800290007f03841aa0c5050027afc07f03e818409e03b017dc00f20710360184052011bc01e40ec07103281078419e0bb04f8258123fe0db05d828013e096f906b832413e099048ff83f41f20e706c0327fc1fa0eb0678334155c40a0010407803001078030015c0a804800c65006801780a4022007d506282ec14009f04ec001fe0fd07a036c13bfc0fc07c02040e20418003f41e80f10668276f807d03c81b00b6041fd07582c015e0ad0527083701b00cf04f82476c1820b704f826411da1c19807d02e815803b1c01d8074032011005de00fa079030815c06fc401780b403e01d008f4107803800e0060,0x1683161215a2153314c0144d13dc136d12fe128e121e11ae114a10e6108310210fbd0f5a0ef70e910e2f0dcd0d690d030ca10c3d0bd90b760b140ab20a5b0a0409ad095608ff08a8085107fb07a4074d06f6069f064805fe05b5056c052304da0491044703fe03b4036b032102d8028e024401fb01b20169011d00d30089003f0000) else (0x1da8dda0f003876a35783c00e1da81e00c00380103f419a0ad055029013b0007f03d01c40dc06c02f014007c0308003f41f40e506282f2fc02a0120041018c001fa0fa070036818a0bc04c82579418a0bc05c02c8129dac1f20f407803b01c00d4066030413804101800831b03c41820b101700a30015c09c04c010005c015ba409c04c024002a010bf04b81760b704001fc0dc03e01d80dc06002f0075b01d80dc03e01c00dc064030017809801d780b003e01c008003e01a00c8058029c506682ec15e0ad0488107b81ce0de067833418a09104702341097004001c40ca04f02280c2000f907a039c1c00cf064031c18bdc0e406f035019e0cd06403141600a00488238109e00e005702b00c0041018f402c01520a60447c83d81e80e806c02a79c1c80cf05802bc15a0a9045f602c015a0aa04678030015c0ac05400c6e8046013809801c008002c008cd04f82741239781740ac02080f79f07140d4066ed4741357e5d0e283800d4066030716358197438a0e4cba1c507801c00d4066ea07083781a80d0066032c1900a004c022b781ac0a004f827413008e045fe83841bc0d0064827c13355023c05e02780ec06e02000f804400955029006802c014009e04900880280096a0aaa0900090043ab1c0caa80c004001b80c804101d80e006002f0070013781ac0d006602d814009f04e026012208804270236184781b40d602f013c07c01f00e806401d5500bc05c01f00f003e01d00c8038018004fd07c83c41dc0e806a034019e0c80628212740ee07603ac1940ba01f00f007603700d6002400b004f024810407c03000c804401d6c07603700f806e030017809803e019008e701b80d205e027812408a030010004401d5500dc06801f00e005e02d0148038010004aa812e094019407c03b01b80c005e029008ee02780f807803b01800bc05a02000e802f0010007902b810407c03c01b8080033c504001fc0fa06e02f00f007603700d5e027813407c03b018008003e01d008f5638184b80e206401d80dc06002f00765c05d02b815809e04e02400f40410185e02300b704001e40b003701280800338007f03e81e80dc05e02e010407c030dc05001f00dc05e029010006402200edc05001f00ec05e02d010007402200ec003f81e40dc05e02080f006e020e406b834019e0ca06482bc12e084,0x1a851a531a2119e21999191c18d21893182217d9173216e616901644159f15151499144213c5136e12fd1259120311c7117e111b10df1096103010010fc20f900f6b0f1f0ee00e940e0a0da70d510cd10c510c120b5e0ac70a2d09a00916088b0801077706ed066005d3054a04cd044f03d3035302d3025501d8015c00e000700000)) else (if page < 32 then (0x1c403880c4059c407382f81700b0054829012dfa0fa07a03b01c20bcfd07303901760b0056829358871018008003f81e40e204100e80672f030015009003880c4021780b7052828013a099042eec009f1027407f02d80a803bc403e81e40e406a03301900c2024010007c0320118f01840ae03e01b807c03a01a9600f006002d0118074023c506b82f81700b7059029806dd80be05d82c815a0aa052022c07597838814006002a0060028ba01c40600104043ac4388140060010407c0380105fa2e884b01580a802680f006002a88014009a0300168080022007e200f71a071005c02c0147101fa0c905802b415208abf02000fe07a03c81c407c037017eb10e203e40f8060bf00c105880b0051fc0f806002400ee04001b8043880fa07a02f81780b8052023c11310027813406002d010004401db40d906482671a155038811105601c407802f010007c023c4066832414009d04cff83841bc0d405d827c12208e04271018008003c816008202701000671a050416c0ae05402100dc04f01f00e006155025c072037019009e03e01b80c005e02d009001358955025c06e032013c07c03701800bc0092e037013c07c03001780a8023fe0ef06780c7941780b805902c01520a404682177819e0be05b827c13408a04278030015807001880bc023a00cf058028013a0910430212000fd07d03e41ca0e1062e802c0140097048821e000f907b03a01b1820ad05481072f02e816c0900198043b51bb41e00e004081072c1780b00568290117c507282f01700b005682a7ac1820ad0548107f01e00e005b02040e004101b5d004f026006e017e0465d0e281680ad4007c03001780a804c02000880380198d815c09003881040637e815809003881040638d815c0ac04801040630007e83e41ec0eb06682e013355418009002000480218dc38a0c0e506282f01600ad0465e010007f03c815406e019e203c01c20c004f81c0080015,0x160115d1156d152414ce144e13f5139f1387133d1298123411dd1179110910b01071100b0f980f340f1e0edf0e880e170dd80d990d360cc50c610c320ba50b5b0aeb0a7a09ed094608b90855082607b6075306fd069a064305fa05bd058e054204f604ad0456041a03b70378033902bd0271022501d901750129010400bb00640000) else (if page < 33 then (0x1c4070827c133800be05b828013e099e7e0fe07e03c0102041ff07c83841a80d00668282000f9070833c19a0a08003fc1f20d406782ec15ffa0ed07302b77687101fc0f903f01f00c1fe0f907203781a80c1057f2033c17c0af055029813fc407e83981600ad0467032e815540d40660327101fa0f9070c001f20e106682e0132091e106e835819bc20dd06b0277880f907081f4041f20da06a02dc14009904a7c83681b20998003e41c20dc068033c141f20f107503a6e816c0b38003841bc0d4068032414009dff070837c1a9f80dd06a033c1980be050027c1090007f83e41dc0de06a02ec15fc507883841b80d806a0340141fe0fd07c83b81c80de06a033417e0998003c41c80d0066830415a08cf1077839015fdc0e405f02c015e0a904702135019e0be050027c13408ee406b03501900c505e028013e09d04a7203781a00cf065031815e084e106f835013fc20df06a033f7c1ba0d404bf5039016e0a9053f883bc1c80cfeae072ed47410397f83c41de0e4ff06f835019f0007c83d81d40d8054ff83bc1c80cfe2839819a0af055821bf41c20dd06b7c83841b40d9ef0748390157de0e406782bf7c1a80cf04fed03581a9d40e60725fa2e8871015e02c0146ed07e03c01c008103001078807101880477683f01e00e00408184083f20ea07482a7b503c01800ae04801c0063c4019f6839ff101fe0fd07b0387c01c00c005702a00e0060018f803801800a804801c00c0031,0x10b51085103c0ff00f9a0f500ef90eca0e710e1b0dc50d7b0d2f0cff0ca80c790c4a0c0d0bb70b880b310b020ae00a7c0a4d09dd0979091508980834080507a2074c06cf066c063d060e05df05a30574055c0537050804d9048f0460041603e703b80389035a032b030902e7029b0242021201b9018a0131011b010300c600630000) else (0x31413a091046821b781a80be050027c13a08e04275638197e8aa812e05602a00dc06401f00c005e00e0027103701ac07c03c01b80bc05a0298003fc1dc0de06a02f8136097e406a034019e0c50580280132091ff07083701a80d00608283e01e00e406803341900c105482801320910427883901a80d106282441098a0b0050024411c085e407083501a20c50488212000f906c035c1740b8059f0837817c0bc05b828013e09d045da8048013c05e01200780132e871410a065e106f830413f74013c0900208087d01c80d4066032018a0bc05c02cbf41f40f4078839818a0c1cbc63507d02f01640aa04d00ebe41b00c5050026410bfe0f906f03741b00d4063028013e0960474001f20e106a033c1920a08003e41e20e106f033c13e09dfd07c83c41c80db0678336000ff07e83e41dc0eb06b835019ffa0f9078839019e0cd05dd0018004101f00c004a020aa804f00f803c009ac4ba45550480043a0071429c0e006701b80c806002f014009e00e005f141f00e006701fc0f006002780c0040019008fc03800fe07803781900c004fe806ae0e285381c00ce03701800bc050027803800fbb0aa81c508f017807c02000f806401dfa0f1073038419a0bbbf20fe05701c40de064d620fe03881bc0c97e03880c101600a38a0fe07c83901bc0d706803341800a004f8270122084e406782f81600af05682139019e0bb05802bc13e084ff07883841b00cd0504001fa0f906f83501780b8fd07c83c41dc0ea0678336000fd07a037c1b20d405e4001fa0f707a037c1a80bc8003c41dc0d406803141820a90424001fa0e106a033c1920c50507d83c41d80e407083401820b0f907203781a00cf06682c015a0a9047022fe41e20ee072034019a0c10587e83e41c80af05682a7f41f20e106f8350183fe0fd07c83901a80cf05f4001fa0f406f83581a80bcda06a033c14c09f04e826411c0880426d035019e09f04e826411c0860427c83841ac0d40678274123dac2000ff07e83e81f20ee06f02b7f41f20f106a034019e0c50580213c41c80bb05b82b4153da42000ff078833c15a09103e01e3fc1fa0f907b83c418a0bb,0x185e182217bf170b169c163815c8157214db1485143c13e6138f131f12c612941265122611b6116010fa10b110270fd00f6c0f160ea50e4f0df80db90d7a0cd30c3b0bd80b310ab10a680a1c09dd099e08ec0896084007f707a0074a06f3069c062b05c7056404da0477042e03e5038f033802bb024b01f50182011200c900560000)))) else (if page < 36 then (if page < 35 then (0x11c01e008003a0130067141e00e006603200e00608c015408a038010006402d5502820b60280104076037018008002200e0054001e20ee072834018b74013c09c02d806f8a0810274001fa0f907883841820bbba0554070830414205001e00e00600190088013f41f20e106f03401410007e83c41dc0e406483141820918003f41e20e106f032418a0a08003e41ca0d70628307f01f00f00720380102064020f3f07f03f01f0081020eed07f03c01c0081020c001fa0f907883a41770007e83e41c20d905df142000fe07e83e41c80d4066030417e0b7058028010bbb41fc0f807002040830007e83c41c80d4067832418a0b004276b07f03e0102041c8054024011e0890425d008003f41d80cd05001a009204101c00c005a029010004401d0007c83d01ae0c705c73f07c03c0102061020c001fa0f9077839019a0c5060c001fa0f1072033c19a0b0e7e0fe07c03c0102041e284001fa0f1070833819a0c18003fc1e20ec0680314161a009a03c01c00c005a02a014809b901a80d10678314122084f907803a01b00c102080c32e17e015e0ab02080f72e03e81820af05500dc067a00c506082c013e0910445fa05602a0120041018f203841a80d106783141097e81500900388104063c403880c405fac438817e0be0470100079038016c04001d00cef02f816e0a004f82681337403880c103e81e40e206b030807eaa071025e030014808003a019008f102f20c1e806ed2aa071025c12c01800bc05a01188014006002f016808002200bd625d02aadfa2e887101e202c0146360e2030416202e01600a2f808003e81e40e206101e00b403bc40bf02000fe07902e816fb51abcba0555ba01c407e03801820b10540230038018ba01c407082400420119401a006e030014804400ffa0f907603a01920c1e2035c1820a605002641292c01d80c005a029008802ee807c03b01800bc05a02000e8068023f20f006a83041500410187c83541820a902080c304082021,0x167d163315dc158514eb14a11462143f13e8134e13051294123011e61183113710eb10a110570fa50f590edb0e9c0e530d850d3b0cef0c8b0c340be80b840b2d0abe0a680a1209c6096d091708cb0875082907f9075f07090696062306000580051c04f704ab045203e1038a035802d8028c023501ec0195013e00c1006b00220000) else (0x7f83e01dc0e406a03141820be0578274132084020e5c08003fc1dc0e406f02f813c04101fff83841be0d8068031414141026811408203001000740280110074001fa0f907883b81a00b0ed473f07801c2e807141bc0c105e02ec13a01e00e7e83e41d40d80628304171c508003f41ca0e006a02f01390007e83841bc0c9062828013b0007e83701a20cd062828013b97438a0e0028813c0239701ec0c104b00e806db80bc04101f00dc05e026010007c034011d621c507c81bc0c802fbf00c102080b0051c406082c31a071023c0c1056818405e029010007c03a011bc02000f207302c00e3811abc38817c0bc02000fa0790360186200e0066032009e02f016808003a0110076af08f03800a804f01f00ec04001f00e803aaa011402e00a004d800c205e02c014009a02000ee7027812008f042eae2aa071422004f01800b40400110076ae2aa071422004f01680a4040011cc06282b012008d04544008a030010004401c005ed60ec06e0304102061020e5d0e285381c00ce03701800bc050027812401d0007e83e41e20d106683141798d016c0ae04f027013005e02780e0040008d6065d0e2833c17c0a004f827630037010007c0320140047141fa0f907683741920c105d82b013809a048c001fa0f907383601835503881410100074034019008dd00e203e41c20c0c6c5d10e202c005c0288003f81d80e206e03601780a003e0184001f40e806102d814007602000fe340e2030405c028aa8023ed45550480043b5169c02755022007103080c004001f00c8044014004e205e023008003c818404a02000cfe83dc1ea0ea06d02df811abc0fa06102e815b880300100074028011007002c011bb43880f80700204083abcbf41c407c02bc120081038010406202c01058010006102e01600a001ff006603200c2051027eb00e2833019000580030417c0bc05482801230007e83d01e00e406e03301780acaa805e01f00f007002000f807403201100700132e87141980c8032eb103f817c0a804fd6265d0b8033019008003c81c40dc04f02280c3b81d60de06b034019e0c8047022e000f807883b81d60e406402c015a0a8,0x187317cf174f16f9167b162415f2157f152914c5146113fd13b1136512dc12901251122e1194114a10ca103f0fb20f730f0f0ed30e530de00d970d400ce70c4d0be90b5c0af60a9f0a0709bd0957091808cc084f07df07a007880756073106a4063305ea059e052d04e1044703f003a70368031102a0020601c7018800ee007e0000)) else (if page < 37 then (0x31c16c09804bd540a080f807603801800bc05a02000e8064029bc0d406082f817609f0488213b5837c1a80c105c01f00f197838a0fe05d02b810a04101ff8038016c0ae05402400e006e030014009a03e0180080009f00e00540180082039bf0118054027013009001c005b3019609c0480234109a80cf063827c13a09b0427203841bc0d4062830413e09104201071a04d825c12805b02b815006e02280f807003001780a7781a80c105b827c122084e406f03501a00c5060827c1320910420107c41c20de06483041332803281140700300148022fd02a013004101ce362e884d816c0a801f00e006402f00b72833018a0c105782b41380900427f835018209f04e8238109da81fc0e006603201820af0480204083ab838a0cc0645550e283f81980c803f7101820af054027c1320900427f033019007e028813c023e20ee07503a01c80d006602c015974023009c04c00e0052016008f141f20ea07202f81700b705902bc115e00cc06401c00a204f008f141aa085cba0cc06403140aa0458003fc1dc0e406f035017c0b78003fc1dc0e406f035017c0bbd5e5d02bf15540d40660324001fa0f907883a41a80b0056c001fa0f907882e4150041018eb103f81bc0c804fa701b80bc05902781280920450075380dc05e02781280920450070027fc1c80de06a034019e0cd06302ec16e08e04200da000fd07a03981b80c505e6b12fd16a01800ac04802000f6077037019009e04101f00bc0400120027e837418209d04c8223f41c20d4068030417809d8e017007802000e804f58197438a07203501980b4056e283e41e00e10670334061f20e1068833418a0c102080c23005702380e004001900a4700b604b0208074033d58d5e073e200b4026011b805b810007e03881b00d406803300c005d1801b80a404001f00c8050023fe0ee06a030417c0af050027c108041e283801980c803001578a0e006603200ca060eac7032fc155038a0ce06082040bc04f02680c005e020008f003381980c806281fc0c004f026011407c03001780800320110076b00e283940ab0007f03c41ca0c505802ba5806c01d80c005e02d0066af0e283f81c00ce06603200be0540245fa056027008203d,0x192218f3185917f6179d17371679163015ca1581152b14ae13fa13a4131a12d1127a123b11bb114b10f5107510430ff70f930f3d0ecd0e670de90d930d700d240cc00c5c0c030b9f0b3b0afc0a8b0a1a0976091f083707ee0798074e06e80691062e05d7058d0568053804ad044903cc038203380277019f016d011600bf003f0000) else (if page < 38 then (0x38808103f8107c41d40e405b82c01520a4ed474031b1744aa81c409704b02500f103f81c807c0380180044014004ed46362aa07102820f1070827c1380380180080032011ed46362e8955038812e09604a02300f101c00c0040019008f4031b1744aa81c409704b01e203001400471b15503880f8078827013009003c010407c0200086362aa07101f20f107082400fe07c03c010407d8d8ba25540e204b825011c08c03c407c03801800a404001d00c8052aa071025011801c00c005202000c802ae8155038811e08e0384032011004c001f20f407382dc1538d038809002080c6aa82040fe041ed46362aa8710082031008dd22bf83e013007800c63605702a01200410188047589978ba210007e83e41e20e106f03601a00b803f81b80ce054027810407dfc0fd07c83c41c20c904801e00e00608003f41c20de068033c19a099ba455507c02700f001c8003f41c20de068027c13b0007f03f41f20dc06a82e813b0007c83941c20c504cf142000fd07c83c41c20cde283f41f20f10720340102041018f142000fd07c83901c20d40680280109970c6855407e83e41c80e106002e814207f03e01800b4058027810407c01d00c8012aa03000b004101f00ec06002000e80640238d02fc10007c83d019207f03d01b80ae04f01f55405d02100f405e027813408203e01d807c03bc508003f41f20f007383741a80cc04e81c00c1f20ee05802bc15a0a9047021e000f907203841a80cf0628280109ba0d6062826f2e974038a110066013c0920300100074023974c6c12e08803c01c80b605702a0120070027813407c03001780831b02d815c0a804e01d80dc04101f00f407003701800bc01d974c6c1c509703c01c80ae05402400e004f01f00dc06002fe283c01980c803801974016009d04c824411c084fa07203501980c806102e815800fc40a082000fe076035806b8817e09d02000fe07603580f8035fa0f107603841a00cd05d82c2000fd07083781a0099048de010007f03c819406e02996047009a04502080c005a02a010007402974022009e04e024009e04d0180083f01800ac04e00f405b9e0c905b829813208e043e803341820af0500264122084e283c01aa0700260123901a80cf06282c014009d048d5408881b80bc04101f00c005e02000f80440090007f037019c0bc04101f00f006e0300107083141820b604f026410bbb0ba055408f03901a80c102f010407c01f0074001fa0f9072838418a0c18003f41f20ef07203841b00c5060f6a357955025c06e03200f806002f0168038009c506082dc15e0a90475d22aa050413809001f00ec07003001780b404001900871413e04e,0x1e261df61da01cb81c041b431ab61a0f1975189a181a17a7175d171e16ec1693164715ee14f9147c141813cc1375131112c7127011ff118110720fe50f4b0eb10e190db60d450d160c890bae0aed0a2c09e2098c091d08c6085507f2079b074406b9064605fd05a7054404fa049703fd0373031d0283022c01bb012100d700230000) else (0x55409600f005e02d01480900220099404001f00f107603901c20d006603241820bb05801e009804101800bc05b0007e83c41d80e407083401820bb056f6a3579970aa812e08003f41e20ec06081fc0e4064027810407c030017804401c004aa81c508883e01e20e1066030417807f03c01900bc04f026010407c03c01c00c005e0200088038009f00f106082040fe0410178017c41da08103f8106d415501f00ae04801e009e00f00255408803e01980c803c013c06002d010004401da009e04901c00c0052024010004401d55038a10007e83e41d00cc06403001580a804801fc0c004f02080f806002c01000132f04442000fd07c83a01c20c005601fc0dc05e02080f8070030010554088013c09a0300168080022004aa81c507c03301900c005602a0120078027810407c03001078824410207f020f883a41ce0cc03c0130091ac038a10007883b01a00c005702b008203e01000172e87142fc10007e83e41e20ec074839019808403f813c07d0007c83a01ce0d7064e362fc95502820b605702b015007f027810407c0300070012000fd078833c18a0ad048e362aa02b813c04f00780131a155025c0ae05602a00fe04f01f0038009c08d5e0fd070837419c07f03701780a804f026811407c03c017808003e01d0077402aa047c1c00ce03f81b80c806002f013c09a03e01800bc009d00aa812e07001b80c806001f00c005e02d01580380090006082ec1700b004f8247f01e208103f81065c07f02780f806002f014801f81155038a0c1030013c070030010004401f7e0aa811006082700a0041008803801a009aa811f06701b80bc0500278114060020008803aaa04bc19c06e02f014009e045018008002200ee807172aa044419c07f02f014009e03e01800bc01c004b005702780f807002000f806402800edb46af07c83841b20d402a013c08203e00f807403200ee046af0a704700dc05e02c815009e049022810403a01900755406001fc09e04902080e006002000e8047c410207f0208086000f907a039c1c00cf06383178a10007e83841a80d004881e0082021,0x17d71764167115f314e413a1133e1302128f11f51179106a0f8f0f1c0e5b0e1f0dc90d220c610c170b560aff0aa60a19091708490795073e0702069e0611058404ea0450039c0320026c01ab011e00e2007e0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2473 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10622 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000a21000020200
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10623 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10623 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10623 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10623 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10623 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10623 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10623 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10623 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10623 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10623 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10623 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10623 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10623 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10623 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10623 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10623 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10623 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10623 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10623 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10623 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10623 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10623 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10623 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10623 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10623 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10623 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10623 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10623 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10623 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10623 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10623 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10623 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10623 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10623 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10623 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10623 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10623 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10623 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 41, refAt (2432+i.val)<10623 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2473) : refAt i<10623 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_19 : i<1216
  · by_cases he0_9 : i<576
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
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
          · by_cases he27_28 : i<1792
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases he34_36 : i<2304
        · by_cases he34_35 : i<2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases he36_37 : i<2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10623, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2473) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10623, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2473
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1019008ec459c023b01ab008ec10fc023b11a9008ec1e84023b0cff008ec11ec023b0aff008ec142c023b0d15008ec1304023b04b9008ec1e7c023b0a4f008ec4704023b0e93008ec0d24023b114b008ec041c023b010b008ec1e8c023b1047008ec4284023b08e7008ec4394023b07a7008ec1264023b048f008ec118c023b115f008ec301c023b0f1b008ec3594023b0143008ec04740a7b0b1308e14142e0426050b823e8142e0e02050b83ae8142e125e050b838a8142e11fe050b83958142e2032050b88b38142e0356050b823d8142e0042050b829e8142e020e050b80858142e0212050b80a58142e0b96050b83848142e11e6050b89058142e0d42050b89158142a0b97002102e5c11f40b97070102e5c1d740b97092f02e5c1c540b9708ff02e5c1cac0b97101902e5c459c0b9701ab02e5c10fc0b97047b02e5c293c0b9711c102e5c3a4c0b97034902e5c452c0b97104702e5c42840b9708e702e5c457c0b970d6502e5c20740b970e7102e5c2c4c0b9707f502e5c40c40b971311087d414f6162e053d8109814f608fa053d8380814f60eba053d8497814f60e2a053d847f814f60e56053d880c814f622ce053d8583814f60bce053d83d3814f6149e053d88e0814f61d26053d81a4814f62296053d83d1814f60a7a05cb88238172e214205cb84738172e150a05cb85418172e22be05cb800b8172e1da205c8815fc45cc057f047d015fc11ec057f0479015fc1134057f0763015fc0434057f0111015fc2c5c057f05ef015fc4954057f0cb3015fc480c057f04b9015fc40c4057f081d015fc1e9c057f07f5015fc1e8c2419021381e084432022310190088c459c022306f30088c1d74022307010088c4b6c022311710088c4084022310e9086e4019e25fe0067823d8019e08fa006788b98019e08fe006780758019e01ce0067898d8019e0e02006780768019e0356006789a28019e266a006789828019e25ca006788d48019e1c52006783d48019e0f4a006783d08019e19fe0067857f8019e0406006780ff8019e01c20067823c8019e0f9a006785628019e268e006788728019e0222006780338084e0ec6021380868084e057e021381098172e1a2a05cb85908172e097605cb82658172e0f3e05cb83ce8172e0efe05cb81858172e06ea05cb82ab8172e0f4605cb867e8172e245205cb83d38172e175e05cb83d58172e0f5e05cb89918172e114205cb884e8172e060a05cb88b48172e209605cb81bb83862057f01ff015fc1f34057f0ac5015fc4bfc057f047b015fc11f4057f1173015fc11fc057f131b015fc11dc057f0479015fc05d4057f0177015fc05e4057f0b5d015fc2cac057f0f95015fc4564057f0a77015fc1e9c057f0557015fc1e8c057f079f06844084e25fe021388b98084e08f2021380708084e03fe021381018084e25ca021389828084e26360213899a8084e268a021380768084e01ce021380758084e268e021380888084e00ce021380a48084e0ec6021384308084e15fe021388d48084e1c52021383d48084e0f4a021383d08084e19fe021388728084e0f9a0213823d8084e08fa0213823f8084e03560213823b8084e2622021382e58084e0efe021382fb8084e057e021388ac8084e042605ff840e817fe0f4605ff83d7817fe0f5607a682fbc11ec0bef014902fbc06ac0bef131102fbc399c0bef043b02fbc21840bef0ac502fbc21640bef079f02fbc1e8c0bef07a702fbc1eac0bef0f3d02fbc1ebc0bef0f4102fbc4a1c0bef130f02fbc2b6c189105cb83e68172e158a05cb842c8172e24aa05cb86598172e0bee134a815fc1c04057f0375015fc0c2c057f0557015fc48a4057f0d09015fc4a4c253d0213823d8084e0292021380d58084e08fa0213823f8084e2622021387338084e0ec6021384308084e0f9a021382f88084e0c0e021383bf8084e205e021385388084e263e021389878084e15b611e08088c4bfc022311730088c4b9402230aff0088c46a402230e290088c1ea4022307a50088c1e8402230cff0088c4cd4022313470088c4394022301ff0088c1f340223047b0088c11f40223047f0088c03b40223131b0088c4c14022302030088c0384022304770088c11e4022307730088c1e04022311450088c4564022305f10088c132c022306070088c2074022301070088c04240223014b0088c40bc022307af0088c2d7402230a710088c1eac0223130f0088c1e9c022311cd0088c3bdc022307a308f04019e15fe006788d48019e1c52006783d48019e0f4a006783d08019e19fe006788728019e0f9a006785628019e10b20067823e8019e08f6006782fd8019e0fba006782628019e0f56006783d38019e0f46006783cf8019e00ce01118083804460222021382f58084e057e021382ab8084e02f20d088033c1f3400cf0ac50033c216400cf07dd0033c1eac00cf07a70033c1e8c00cf079f0033c2a1c00cf07010033c06ac00cf043f0033c11f400cf047b0033c2acc00cf02bf0033c117c00cf0c5f0033c31e400cf03750033c0c2c00cf12290033c341c00cf05570033c342400cf118b0033c343c00cf027d0033c498c00cf03850033c412c00cf00670109c408c042710370109c298c0427071f0109c2874042711750109c479c0427021302e5c2c9c23c9006780d58019e10f2006785b98019e008a006780448019e1d8e006788838019e13420067803d8019e23c200678033820da0aaf026d02abc438422d102bf83e680afe158a02bf842c80afe0fba02bf83d580afe0f4e02bf83d180afe0f3e02bf82ff80afe150e02bf823d80afe08fa02bf823f80afe0e0202bf80d580afe269202bf89a580afe011202bf804580afe011a02bf898880afe089e02bf80a580afe0bd602bf83bf80afe061602bf891480afe1a0e02bf815f8155e0b96055787708155e0aae134d813684d3621c21168815fc1f34057f0ac5015fc2164057f07dd015fc1eac057f07a7015fc1e8c057f134d015fc2a14057f0017015fc2ab4057f134f015fc0afc26a30a8309a8c18fc26a1) (ReplayFast.packedGroup 4 0x57f0021015fc1f24057f036f015fc45b4057f03ab015fc408c057f039b015fc4b3c057f01ab015fc46a4057f0e29015fc1ea4057f07a5015fc1e84057f0cff015fc11f4057f047b015fc041c057f0109015fc052c057f1307015fc1504057f0d07015fc40c4057f079f015fc1e8c057f07a7015fc32cc057f0859015fc0afc076b0d2101dac2a84076b12dd01dac0ed4184102bf868380afe0f3e02bf83d280afe0de202bf837b80afe0dea02bf840080afe109a02bf878381fea023b01ab008ec46a4023b0e29008ec1ea4023b07a5008ec1e84023b0cff008ec11f4023b047b008ec2bfc023b0d15008ec130c023b04b7008ec2ebc023b079f008ec40c4023b0107008ec042c023b0109008ec19ac023b07a3008ec4394023b00f3008ec1e9c023b00fb008ec0404023b0cb3008ec2164023b1187008ec2e4c023b0fb9008ec39ac023b0bab008ec2214023b0bc302544019e268a0067899a8019e2636006789828019e25fe006787148019e0f52006783d28019e22e60067823e8019e08f6006789728019e0406006780ff8019e0402006780708019e08ee0067823c8019e01da006783808019e01d60067823f8019e00ce011d83ae80476125e011d847f804760e2a011d8395804760426011d815f80476023a049988a280442023b0213008ec11f4023b0701008ec1d74023b092f008ec1c54023b08ff008ec1cac023b))
def a0 : List (Nat × Nat) := [(51,0x1e20c104081fc08202f), (136,0x4001fc0fd07c83c41c20da06a033018a0c104801e00e0060), (142,0x2aa07141f20d706a03301900c004e02400fe04f026010407c03801800bc040010), (265,0x1fa0f907883b01920c1), (351,0xaa81c508003f41f20f107083781ba0c806001fc09e04c024810407c03801800bc040011), (683,0x8003f41e20e1064831418209f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40583d08101619fe04058046810160196040583e481016080a048383bf8120e20660e208202c4bfc080b047d0202c11e4080b00e10202c080c080b12e50202c2bfc080b11730202c46a4080b0e290202c1ea4080b07a50202c1e84080b0cff0202c4c14080b131b0202c4cd4080b13450202c019c080b02010202c07fc080b011d0202c0234080b07150202c1d74080b01ab0202c032c080b07050202c23fc080b072b0202c4064080b04730202c10f4080b0b170202c1f24080b043f0202c11dc080b02850202c1e04080b0a4f0202c4524080b10cb0202c0cf4080b03490202c40cc080b12cd0202c3c94080b02b70202c276c080b04630202c1194080b07590202c22b4080b06d10202c1b64080b04350202c42a4080b114f0202c0d84080b04270202c37d4080b092d0202c120c080b09a10202c1014092f0357024bc327c0f4d0483823b8120e125a048382298120e0116048382418125e0f46049781ab8125e15060497832e82672090700890241c040409070b170241c38a4090707a70241c1fdc090707ab0241c31f4090706650241c1ebc09070ad10241c2b0c09070ab10241c19740a9d0405821f810161342040581ab810160f4e040583fb81016171e0f3e81abc10dc06af0b2701abc3f9c18810285858b80a1603560285821f80a1623520285871480a160f52028583d280a160f420285867f80a1608f60285857f80a1624aa0285890880a16241e028588c880a1619660285840e80a161ce20285858980a1621ca028583d380a160fea0285881880a160f460285872a80a160f3e0285868a80a16050a0357873380d5e1cd20357873580d5e08760357858f829f2050b01ed0142c020c050b076b0142c11bc050b0e5b0142c2a0c050b0adb0142c2dac0bcd00cb823e8032e0e2a00cb858b8032e0f9200cb821f8032e235200cb87148032e0f5200cb83d28032e0f4200cb867f8032e15fe00cb867a8032e01960285899880a16050a0357887280d5e08be035783bf80d5e0f020357865380d5e143e0357869f80d5e103a0357873880d5e1226035783d380d5e0fea0357881880d5e0dea035783d180d5e1a42035783cf80d5e150a0357880c80d5e1a2a0357856980d5e07260357804180d5e23ae0d068065c2c5c01970aff0065c113c019703650065c0dac019712550065c483c019711910065c32cc0197081d0065c39c4019710e50065c1e9c019707f50065c40c4019707a30065c1e7c01970a850065c345401970ef10065c2b4c019708370065c020c01970acb0065c3f6c0bcd008d858b802360eba008d83e4802360356008d845080236125e008d84a98023610de008d8239802360dae008d83838023606ae008d81b28023606d6008d8714802360f52008d83d28023619ea008d858b80236087e008d88c8802361966008d84388023621ca008d83d38023619d2008d83d180236011a00cb8065810160f3e04058542810161dea0405868a81016002e0d0681abc38a406af07a901abc1e9406af0cf501abc06ac06af043f01abc4cc406af10e501abc0a1406af0ca701abc1ddc06af0d3f01abc482406af046f01abc33a406af0b1301abc07b40ed5028583e480a162066028586c180a1610c60912808ec1d74023b07c9008ec10fc023b047d008ec11ec023b0477008ec0dbc023b12db008ec01dc023b0715008ec0c44023b086f008ec40cc023b0d83008ec218c122500778967801de0f92007781b7801de0eba007780d5801de087e00778714801de0f52007783d2801de0f420077823e801de08f60077823b801de20720077808e801de114200778497801de156a007784a9801de10de0077849d801de0dae0077836f801de088e00778383801de19ea0077822a801de06f200778810801de07ea00778398801de0e660077882b801de13ca00778469801de11ce00778486801de122600778819801de06ba007781e8801de13d600778189801de11520077848e801de1bd600778142801de1c9a00778211801de00ee035781ab8101618de040585d7810160a760405801083c8206af086d01abc21ac06af050701abc120c06af04e901abc052c06af00210782401de1bd600778210801de1c52007783d4801de0f4a0077867a801de0356007788d4801de0f420077867f801de08f60077857f801de0ec6007786ba801de21ca007783ea801de00ee0357856180d5e0cbe0357827c80d5e09ce0357878b821aa00ef00f5003bc040400ef0ad9003bc399c00ef0077024b404760f92011d81b7804762072011d88b680476259e011d821f8047608fa011d823d804762046011d81d5804760932011d823980476080a011d8254804760de2011d837b804760dea011d8261804760e6a011d839e8047622ee011d81898047613d2011d87d38047606ba011d81ab80476117e011d8237804760e4a011d845e804762472011d8967804762046011d83e48047606de011d881c8047622da011d81d580476057e011d81cd804760356011d821f804762352011d8714804760f52011d83d2804760f42011d867f8047608f6011d857f80476023a050b86ba8142e21ca050b83cd8142e0a16053d8036814f6256a053d84d0814f6020200f28285c282c0a1708850285c2b6c0a170083098c4130e0f9204c3823e8130e206604c386c18130e18f204c384738130e122604c3882b8130e0eb20abc8254c1d7409530d210254c2a84095310dd0254c457c21d1049983e48126606de049983ae8126608fa049987d58126613da049987fd812661b0604998679812660e0a0912815fc1d74057f0445015fc195c057f065d015fc33cc057f0ceb015fc0f7c1415011d8967804761512011d83e48047606de011d881c8047622da011d81d5804762046011d81cd804760356011d821f8047608f6011d808e80afe004202bf815f812660fa60499829d812660f4e049986f28126601ea049980808126603e6049984d081266076a04998099812660ed604998237812661cb604998675812660de20c4081dac3294076b0adf01dac18841ab5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcb80468032e25fe00cb80338032e0f9200cb823b8032e06ca00cb81b58032e06de00cb892a8032e22b2081c8046c4bfc011b00670046c1f24011b11730046c06ac011b13450046c4cd4011b131b0046c4c14011b12e50046c46a4011b0e290046c1ea4011b07a50046c1e84011b0cff0046c2bfc011b02030046c07fc011b02010046c0384011b04790046c1d74011b011d0046c0234019700cb0142c10f4050b07050142c23fc050b04730142c1014050b03650142c0dac05090405823c8101601c2040581018101625ca0405897f8101622e6040589828101626360405899a81016268a040580d58101600ce040581008101603fe0405808e8101615fe040588d4810161c52040583d4810160f4a) (ReplayFast.packedGroup 2 0x23b00cb008ec0234023b12ff008ec019c023b07c9008ec4d14023b1335008ec4c14023b1173008ec080c023b01ff008ec11dc023b0479008ec4564023b05f1008ec132c023b081d008ec025c023b0021008ec052c023b0ca7008ec40cc023b08e7008ec218c023b0463008ec161c023b1273008ec0024023b133f008ec19341b39))))
def a1 : List (Nat × Nat) := [(59,0xaa81c508003f41f20f107603841a80c806002400fe04f02080f805e020), (70,0x1f20f104081fc08202f), (101,0x1e20d104081fc08202f), (142,0x3c41c00c804081fc08202f), (351,0x2000fd07c83c41b00d70660320082039), (427,0x6340e2835c17c0b805902b8150027), (474,0x15502200500278114060027010007402200e), (609,0x1c508003f41f60f907883b01c80d006603201800bc05702a0120041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d832e80236011a00cb83b98032e061600cb81e08032e065600cb82d78032e0b6e00cb86ba8032e15b600cb881c8032e01ea00cb87368032e1bca05268046c1f24011b10330046c218c011b0e290046c1ea4011b08d10046c0aac011b07ff0046c2a0c011b065d0046c1e7c011b0d150046c29e4011b07a70046c239c011b04630046c1104011b11a90046c1e94011b07a10046c33fc011b047d0046c11ec011b00cb0046c457c011b008d008ec165c023b0b17008ec169c023b11e9008ec1994023b0c9f008ec0024023b0ae306ce4032e0cba00cb82d58032e021600cb80a58032e001200cb89a18032e1b3a00cb832684cfa011b07050046c1f24011b10330046c2344011b02ab0046c218c011b075d0046c4b3c011b04c3047f4019e25fe006783e48019e0052006789a28019e266a0067898d8019e260a006787148019e0f52006788b98019e08fa0067823d8019e25ca006781018019e01c20067823b8019e08f2006783bf8019e0f020067850f8019e0e7a006788bb8019e0ebe006782208019e0ef6006782348019e06b60067853c8019e0ffe006783d38019e0f3e006789218019e19660067868a8019e10b20067858b8019e230e006785628019e22aa006787d58019e25a2006788b68019e08e6006786878019e0cbe006780338023610de008d81cd802360756008d8683802361f4e008d86f28023608de008d80f981daa00cf07a90033c1ffc00cf0a850033c4cec00cf0bf70033c2ffc00cf0fc902d2400a6268a0029899a800a6263600298982800a625ca002988d4800a625fe00298714800a60f52002983d2800a60f420029867f800a622e60029857f800a603fe00298070800a608f20029821f800a6035600298033800a60f9200298046800a60f9a00298562800a610b200298065800a6004a00298014804762662011d867a80476056e011d808e80a16050a048382028120e20660483822f8120e0f020483869f8120e0f4e048383d18120e0f3e048385428120e1a2a048389a08120e010612868202c2344080b0863048940ade0f9202b7823e80ade08f602b783bf80ade113602b7818580ade22ae02b7881980ade10c609128014c032c0053008d0014c4bfc005300670014c1f24005311730014c06ac005313450014c4cd40053131b0014c4c140053047d0014c11ec005312e50014c080c005301ff0014c0384005304790014c00a4056f0773015bc1dfc056f089b015bc0c2c056f1157015bc40cc056f0441015bc0adc080b08e70202c118c080b03b70202c0cbc080b03230202c0cac080b10170202c1194080b04050241c132c090705fb0241c161c090708610241c35d409070adb0241c290409070083071841016202e04058012810160f9a040585628101610b2040583e4810161c52040583d4810160f4a040583d0810162072040587368101612760405822c810162046040582028120e1a2a048382698120e0926048385d78120e0f3e048388178120e0cba048383358120e0f46048383088120e1586048383d38120e02020483879e8120e1b8207e88202c1014090705830241c147c09070ce50241c19ac090700190241c014c090700f50241c25ac0907064b00794101608f60405832e81016080a048382a18120e1bca0483807c8120e01ea0483807e8120e0202048388e38120e1d36048387338120e106e048386ad8120e0c560c7e8202c1974080b07c90202c06ac080b047b0202c35d4080b01490202c2b6c080b00f50202c01c4080b00830202c4324080b00f30202c3794080b0e9b0202c399c080b09a10202c2fec080b0ef30202c1994080b04e10202c1e6c080b043b0202c10dc080b052b0202c14bc080b02350202c22f4080b035506cb400a6263600298382800a603fe0029897f800a622e60029899a800a6011a00298012800a60196002983e6800a6158a0029842c800a600ce002983e4800a6268a00298982800a608fa00298972800a601c20029823c800a6023a00298202800a60f020029850f800a61afe0029869f800a608820029815b800a60736002983d3800a60f46002983cf800a615060029868a800a61a0e0029832e800a61bca00298983800a601ea00298672817aa004b00290012c009409070021042f410160f92040588198101611ce04058431810161172040583a2810160e92040584688101608820405838281016035604058714810160f52040583d2810160f420405823e8101608f6040582028120e0976048382498120e0ec6048382628120e061e048381cb8120e2072048384978120e12760483896c8120e0dba0483836a8120e08aa0483847d8120e0e3a048385d48120e1b0a048380058120e110a048380328120e17da09a08202c1f24080b10330202c239c080b08630202c22e4080b07450202c1d24080b04630202c2344080b04410202c1c14080b07cd0202c2b14080b08590202c1ec4080b01ab0202c10fc080b047d0202c11ec080b04050241c1f4c0907057f0241c1e9c09070483024bc0c3c092f0397024bc40e4092f092f024bc24ec092f12d9024bc1b74092f06d5024bc1154092f08fb024bc1c74092f0509024bc3614092f0005024bc16f4092f0c41024bc2fb417f5048383828120e08fa0483823d8120e23220483863c8120e26660483855e8120e15b60483821d8120e01060e668202c1d8c080b014b0202c1014090705830241c1974090700090241c4cfc0907064d06ce41016029604058382810160f9204058714810160f52040583d28101608fa0405823d81016061e040581cb810162072040584978101625b20405849d810160dce0405836e810160daa0405892f8101608aa0405847d810160e3a040586c281016260e040587908101609c2040582728101609ea040587bc8101600120405821d83922050b07c90142c1ebc050b0ca70142c3174050b0cbf0142c4954050b07ab0142c29dc050b10e50142c40e4050b11490142c2944050b07a70142c4b64050b04410142c1154050b07a30142c1e7c050b0d150142c3c841a1d) (ReplayFast.packedGroup 3 0x7c90008c38a4002307a90008c1e94002307a10008c40e40023103d0008c39b40023093b0008c0cec002312010008c1164002310230008c37ac002304210008c032c002300f90008c03fc00230011008ec3454023b04c5008ec2ebc023b049d008ec217c023b0fdd008ec006c023b062b063f4032e01e600cb865d8032e0cba00cb892f8032e0ade00cb811a82fa200230deb0008c1084002300f90008c03d4002300ff0008c2fdc002311c70008c1f5400230ad90008c160c002305910008c150c00230d490008c00440197062b063f402360f92008d88198023611a2008d82208023610c6008d8473802361c52008d83d48023608fa008d823d802360556008d83ff802360f3e008d8541802361a2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11801480046011a001182028004611a2001182208004610c6001184738004608fa001180708004608ee001181e080046076e001181978004606460011819580046202e001180088032e22b200cb82658032e0b0e00cb89398032e0b2a00cb840e8032e0cd200cb88e58032e01ea0ac28008c11f40023047b0008c0c2c0023089b0008c1dcc0023) (ReplayFast.packedGroup 1 0x4608f20011899a80046268a0011897f800460f9200118033800462066001180ff800460406001189728004622e600118982800462636))))
def a2 : List (Nat × Nat) := [(8,0x3c41a00c906002040fe041), (18,0x7141f009003c013c05e00f), (20,0xf104081fc08202f), (51,0x3c41ca0d006002040fe041), (70,0xaa81c508003f41e20ec07203401800ad04801fc0f0060027810405c020), (514,0x10007883b81d80d006002b8158090)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14985af805260b2a014982a3805261d720149809f80526217a01498861820da024f07cd0093c2b14024f08590093c0ac4024f047b0093c11f4024f047f0093c1c04024f04770093c4514024f12550093c32cc024f081d0093c3d04024f07a70093c1e8c024f079f0093c3454024f13170093c049c029306e700a4c1b740293075f00a4c21d402930b4f00a4c41140293069700a4c1a9402930c5f00a4c473c02930d0900a4c2854029308af00a4c2b5402930c8900a4c05e4029308b900a4c4c4c0293128500a4c2b0402930a7b00a4c4a3c1f2d012783e68049e158a0127842c8049e08f60127823e8049e08fe012788a28049e1966012783d38049e0f46012783cf8049e1a2a0127892a8049e0562012783808049e125e0127847f8049e08b2012781cd8049e2046012781c68049e1a0e0127809380526150a014989a080526002e014980298052618fe014984b5805260c6e0149831a8052614c6014984258052622ea0149817581e52024f02b10093c1c04024f047d0093c3e94024f011d0093c4114024f0c790093c4604024f06950093c1a94024f0df704ed4047608fa011d823d804760626125a8088c1c040223075d0088c084c022311c10088c22d40223092f0088c1c540223038d00884023614f2008d83d3802360f9a008d82db80236158a008d88a28023606ea008d842c832ca002300290008c4d140023131b0008c4bfc00230e290008c1ea40023047d0008c11dc002304790008c0044011b07010046c019c011b07ff0046c0234023b0a85008ec0aec023b1207008ec2344023b08d3008ec1d0c023b101f008ec405c023b08ab008ec1d54023b06e7086d402360052008d823c8023625fe008d823e80236268a008d80088023600ce008d853c802360f4e008d83d5802360f5e008d840e80236266a008d8714802360f52008d83ff802360f3e008d868a8023608f6008d88b98023608fe008d80758023601da008d898d80236260a008d8972802360406008d80ff8023601c2008d8046804760ee6011d8109804760f9a011d82db804760b5e011d8562804761e82011d82ab8047610c2011d86ba80476021a011d80a4804762672011d859580476262e011d856a804760aa2011d802b80476027e011d809d804761582011d86e480476024e011d8312820da011b00290046c11e4011b12ff0046c11f4011b13450046c0044011b00670046c29e4011b07a70046c1eac011b07af0046c2074011b13350046c38a4011b07a90046c1ffc011b079f0046c3454011b047b0046c45cc011b047f0046c03ac011b00ed0046c4c6c011b13050046c4b94011b02030046c07fc011b008d008ec2c5c023b05b7008ec16d4023b05a7008ec32cc023b0d3f008ec327c023b0c7d008ec32a4023b1031008ec1fd4023b114b008ec4264023b0ae3008ec2c4c023b081b008ec0c14023b0f6b008ec3c7422a1008d80148023608f2008d897f8023608fa008d89a2802360022008d80338023614f2008d83d38023608f6008d88b98023608fe008d899a802362636008d80fd802360406008d80ff802360402008d823b80236228a008d86598023610b2008d85628023622aa008d865a802360e2a008d81c68044200cf077b0033c0ac400cf073d0033c411411a10011801480046268a0011899a800462636001189828004625fe001188b98004608fa0011823d8004625ca001181018004603fe001180708004608f2001183e48004600ce001188198004611a2001184738004610c60011822080046011a00118202800460022011d800480476023a0233899b808ce117202338527808ce061e023383a3808ce0e92023386f6808ce2072023381b0808ce25b202338528808ce066a0233845f808ce11f60233838e808ce117a0dea808ec1f24023b1033008ec1014023b08e7008ec118c023b08d1008ec1104023b0863008ec38a4023b07a9008ec1e94023b047d008ec11ec023b075d008ec457c023b12cf008ec3d14023b011d0119c345404670233011ac1114046b0657011ac1974046b125f011ac2aec046b0387011ac1e9c046b07f7011ac0afc046b0ceb011ac32cc046b1189011ac490c046b1023011ac11bc046b1237011ac461c046b08a1011ac24bc046b1059011ac11cc046b0707011ac09a4046b076b011ac341c046b0d09011ac07a41dc102338561808ce01ea0233807e808ce01fe023385fb808ce046602358539808d617fe023587e4815ea04670bf70119c471c04670b6b0119c2b6c0467058d0119c171c0467063f0119c442404670b1504cc404761c52011d88af804761e8a011d882b8047608ca011d89678047608c6011d83d4804760f4a011d823e8047608f6011d83cf804760ff6011d86da804760f46011d832e804760f4e011d83fb804761586011d8659804762312011d89218047601fa011d80f980476246e011d88c380476167a011d84ce80476265e011d834280476248a011d84e3804760ed6011d83f0804761502011d823980476071a08a08004c118c001307c90004c38a4001307a90004c1e940013047d0004c11ec00130009008ec415c023b115f008ec1194023b0f45008ec047404670ac30119c03f40467014b0119c3454046704b90119c123c04670db50119c1d8c0467010b0119c042404670a370119c2664046704c10119c20a4046704370119c01ac046704230119c002c04670a4f0119c0c3c046710cf0119c1e6c046704850119c37b4046710190119c0c7404670233045e4052e1586014b807a8052e0196014b82c78052e14e6014b85fb82daa023b0b17008ec40cc023b0e29008ec1ea4023b07a5008ec1114023b0657008ec1974023b125f008ec15ac023b057d008ec2aec023b0763008ec1e9c023b0581008ec316c023b10cf008ec3e2c023b03df080c4032e158600cb807a8032e01fa00cb807f8032e17fe00cb82be8032e0b9200cb831f8032e16ce00cb858a82662001305f10004c132c001305870004c49cc001305950004c042c0013014b0004c0024019706690065c2b8c1b39) (ReplayFast.packedGroup 3 0x11730046c11f4011b047b0046c080c011b01ff0046c0804011b04770046c11e4011b047f0046c0444011b008d0093c0ac4024f012700a4c1dfc0293104506624049e08f2012780ff8049e04060127897f8049e2636012780148049e00220127823d8049e08fa012788b98049e08fe0127823b8049e04020127899a8049e268a012780888049e011a012781588049e0f9a012785628049e01d6012780738049e0e02012780768049e089e012789828049e25ca012780708049e024e014988ac805260be20149892b805260996014983038052621820149840e80526020e0149808580526021201498641805260682014981a280526262e01498817805260a22014985ae80526217e0149837380526115e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11188af804461506011187b98044614fa0111832e804460cca011180a58044610de0111838a848ea011b00110046c00a4011b13450046c4cd4011b131b0046c4bfc011b) (ReplayFast.packedGroup 0 0x11183d3804460f46011183cf804461a2a011183ae8044611d201118231804460786))))
def a3 : List (Nat × Nat) := [(4,0xaa81c508003f41e20e907203801a00c806002bc1580a804801fc0f00600278104060020), (8,0xf106802040fe041), (51,0x4001e20ec06803141820af), (70,0xf106082040fe041), (101,0x55407003201800ba05401fc0d0060027810407803801800b4040011), (136,0x65c2fd15502000fd07c83c41dc0ec070032018a0c005802400fe0600278114082020), (142,0xe283941980c105782b4138090)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1398798804e602760139809c80a1602560285808a8333a050311010140c11f405030e150140c1d74050307010140c37640503010d0140c08d40503117d0140c0d0c050303410497408d608fa02358880808d61c2a023586ec808d60e0202358379808d604fe02358910808d6251602358119808d6057a02358881808d6231e02358384808d622b6023586c5808d621da0235815483582046711010119c38540467128b0119c48840467027f0119c3764046707010119c1d74046706f30119c441404670c230119c2c44046710dd0119c0ea40467115d0119c4634046710550119c38ec1b51010d823e804362202010d870a804361bb2010d86b980436244208b28014c0044005312ff0014c07ec005302030014c07fc005302010014c11dc005307c90014c0184005300ad0014c00a4021b0d030267402b60f9a00ad8301802b61efa00ad81b1802b606d212548030c0dc400c303670030c0db422f9002983ae800a625fe002983e4800a6089e00298008800a622e60029823e800a608f600298972800a6040600298100800a601c20029823b800a608f200298014801860ee6006183bf8018606d200618193801860652006182fc801860992006188b0801861d8a0061850d80186119a006187d3801861aea006180868018615c60061840e801860b0a0061880080186088a00618378801860dee006182378018616ba006183d7801860b8200618287801861826006183d58018600c200ad86b1802b6000a00ad8783802b60ab200ad83d3802b624ea00ad8038802b6015a023386ce808ce0f460233860f808ce0cca0233889d808ce086e02338697841b20053075d0014c4bfc005307c90014c113c005302010014c004400530b450014c35ec005311730014c11f40053047b0014c4b94005302030014c0384005304790014c00a4046704670119c1cfc046703430119c45f4046712550119c32cc046711910119c4ac404670ac70119c1e9c046710310119c1e8c04670d250119c1e7c04670d150119c2b8c0467008d0119c052404670a850119c2294046706690119c052c04670d070119c0424046700170119c3ae4046706490119c01fc1329014b83838052e07360d5680a4c1cfc029307a700a4c0234029307a300a4c1e7c02930d1500a4c215c0293075d00a4c1c140293107300a4c044402930a8300a4c19740293010900a4c0e6c029308fd00a4c0524029706f100a5c1bdc02970a7b00a5c390402970d0f00a5c346c0297000500a5c29e402970d9d00a5c25ec0297064d00a5c193c0297066500a5c01040297007100a5c26640297121500a5c29f4029709c500a5c2bd40aa90149858880526184601498810805260e6609668088c1c140223075d0088c1bd4022306c70088c0ef4022312e90088c1bac02230aa10088c457420a9008d83d1802361caa008d87b980236212e0e5c8014c1d74005300110014c4bfc005311730014c11f4005312e50014c080c005302010014c11e40053008d0014c0444005304c90014c45f40053002900a4c0d040293009d00a4c25440b25011183e48044606a2011181a780446168a0111823e8044606c601118659804462322011183d3804460f46011183cf804461a2a011185718044602220149872e805261caa014987b9805260e0a0149884b805260dea0f9c8088c1d74022301270088c1e9c022307a30088c1e7c0223011100844049e0e0e012781cd824ba02130d150084c38dc021301090683404460f4e011183d1804460f3e011183ae80446088a0111832b804460cba0111832f8044614f601118541804461a1e011189748044625a2011181c380446202e011186758044607be01118811804461142011184978044612a6011185238044608e6011183ac804460e0a011183838044604d20111878680446050208ea8046c1d74011b12ff0046c45cc011b07c90046c0d44011b034f0046c0804011b00110046c2d14011b047d0046c4b94011b04790046c1104011b00290046c0d8c011b0cb30046c4644011b07a70046c1e8c011b079f0046c3454011b0ae30046c0234022307050088c24bc0223039b0088c408c022303a90088c38dc02230d070088c0424022304450088c195c02230ceb0088c0f7c14f501098335804261586010989838042601ea01098672817a2011b07a30046c1e7c011b0d150046c1104011b09190046c2a14011b09150046c1bd4011b008d0084c030c021304330084c390402130e470084c437c02130ccd0084c4b44021307070084c1afc02130c6b081f4030e0cd200c385618030e01ea00c385ff8030e267205e88046c1bd4011b07a30046c1e7c011b075d0046c195c011b065f0046c29ec011b0d0f0046c4ba4011b12d10046c0e1c011b10170046c215c011b0ceb0046c2334011b03df0046c0a3c011b10230046c255c011b08a10046c0b34011b075904fe400a60eba00298008800a625fe002988b9800a608fa0029823d800a625ca00298101800a6040200298070800a608ee0029823c800a6099200298740800a622c200298762800a622fa002982f6800a6103a002981a0800a6020e00298085800a60212002983d7800a61142002984a8800a6125e002984a9800a616ba00298571800a60f5600298239800a60b2600298223800a60e0e0029853e800a60a8a0029871b800a6260e0029800b800a6161600298322800a60c920029860a800a603c600298061800a613920029803c800a60ed600298667800a6037a0a968008c4bfc00230e290008c1ea4002307a50008c45cc0023047d0008c11ec002312e50008c080c002300e10008c11dc002304790008c4c140023131b0008c4cd4002313450008c00a4002300110046c113c011b008d0088c1f240223034f0088c0d940223036b0088c0dbc022312550088c2c5c0223081d0088c32cc022311910088c4564022307a70088c1e8c02230a790088c1e7c02230d150088c0444024f04410093c0f54024f02af0093c0aac024f0a830093c4cf4024f065d0093c19a4024f0bfd0093c03d41585) (ReplayFast.packedGroup 3 0x47f0090c0a04024307cd0090c1824024311470090c180c02430f7d0090c3dfc024307b70090c2a7402430a9f0090c329c02430cab0090c32fc02430f3d0090c2a4c02430b5d0090c36f4024310eb0090c1e9c02430c450090c1334024307a30090c4c5c0243079f0090c4c4c0243128d0090c156c0243026d0090c438402430121009cc112c027311ed009cc32b402730b05009cc15240273038d009cc3394027307e3009cc04fc02730123009d4048608fa012183e6804861efa0121854f80486194e0121865f8048621d6012182668048618ba012187bf80486089e0121823d804860be60121892a804861e3a012181cb8048623d6012185b4804860a920121822a80486182e01218090804e6027e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12182a4804862202012183e6804861efe012182ad8048622ea0121886380486251a0121860e80486028201218097804ea005302010014c004400530b450014c35ec005312ff0014c45cc0053047d0014c11ec005312e50014c07ec005302030014c07fc005300e10014c11dc005304790014c113c005300290090c4404024300ed0090c03ac0243) (ReplayFast.packedGroup 0 0x4860246))))
def a4 : List (Nat × Nat) := [(8,0x7882040fe041), (20,0x6882040fe041), (48,0x7141e00d106782440e0060), (70,0x18d01fa0f90720240082031), (86,0xe283e01e00d106781e00e0060), (97,0x15501e00cc06403000fe07002781040700300168080022004), (132,0x2e815501f20f0066032018009c04801fc0e004f02080e006000e), (134,0x1c507c83c01a20ce0608240082030), (136,0x8003f41f20e707082b4152094), (144,0x1740aa80f807803901a80ce060827813807803801b80bc05c02d813c09a04502080f8078004), (147,0x2000fd07a03b01c209d), (164,0x32e15502000fd07c83c01da0e106783301900c506002b412007f03801b80a004f022810407c00e), (165,0x2000fd07a03ac1c209d), (281,0x4001f20f0070834418a0c10540244082030), (282,0x7142000fe07c83c01c20d10608244082030)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1098571804261aea01098085804260c3a0109830f80426193e0109869b8042613a2010983d3802320097039b0025c1e7c00970d070025c18d40097065f0025c19ac00970d150025c38dc009703970025c11640097075d0025c00540097000f0025c26ec0097004b0084c04ac021302850084c03e402130a290084c001c021300050084c3794021304730084c2a0c02130e5d0084c025c02130fab0084c37340213109702d4400560736001583cf800561a0e0015831a800560cbe001588d4800561a02001583ce800561a2a0015871b80056072e001588118005608b2001583ae80056168a00158584800561dfa0015854280056050a0015821280056002a0109800c804260fba010983d5804260f4e0109814780426021202a985f780aa6178a02a98709816fa051f07050147c1104051f0f85004640a160cd6028583cf80a161a2a028584b580a1600a60285855680a16131a028587b980a161b9a1246809dc341c0277047d009dc11ec02770d09009dc007c0277118b009dc31740277061f009dc044c02770c1d009dc45d414cd003b81cd800ee0f3e003b8683800ee0cd6003b868a800ee2046003b81bc800ee08a6003b871b800ee072e003b822c800ee0eba003b86bd800ee08fa003b823d800ee0dee003b8968800ee119a003b8675800ee08de003b83a2800ee0e3e003b81ef800ee202e003b88b6800ee04fa003b8134800ee1a12003b80bc800ee003e003b801d804ee22ea013b8022804ee0086013b87ca804ee14fa013b83d3804ee12ba013b8046804ee14f6013b8542804ee0cae013b865d804ee1dfa013b807d804ee23a60ac0801dc007c00770179001dc272c00770c1d001dc016c007700b1001dc006400770d5b001dc25b4007705bf001dc00ec0277064b009dc191c0149012180148048604020121800880486168a0121897f8048622e60121823e8048625ca012180fd804860406012180ff8048601c20121823b8048608f2012183e6804860c12012188a3804860c06012187be804861efe012183db80486194e0121862e8048619560121865f804861e7a012185ae804861b7a012183d3804860f46012183cf804860242013b83e4804ee2072013b809d80a1608b2028581cd80a162046028581c680a16072e028582a480a160fc6028582fe80a1624aa0285833580a16213e028581bb80a16062a0285821980a16050a028f828980a3e254a028f879a80a3e099a028f82ad80a3e22ea028f857180a3e00320c1c8142c11f4050b07c90142c1f34050b0f7d0142c32fc050b12550142c427c050b04330142c1524050b066b0142c3dfc050b0dbd0142c1f8c050b10390142c1e7c050b0ca70142c2a7c050b028f0142c35f4050b04cd0142c0a140501028f82a480a3e0f9a028f87be80a3e18ba028f87bf80a3e0ab6028f88ba80a3e218e028f885d80a3e00b60bb68142c1104050b100b0142c3dcc050b0e5d0142c40f4050b06c70142c1c14050b0e8f0142c3e7c1021013b83e6804ee1efa013b865f804ee0f92013b881c804ee168a013b8653804ee0f6e013b879e804ee0f4e013b83d1804ee153a013b8549804ee188a013b87bf804ee1956013b85ae804ee18ba013b854f804ee1276013b849e804ee0866013b8120804ee0a26013b809d80a160ab60285813580a1625aa028586fa80a16099a028582a480a160cd60285814080a1608820285880580a161ee60285872e80a16215a0285880e80a1620860285836380a161d1e0285853e80a1605f20285880b80a160fae028582e180a161e9e0285832180a160faa0285874380a16018e0a528140c197c050300f30140c03d41ac5013b83e6804ee1efa013b865f804ee0f92013b881c804ee1276013b849e804ee0482013b8289804ee0cbe013b8219804ee0f3e013b862e804ee1efe013b8863804ee2176013b807d804ee00ae013b809d80a0601e6028186b180a060cd60281868a80a0604ea0548809dc1f3402770f7f009dc3df402770c5d009dc431c02770cbf009dc1f2402771039009dc24ec0277093d009dc090402770513009dc10cc027710bb009dc050402770059009dc016c02770455009dc36f40277060f009dc2a7c0277047d009dc11040277013b0140c0ddc0503032b0140c0cb4050307f10140c3bec050305490140c09d4050304cd0140c402c05030f730140c284405030f530140c0a0c0f35013b8220804ee0f9a013b87be804ee197e013b83e4804ee2072013b849d804ee127a013b8120804ee0a26013b822a804ee1b7a013b8653804ee153e013b87bf804ee08fa013b823d804ee0be6013b892a804ee11f6013b8387804ee0e32013b83f1804ee0272013b82a4804ee0e0e013b84af804ee2016013b87b9804ee1cba013b881e804ee0d8e0c8c809cc27d40273121d09194048604020121800880486168a0121897f8048603fe012183e6804861efa012186538048608ee012188a3804860f6e0121879e804860f4e012183d1804860f3e012188b980486153a0121854980486188a012187bf804861956012185ae80486197e0121862e80486153e01218101804860c06012180fd804860c12012180148048625ca012180708048608f2012188808048601da012180738048601d601218380804862452012182a4804860242013982f9804e624aa013981cb804e6025e013982ad804e6218e01398946804e600ae01398044804e616160139868a804e604fe013986e3804e6108a01398878804e6253213248090c1c04024307cd0090c3df402430cbf0090c48a4024305490090c11ec0243047d0090c11fc024311010090c36f402430f7f0090c183c02430c5d0090c329c0243044b0090c2c1402430121009cc04bc0273055b009cc431c0273128d009cc015c0273129f009cc09fc02730c7b009cc115402730385009cc0ddc02730513009cc1fc4027306350986404be04da012f88708221a024307010090c48a4024307cd0090c3dfc024304590090c408c0243038d0090c0ddc024307e30090c0484025f026d0097c438411a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1580258005608b6001580ba8005602f2001588b6800561f2a001586848005604da001583d3800560f92001580848005602660015800a8042e001e010b84dd8042e1dde010b80298042e1506010b84bb8042e0dea010b8690802320097039b0025c1e7c00970d070025c00ec00970d0f0025c18d40097065f0025c19ac00970d150025c408c009703790025c114c00970e370025c0e5c0097047d0025c1c54009704590025c1d7400970d7b0025c04ec0097103b0025c45b40097026d0025c1f24009701090025c00540097004b0085c003c021709bb0085c3e54021702850085c03e4021707a70085c001402170de50085c023402170a830085c1bd40f1d010985a28042608fa0109823d8042618ee) (ReplayFast.packedGroup 2 0x4b80908012e0eba004b80148012e0022004b897f8012e1c52004b83d48012e0f4a004b823c8012e01da004b889a8012e1d3a004b83e48012e0e0a004b86a3840f2007703bb0996400562046001582298005607360015871b8005608b2001586bd8005608fa001583cf800561a2a00158683800560cd60015801d800561a1e0015832f800560c6a))))
def a5 : List (Nat × Nat) := [(10,0x2fc155038a10007e83e41e00e106e834012007f038013c08203e), (29,0x10007c839c1ae0c9), (37,0x7e83ac1c80de06302a012008404081fc082031), (132,0x2aa07141fa0f90780300120070027810407c03c01c008002200f), (144,0x7c02040fe041), (151,0x1fa0e106e034018209f), (156,0x29c11c08c01b80bc05b02c013c092045020807403200e), (320,0x357155038a0c0027810407c03c0180080032011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc10084c2a740213047b0084c383402130e0f0084c358c021306350084c01040213013f0084c25cc02130dcb0084c430c23a500e780908039e002200e780fd8039e040200e7823b8039e099e00e786818039e220200e7807683852002b0121000ac00a4002b0201000ac0044002b0b45000ac4bfc002b1173000ac11f4002b12e5000ac0384002b0479000ac1d74002b00150073c042c01cf07a70073c1e8c01cf079f0073c345401cf027d0073c042401cf00e700a4c03ac0293070100a4c1bcc02930e7b00a4c05140293122f00a4c47c40293078300a4c0e040293038700a4c42940293119100a4c491c02930d0f00a4c45bc22d90109823e804260f4e0109813e804260f46010983cf804261a2a010983ae804261af60109823d8042608ee010983e48042620b201098219804260212014988108052612760149822d805262072014981d180526197e0149818780526061601498188805261a12014985638052625620149892380526003e01498818805261a4a014981428052614fa0149837e8052612a6014980a484632050b001f0142c11f4050b047b0142c0c2c050b030f0142c491c050b12450142c21e4050b12d30142c341c050b0f110142c2dcc050b12970142c015c182d010983e48042620b2010982198042608fa010983d38042604fa010983d1804260f3e0109868a804260eba0109823d80426073e0109853080426156a0109849d8042614fa010986878042608aa010981c1804260cca01098963804260cbe0109808480a1615860285868380a161e420285807a80a1601ee0285807d80a1625aa028588e380a160aaa0285850880a16139602858027820da04fb07a3013ec397404fb008d013ec1c141afd010b800a8042e0242010b83ae8042e0052010b81008042e0022010b85a28042e0f62010b86bd8042e0f66010b897f8042e1c52010b83d48042e0f4a010b88b98042e08fa010b89728042e01c2010b823c8042e0f56010b869f8042e18b6010b86498042e193e010b863e8042e1952010b83d78042e2596010b85638042e1566010b82198042e2062010b86928042e0096010b855a8042e1276010b81c18042e06f2010b88108042e22ba010b83848042e0fa6010b83f98042e1c72010b84a88042e202e010b87a28042e028a010b83e48042e0216027d83a3809f6063e027d862b809f60f36027d836b809f6088a027d8378809f60dea027d847e809f6226a027d8239809f61586027d899d809f603e6027d8565809f6165e088480a2c0484028b001100a2c4bfc028b117300a2c11f4028b047b00a2c03b4028b047f09114042e1c52010b83ae8042e168a010b869f8042e08fa010b86498042e18b6010b83848042e12a2010b87a28042e1c72010b880b8042e1e7a010b86bd8042e0f56010b83d78042e158e010b88188042e0fb6010b83ec8042e18fa010b83d98042e0fe6010b86548042e1a4a010b85598042e08ee010b83e48042e0662010b881e8042e122a010b86d88042e0262010b85ac8042e1586010b80f98042e02160145837a80516201a0145858780516121a0145836f8051608de0145847e8051608e6076a8098c1f24026308890098c1bc4026303dd0098c2434026307490098c1d0c026303610098c37d40263092d0098c0b4402630a4d04214042e03e6010b807a8042e168a010b86548042e0f56010b83d78042e1af6010b85638042e2062010b86928042e1926010b87de8042e0fee010b80ea8042e165e010b84428042e1b1a056c8025c42540097103903e4400560242001583ae80056005200158100800560022001585a2800561af60015897f800561c52001583d48005622e60015823e8005608f6001589728005601c20015823b8005608f20015838a8005607360015881180056071a001581cb800561c6e001582298005606f20015800a8012e0f46004b83d38012e0f56004b869f8012e1926004b864f8012e1952004b879e8012e1966004b87ca8012e0f5e004b83ee8012e2596004b86e68012e0cde004b80ba8012e074e004b88188012e0fb6004b86928012e0c22004b801d8012e202e004b83f48012e0276004b84008012e187e004b80df8012e0556004b80258042e050a010b82128042e0262010b8085805160e02014583798051625120145813e8051606060145813680516060a014584eb805160552014583758051613c20145883983aea0217047b0085c1f240217028f0085c042c028b00f500a2c03fc028b01450158c2c34056304890158c124405630ec1024d40aae0e4202ab819183e9a050b02010142c0044050b0b450142c4bfc050b04790142c0384050b12e50142c45cc050b00290142c0484050b00150142c1e8c050b07a70142c34fc050b0f3d0142c408c050b04530142c35ec050b0f950142c19bc050b10310142c1f6c050b06110142c0e5c050b0cb30142c00ec050b07e90142c38a4050b07a90142c0de4050b013b0142c2004050b01bf0142c1d74050b0dcd0142c30fc050b10170142c32a4050b07ab0142c1ebc050b0d250142c324c050b047d0142c1c54050b12cb0142c0e9c050b07dd0142c327c050b039b0142c38dc050b038d0142c1164050b047b0142c11dc050b004b0142c0a140557028f0155c1c04055706f30155c4a240557027d0155c0c0c0557026d0155c0c14055709d70155c0aa4055706eb0155c2784055710730155c2574055708ff0155c1fdc055707590155c271c05570daf0155c078c055701ed0155c4adc0ffd02a9809d80aa6100202a983ae80aa6088602a9887480aa607ee02a9847f80aa61dbe02a983ff80aa6264e02a9803783d8a051f0e290147c1ea4051f07a50147c1f24051f00f30147c042c2401028580ba80a1601f20285807a80a16028a028580f980a16161a028583b580a1609120285833f831fa027706f1009dc0f7c19d5012b8400804ae26560cba8085c405c021707050085c41cc0217095d0085c351c021708ff0085c32140217103d0085c1d64021703610085c24a402170f4d0085c1adc1075) (ReplayFast.packedGroup 3 0x7ab0075c1e9c01d707a30075c1e7c01d701210075c4bfc01d70ca70075c023401d711730075c32ac01d70b5d0075c4b9401d702010075c080c01d704c90075c317401d70ae30075c330401d70cbf0075c3b1401d70e810075c11f401d7047b0075c038401d711010075c03ac0213047f0084c4c4c0213128d0084c042c0213013f0084c358c0213097b0084c25dc0213050f0084c108c021313150084c48ac02130c5d0084c2b8c02130cc10084c042c0213013f0084c25dc021304250084c1bcc021307010084c11f402130e7b0084c47c4021304550084c042416a9010b862e8042e153a010b885e8042e218608368084c1ebc021307ab0084c1e9c021307a30084c1e7c02130c5d0084c2b8c0213))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13f854f804fe0eba013f86b1804fe239a013f8287804fe0b26013f809f80526089a0149866880526160a0149860b81512027f047b009fc45f4027f05f9009fc0e24027f0a1b009fc2b6c0b0901098673804261bea010981c980426211e010983cb804260d6a108c8075c004401d704770075c039c01d700150075c458401d7081d0075c1ebc01d7) (ReplayFast.packedGroup 0 0x4fe18ba013f8571804fe1982))))
def a6 : List (Nat × Nat) := [(10,0x1fa0e104802040fe041), (37,0x38a0fd07c83841be0d4), (115,0xfc04802040fe041), (117,0xc104802040fe041), (132,0x3f41a80cf05e02e013e09d04c8230110084), (133,0x740357155038a14e07003380dc06002f014009e00e), (149,0x6362fc95501800b605702b015007f027810407c03c018008001c004), (152,0x1c508003f81f20f407383781ac0d006503181800ba05b82b8130084), (157,0x2000fd07c83601ae0b7), (159,0x1ab8aa81c508804001fa0f907803800e006002780c0040011), (162,0x1c20cd06082040fe041), (341,0x4001f20d806b832418e0c5)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14987af8052600160149898e846fa027f075d009fc04ec027f06cb009fc1c741b8500eb840e803ae197e00eb854a803ae1b7a00eb83f1803ae0cd600eb8653803ae153a00eb8538803ae0f6e00eb88fa803ae195600eb85ae803ae0f5e00eb83d5803ae18ba00eb854f803ae1d0200eb8308803ae08ee00eb8762803ae0eba00eb823e803ae202e00eb83f4803ae027e00eb8380803ae0de600eb893c803ae1cf600eb843f803ae1a8e00eb822c803ae07ee00eb80758052614fa014982e080526009a0149893380526176e014982ac8052600b601498863842ea027f1017009fc1dcc027f0635009fc19ac027f065f009fc1e9c027f0477009fc3b14027f075d009fc1f24027f0df1009fc0ccc027f00eb009fc1704027f06f1009fc04ec027f03df009fc453c027f0717009fc2434027f103d009fc0d84027f08bb009fc16cc027f0755009fc3964027f0a01009fc164c027f0c8b009fc29f4027f127d0079403ae079200eb80df803ae01d6013f8500804fe14fa013f8321804fe138e013f80f88272201d704730075c0fdc01d707550075c1dac01d70a7d0075c07c401d7004d07914039e25fe00e780088039e08ee00e788b08039e103a00e7865f8039e194e00e7854f8039e024200e783ae8039e002a00e780148039e08fa00e781018039e040200e7823c8039e0dee00e780758039e1c7a00e78073804fe20b6013f854a804fe119a013f8675804fe229e013f838f804fe07b6013f8392804fe202e013f809f805260ee60149845d8052604220149846e805261bbe014983708052604f2014987b8805261a8e014983e4805261cde014986f880d82027f06f7009fc416c027f0ceb009fc1c94027f00eb009fc45f4027f08f3009fc3a94027f0e7b009fc2e141b5500eb837b803ae0eba00eb823e803ae1cf200eb8137803ae0d7e00eb8664845f201cf12ff0073c004401cf04770073c458401cf04570073c333c01cf01210073c1bdc01cf081d0073c1ebc01cf07ab0073c1e9c01cf07a30073c32fc01cf0ca70073c2a7c01cf075d0073c005401cf00290073c45cc01cf047d0073c4b9401cf01fb0073c080c01cf01ff0073c080401cf00e10073c11e401cf05450073c38f401cf00e70075c110401d700e90075c03b401d707c90075c37c401d710f50075c099c01d705590075c205401d704250075c03ac027f013f00a4c405c02930e3900a4c0cdc0293117d00a4c0e24029308cd00a4c286c0293032300a4c335c02930cc700a4c1c14029310a9081e404fe153e013f83e4804fe1be2013f8220804fe0f5e013f83d5804fe0f4e013f83d1804fe0eba013f85a6804fe25d2013f892a804fe1a720cd68075c207401d70c5d0075c431c01d7066b0075c32ac01d70b5d0075c11dc01d70ec50075c170401d701c10075c313c01d7003f0075c016c01d700b10075c07a401d70bdb0075c029401d70b2f0075c173401d706470075c11cc01d70a3b0075c11640f0d00e782a28039e0cd600e7871e8039e08ae00e786678039e103a00e786538039e153a00e785388039e0f6e00e788fa8039e195600e785ae8039e197e00e7862e8039e153e00e7823b8039e1d8a00e787408039e0eba00e787148039e0f5200e7823e8039e01ce00eb8226803ae072200eb871c803ae160a00eb84a8803ae202e00eb83ec803ae0b2600eb8075804fe0f92013f86f8804fe027e0149807e8052603e6014980a4808c60b8202318597808c608e6023180ea808c6140205cc80a4c1bdc02930c5700a4c0f74029312e900a4c24340293058500a4c118c0293074900a4c19740293063f00a4c28dc0293099900a4c18840293042300a4c1e6c02930231045e404fe1586013f865d804fe0cba013f82e0804fe25d205848075c1d7401d709510075c1bdc01d7081d0075c1ebc01d707ab0075c1e9c01d707a30075c1e7c01d712790075c09e401d712650075c46dc01d708a30075c4a6401d705590075c387401d713270075c4a3401d7008906744039e0a8a00e783358039e1c7a00e7822b8039e199e00e783878039e0dee00e7840e8039e0f5e00e783d58039e0f4e00e783d18039e0f3e00e786538039e153a00e785388039e0f6e00e788fa8039e195600e785ae8039e197e00e7862e8039e153e00e787408039e0c2200e7823b8039e1d8a00e783ae8039e1c5200e783d48039e08fa00e7823d8039e22fa00e782fc8039e071200e784ac8039e119a00e7850d8039e08de00e782318039e077600e782c28039e13d600e783f48039e022e00e78073803ae08fe00eb8380803ae24f200eb813c803ae24ca00eb871d803ae0ab200eb82d9803ae264e00eb899084a3201cf065d0073c1f2401cf00f30073c37c401cf0a230073c10dc01cf006b0073c4a6c0f35001580908005600220015897f8005622e600158972800560406001581008005601c20015823b8005608f200158073800560eba0015800a803ae099200eb88b0803ae103a00eb83d7803ae194e00eb865f803ae0f5600eb83d3803ae011a00eb8075804fe0292013f809f80a1601ea0285814280a3e0a8a028f833580a3e1bca028f814080a3e1976028f832e80a3e0a1e028f82e080a3e0b0a028f813e80a3e25d2028f880b80a3e1c72028f88be80a3e07120a1a8142c2074050b013f0142c078c050b00570142c32fc050b0ca70142c1d74050b02850147c143c051f02810147c19a4051f06650147c164c051f05cd0147c3344051f0a6b0147c2574051f117d0147c2a54051f003b080b40a160e0e0285840e80a161956028585ae80a1618ba0285857180a16197e0285823b80a161d8a028583ae80a1604c2028582ac80a1615820285862780a160b820285813e80a1608ae028581c980a16199e0285847e80a160cf20285823981daa04fb105b013ec04ec15290261835f809860dee02618130809f61cee027d863582a520293081d00a4c1ebc029307ab00a4c1e9c029307a300a4c1e7c0293043300a4c390402930e4700a4c437c029306f700a4c39dc029306bf00a4c31ac1529) (ReplayFast.packedGroup 3 0x1c10108c406c042305590108c45d418010149809f8052607b60149840e80526089a01498582805260a1e014982a2805260c6a0149833580526153e0149865f8052613ae014983d7805260f56014983d3805260f46014983cf805261c7e0149832f8052618ba01498653805260eba0149822a805260e2e0149838c805260382014986c4805260292021181de8084605b2021182c28084624f602118650808460ab20211802c80846218e10ba80e0c1f2403830df100e0c40f40383036100e0c1d0c0383090d00e0c1bd40383100300e0c3ef401e50149837e805260f46014983cf805261c7e01498287805260cbe014983ae805260de6014986c4805260dd6014981de8052613c2014982c2805260572))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81d00a4c32fc02930a9500a4c0f6c0293073900a4c36f4029307e300a4c113402930b0500a4c143c0293054500a4c18d40293066b00a4c1ebc029307ab00a4c1e9c029307a300a4c1e7c02930e3f00a4c197c02930ca700a4c2a7c02930ec500a4c1d74029309db00a4c04fc029305c100a4c0524042311b70108c3e9c042307c90108c1d1c0423) (ReplayFast.packedGroup 0 0x293))))
def a7 : List (Nat × Nat) := [(10,0x4802040fe041), (115,0x1fa0e004c82040fe041), (117,0x376155038a10007e83e41e00e607003681a00cd04881fc0f8078038018009e04101f008003a019), (159,0xe284001fa0f9073835c1760b7), (164,0x376155038a10007f03f41f60f9078039c1c00da068033419409c04c02440e006002f013c08203e), (224,0x18d038a10007c83d81e80f007383901c00de068032818c0c005b0244108070037018009e04101f00f0070020), (304,0x1bb01fa0f906a027c13a099), (318,0x37604001fa0f906d035016e099)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b8219801ae2202006b8721801ae0f92006b880d801ae207a006b848b84a52006f0593001bc19a4006f07a7001bc1e8c006f0cd7001bc1614006f0477001bc3b14006f00370035c118c00d7113d0035c3e9c00d707c90035c03cc00d7071f0035c40f41f790037831f800de0cd2003782e0800de0c020037857f800de2282003784ce800de08760037807e800de03d600378045800de016600378561800de0ed6003787dd800de014e00378239800de227205b28001c0804000700110001c080c000700e70001c143c000704770001c45840007081d0001c1ebc000707ab0001c1e9c000707a30001c1e7c000712ff0001c329c00070a9d0001c29c400070cbf0001c317400070e810001c1844000701210001c1d74000700150001c00a4000711730001c11f4000712e50001c46a4000701fb0001c07fc000700e10001c11e4000705450001c38fc000700eb0001c45f400070003001bc2a54006f08f3001bc0df4006f003b001bc48bc006f013b001bc286c006f07e9001bc1b5c006f0705001bc1bf4006f05c1001bc35a4006f0585001bc335c006f0593001bc29f4006f0463001bc01a41ca5000380088000e0402000381018000e08f2000380708000e03fe000380fd8000e25ca0003897f8000e22e6000380148000e02420003800a8000e08ee000388b08000e01ce000380758000e0bf2000388be8000e0a1e000382a28000e0c6a000383358000e103a000383d78000e0f56000383d38000e0f46000383cf8000e1c7e0003832f8000e1956000385ae8000e194e0003854e8000e14e20003865f8000e18ba0003854f8000e1d02000383088000e1d8a000383ae8000e08fa0003823d8000e08ae000383878000e199e000380988000e202e000383f48000e07ea000380de8000e022e000380a48000e0382000383e48000e0006003786d5800de0f0e0037836b800de0dbe00378382800de14fa003784ac800de0b26003784f5800de00360037801b801ae01e6006b807c801ae01fe006b80f9801ae14b6006b8950801ae016e076a801bc335c006f0f55001bc211c12c5000386f88000e202e000381fa8000e0e1e000382fc8000e0c6a000383358000e0cbe000383ae8000e08ee0003822c8000e0e4e00038001800de11fe003784f6800de0dbe00378382800de12b2003782c9800de13d60037800d800de12d60037807c800de15860037866b800de1eaa003784238258a000706350001c19ac0007075d0001c1d3c000710730001c0d84000705930001c0c84000703190001c006c00070a1b0001c1e6c0007096b0001c161400070cd70001c00dc000700030035c3b2c00d7006b05134070625fe01c180088070608ee01c188b080706103a01c1865380706026201c1880b807060e1e01c1810180706040201c1823c8070601c201c180ff8070603f601c189728070622e601c1801480706024201c1800a8070601ce01c180758070622fa01c183d7807060f5601c183d3807060f4601c183cf807061c7e01c182a2807060a1e01c1854e8070614e201c183db8070623ea01c186558070616ba01c1865f8070618ba01c1854f807060eba01c18076807060de601c1893c807061eda01c1873d8070612b201c188398070608b201c183968070613d601c188dc8070624ce01c1853e807060ab201c1886383b5a0293033700a4c1ca402930e7b03e4404c625fe01318008804c608ee013188b0804c608ae01318667804c6040601318100804c608f201318070804c603fe013180fd804c625ca013188b9804c6005201318090804c6002a01318073804c601d6013188be804c6103a01318655804c616ba01318653804c61d8a013183ae804c60e72013180a4804c6026201c18394807060e6201c1847e80706114201c1838282292029312ff00a4c080c0293001100a4c08040293047900a4c0384029301ff00a4c07ec029312e500a4c45cc0293002900a4c04840293001500a4c11dc0293116100a4c039c029300eb00a4c45f4029303bb00a4c1ce40293050f00a4c15140293063500a4c2074029307af00a4c1eac029307a700a4c1e8c0293079f00a4c38fc02930ca700a4c2a7402930a7100a4c1edc029311f500a4c32ac02930b5d00a4c32fc02930c5d00a4c1d740293047d00a4c03b402930f6d00a4c46dc02930d8900a4c22940293045500a4c0cb4029303dd00a4c0ae4029305c100a4c44dc02930bd100a4c15640293005900a4c431c217501318387804c60a8a01318335804c60f5e013183d5804c60f4e013183d1804c60f3e0131871f804c60a1e0131832f804c6197e01318653804c6153e013183ae804c608fa013183e4804c61be201318981804c60262014984ac805260dae0149837880526212201c08098c1ebc026307ab0098c1e9c026307a30098c1e7c02630e3f0098c1d74026303dd0098c1d2c026303610098c0e94026310a30098c373c026306fd02e6403ae103a00eb83d7803ae0f5600eb83d3803ae197e00eb8653803ae153e00eb83ae803ae08fa00eb823b803ae0ee600eb8075804c60e1e0131871c804c611f20131880b804c6236e013183e4804c60662013187ac804c602620149843f805260dae01498675805260e8a08cc8098c1f2402630df10098c1c3c026305450098c19ac026307a30098c1e7c02630e3f0098c143c0263065f0098c3b140263075d0098c0fe40263072f0098c40f4026303610098c04c402930e6f00e0403ae103a00eb83d7803ae0f5600eb83d3803ae0f4600eb83cf803ae1c7e00eb82a2803ae0a1e00eb8655803ae16ba00eb83ae803ae08fa00eb823b803ae01d60149839c8052602920211819e80846067e021184a98084613b608a080a4c207402930cbf00a4c2a54029303db00a4c15140293066b00a4c1ebc029307ab00a4c1e9c029307a300a4c1e7c02930e3f00a4c143c0293065f00a4c329c02930a9f00a4c3b140293075d00a4c11f4029301490108c21fc042306cf0108c1b5c042307010108c453c04230ceb0108c2d240423071d0108c370c0381) (ReplayFast.packedGroup 3 0x69853e801a6168200698419801a603e600698516801a60cca00698372801a6086600698139801a6087600698079801a60882082c801bc1c1c006f050f001bc197c006f081d001bc32fc006f0dbd001bc32ac006f0b5d001bc329c006f0a9d001bc29c4006f07af001bc1eac006f0c5d001bc2a7c006f0e81001bc1844006f0477001bc3b14006f075d001bc11f4006f1017001bc1fa4006f122f001bc351c006f039d001bc0e4c006f117d001bc17e4006f07e3001bc2a54006f037d001bc04ec006f02ab001bc286c006f05c1001bc1614006f01bf001bc01a4006f00370035c257400d70a7d0035c271c00d701ef0657400de0a1e0037832f800de0f4e003783d1800de0f3e0037823e800de006e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x698653801a6153a00698538801a61d020069839c801a60fb200698383801a60f5e006983d5801a60f4e0069865f801a61b7a00698307801a608ee00698762801a60eba006988be801a60bf200698960801a6007600698092801a611fa00698497801a6231a0069854a801a60fe200698239801a607f200698399801a608ce0069810d801a6258a) (ReplayFast.packedGroup 0 0x1a6103a))))
def a8 : List (Nat × Nat) := [(1,0x1fa0e004e02040fe041), (27,0x1bb0aa81c508003f41f20f007303801a009d04c02440fe070030013c08203e), (52,0xdd81c508003f41f20f0073838019809d04881fc0e0060027810407c038), (164,0x38a0fd07c83ac1b60cb)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43823e8010e04d60043881d8010e24d60043895e81f220067054b0019c1454006706350019c197c00670b450019c1ee400670f7d0019c329c00670b9b0019c1edc00670f3d0019c1e9c006707a30019c1e7c00670e3f0019c19ac00670cbf0019c317400670a9f0019c3dfc0067055d0019c431c006710bb0019c016c006700590019c0504006700370019c333c0067121f0019c00cc0087130d0021c336c008709c30021c1154008704230021c17d400870b050021c3b8c00870a3d0021c3724008705cf0021c10b4008700430023c40e4008f0df10023c26dc008f07d50023c24ec008f10170023c0a64008f033b0023c1164008f091d0023c10941e4d0037831a800de0cd60037823d800de22ea0037890e800de147a00378582800de246a01388001c0054000701210001c00a4000702010001c004400070b450001c35ec000712ff0001c45cc0007047d0001c11ec000712e50001c07ec000702030001c07fc000700e10001c11dc000704790001c000c006f00370023c011c00d7070b0035c1c3400d704510035c32fc00d7030b0035c348c00d70eb10035c316c00d70ab30035c183400d70ac70035c464400d712b10035c10cc00d702750035c09ec00d707a70035c40c400d707a30035c349400d7079f0035c343c00d70d090035c341c00d7065f0035c431c00d7066b0035c18d400d70f290035c016c00d700590035c050400d7006b0059c2994016711750059c28f4016712970059c4c240271006b8385801ae0e1a006b86bd801ae197e006b8228801ae1566006b8306801ae1e52006b80f4801ae00b2006b831a801ae168a006b862d801ae08fa006b8019801ae261a006b84e1801ae0cea006b894b801ae0ed6006b8771801ae08e6006b8501829f2008f075d0023c35ec008f07b30023c2d14008f004b0023c4c04008f116d0023c4a94008f027f0023c09ac008f02750023c011c00d707a70035c1e8c00d7079f0035c343c00d70d090035c341c00d701790035c014400d700b30035c408c00d710190035c24ec00d70a610035c115400d703830035c495400d711910035c4b2400d712090035402ce0cd600b383d1802ce0f3e00b38687802ce0cbe00b38684802ce009600b3823e802ce08f600b38387802ce08a600b381bc802ce027600b383f2802ce127600b3853d802ce08b200b387cb802ce00d200b38021802ce016600b785e7802de218e00b7862e802de022607de8059c18d401670aff0059c016c016700590059c02c40167096b0059c2eec01670d590059c46ec0167117b0059c2c8c01670aeb0059c1a3c01510069851a801a600b60bb68028c1e8c00a3079f0028c341c00a30d090028c115c00a311750028c408400a310190028c24ec00a3013b0028c116400a30a7b0028c2edc00a3005b051a4011e22da0047813f8011e0f920047813a8011e04d6004789528011e0eba004785a28011e1af6004787148011e0f52004783d28011e0f42004783d58011e1a7e004786498011e18fa004786598011e0f5e004783ee8011e1be2004785598011e07060047849d8011e08b2004788118011e14c60047801d8011e062a0047809d8011e202e00478023801460dfa005181fb8014612b6005186a3801460e9e03608023c048c008f00690023c011c00a30ba50028c14b400a305290028c0144016701d70059c28941469004780918011e0cd60047831a8011e0166004782a98011e0b760047802383b22016701d70059c013401670a29051e401a61746006985d3801a609f6006980eb84b0a006f0003001bc0484006f075d001bc0054006f0029001bc0804006f0011001bc35ec006f07b3001bc2d14006f12ff001bc38a4006f07a9001bc1e94006f07a1001bc45cc006f047d001bc11ec006f12e5001bc07ec006f0203001bc07fc006f00e1001bc11e4006f044d001bc1dcc006f0781001bc293c006f030f001bc0e5c006f0145001bc4b2c006f004b001bc4c04006f0ab5001bc24ec006f0951001bc09ac006f0275001bc1154006f1021001bc4574006f0457001bc38e4006f1017001bc1184006f00370034c2b1c00d310310034c1f6c00d300690059c327c01670c7d0059c2c1c01670f950059c3cec01670ab30059c02cc016f0ba3005bc13ac016f0ba7005bc13ec016f10c7005bc0114016f0b73005bc032417d500b38714802ce0f5200b383d2802ce240200b381bc802ce08aa00b383d0802ce0cbe00b38035802ce0f3e00b383fe802ce0f4600b383fb802ce03aa00b3803c802ce016600b785d2802de218e00b785bb802de261a00b78064802de0c8e00be8059c01e4016701d50059c02cc016f0beb005bc02fc016f0049005bc110c016f0643005bc1f54016f0801005bc1a64016f084306e1402ce018e00b38062802ce168e00b385e4820da00d70d090035c341c00d710c70985401a608fa0069823d801a615fe006983d3801a614fa006983d1801a60f3e00698687801a61a1200698683801a60cbe006980bc801a6008a0069831a801a62592006987b0801a60c2a0069830b801a602260069801982bea006f07af001bc3174006f07ab001bc1e9c006f07a3001bc1e7c006f0d0f001bc4b241a0d000380908000e0eba0003800a8000e0052000380088000e25fe000388b98000e08fa0003823d8000e25ca000381018000e0402000380708000e08ee0003823c8000e1d02000388b08000e1d8a0003840e8000e0f5e0003854e8000e194e0003862e8000e19560003865f8000e0f56000385388000e16ba000386de8000e0f4e000383d18000e0f3e000380738000e0a1e0003832f8000e000600378383800de006e0069839c801a60fb200698034801ae089a006b83b9801ae073a006b87a3801ae043a006b843f801ae160a006b82ac801ae1c86006b8239801ae218e006b885d801ae00b2006b80a0801ae03d2006b83b5801ae08de006b8035802ce0e1e00b383f1802ce13b600b38094802ce027e00b3891a802ce246600b3851f8170200d70a950035c23e400d707330035c1e3419d5) (ReplayFast.packedGroup 3 0x438321803020067044908fe400a6197e0029849e800a620a6002981cc8495200230cbf0008c329c00230a9f0008c11f4002310eb0008c09d40023095f0008c414c24a90003823c8000e01c2000381008000e0406000380fd8000e25ca0003897f8000e08fa000388b98000e0022000380148000e02420003800a8000e0006003383dc800ce173600338302800ce1efa003387bf800ce153a0033854f800ce194e00338655800ce197e00338549800ce16ba00338622800ce00660043813a8010e257a004383e48010e22020043807683852006707b90019c3df400670a9f0019c329c00670cbf0019c010c006700330023c1bdc008f027b0023c0e1c008f10650023c2384008f08d50023c1c9c11e1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4382198010e04ee004381208010e04ca004383e48010e0a2a004382ae8010e204e004380198010e21760043802c8010e00ae004380648010e1422004386b18010e106e004383cd8010e0882004380728010e1ee60043872e8010e1caa004381418010e1bda004388578010e11d6004383c98010e05f60043821d8010e0b9e004382e28010e009e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4388288010e0022004382678010e15c6004385a28010e194e004385cd8010e0f6e0043879e8010e0f4e004383d18010e153e004387bf8010e1cda0043822a8010e0052) (ReplayFast.packedGroup 0 0x4388b98010e0f72004387be8010e18ba0043823c8010e0006004383058010e197e))))))
def a9 : List (Nat × Nat) := [(1,0x2040fe041), (8,0x1ab838a100070837813a091), (20,0x35707142000e106f034014009d), (25,0x65c08003fc1dc0e406f027808203f), (27,0x6ae2e8071429c11c08c027813806e02f016c09e041010007403200e), (33,0x2aa07141f80f0070834013a08103e01c00bc041), (40,0xc6810007e83e41c20de06a034013c09c02d813c082019), (52,0x2e013c08203700f8074034019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe780388265a01cb0fe90072c005c01cb007f04bb4038e08fa00e3823d8038e168a00e381878038e061600e3862d8038e1a2e00e383d38038e0ec600e383d18038e0f3e00a88070c2d1401c305690070c2ecc01c304dd0070c1edc01c30def0070c3cf401c3079d0070c1e9c01c30d010070c1e8c0f3d00d986ca803661a0200d983ce803661bde00d98318803660c6600bc8063c0bec248100b78317802de0c5a00b7831883d82006300d90018c1ef400630fd90018c00c4016f01b704e7402a609b600a982b3802a61bde00a9868081e72009f0b450027c35ec009f0a9f0027c293c009f089b0027c324c009f0ac90027c345c009f07a70027c37bc009f07630027c1e8c009f079d0027c159c009f079f06804011e1732004781388011e0d4212bc8021c2d14008711730021c11f4008700030021c11e4008707b90021c2e6c0087060b0021c3df400870f7f0021c1edc00870a9d0021c2a7c00870ca70021c317400870cbf0021c3cf400870a930021c1e9c008707a30021c1e7c008700130021c11a400870b5b0021c16e40087003d0021c4144008700430023c0044008f11330023c133c008f07c90023c2b8c008f00e30023c09dc008f106f0023c0bb4008f123f0023c484c008f12410023c231c008f11ff0023c173c008f055d0023c1714008f046f0023c3e5c008f128d0023c02c417b5003d83dc800f61efa003d8653800f6153a003d8549800f622e6003d85cd800f616b6003d82dc800f608d2003d865f800f61956003d862e800f61efe003d8001800f60c16003d823c800f60c0a003d88b2800f600c6003d802b800f60f92003d8815800f6026e003d883a800f61d9e003d82e7800f60892003d817f800f605f6003d805b800f60cca003d82ae800f61f32003d8074800f6189e003d8058800f601920c508009c1ee400270f7d0009c32fc00270ca70009c2a74002700030009c182c002700470009c1814002711650009c018c002700570009c1f240027102b0009c000c0027060b0009c1ee400270f7d0009c329c00270a9d0009c011c002711650009c1814002700630009c015c002707c90009c409c00270b450009c2e6c002707b70009c3cf4002707a70009c1e8c0027079f0009c32fc00270dbd0009c2a4c00270f7f0009c183c00270c5d0009c2a7c002711730009c11f4002704790009c3b3c002704490009c004c007b0df1001ec44fc007b003d0027c1104009f00e90027c4a54009f12af0027c0884009f02630027c1454009f08ed0027c1574009f04230027c431c009f10bb0027c0164009f00b10027c013c0153104d0054c0bec015305cf0054c3e64015306430054c3e5c01530a3f0054c224c015300a90063c2f6c018f01650063c1fc4018f06850063c17d4018f003b03f54013e0882004f86458013e198e004f86fd8013e21360846801ec1ee4007b0f7d001ec2a74007b0ca7001ec4594007b0cbf001ec000c007b060b001ec11e4007b0605001ec018c007b0057001ec1f24007b1027001ec3b3c007b0449001ec32ac007b0c5d001ec2e6c007b1173001ec02dc007b05b9001ec3134007b003d0027c0bdc009f02fd0027c173c009f0f990027c1994009f00bf0027c04041975003d83dc800f61efa003d862e800f622e6003d8655800f6197e003d854e800f6194e003d88b2800f60006003d8305800f60c0a003d8031800f600ae003d83e4800f6204e003d823c800f61d9e003d805b800f60b72003d8626800f60892003d8549800f61efe003d85cd800f60aba003d801e8013e0b9e004f81748013e05e6004f84828013e1f32004f81eb8013e189e004f83f58013e0112004f803782682007b055d001ec1ee4007b0f7d001ec3174007b05b9001ec3134007b0449001ec329c007b07c9001ec409c007b0f7f001ec2e6c007b0879001ec013c007b0837001ec02fc007b0089001ec375c007b0aa7001ec00f4199d00bf84be802fe171e00bf803e83d0a016f0449005bc1814016f0063005bc015c016f07b9005bc3dfc016f0003005bc182c016f0479005bc0bfc016f104d005bc0bec016f055d005bc173c016f0f99005bc431c016f0665005bc313c016f00fb065d4004e0f72001387be8004e153a001386538004e008e001388b28004e197e001380018004e0c160013823c8004e0c0a001380318004e00ae001383e48004e204e001387678004e0892001385a28004e1736001383db8004e1e7a001383d38004e153e001382678004e0026006b83d1801ae0882006b87b9801ae1cba006b872a801ae0e06006b86f6801ae257e006b86f5801ae04320a0c8009c45cc002707b90009c3df400270c5d0009c2b8c00270a9d0009c329c002711650009c32fc002700030009c182c002704790009c1814002700630009c015c002707c90009c409c00270ecf0009c32e40027006b0009c157400270013005bc16e4016f104d005bc0bec016f05cf005bc3e64016f0665005bc3ccc016f00fb065d4004e18ba001385718004e153e0013823d8004e25260013856f8004e1722001380598004e002600b78314802de160a00b78313802de246600b780a183eda009f05b90027c1574009f05cf0027c250c009f06650027c3544009f04730027c013c016f007b005bc332c016f00c903c2402ce164600b388e98306a00d706050035c018c00d700030035c182c00d702f70035c0bf400d702ff0035c173c00d70f990035c16e400d706650035c32ec00d701010035c45e400d7007b05ba4015e01da0e148023c2d14008f07b90023c3df4008f0ca70023c2e6c008f07b70023c3cf4008f07a70023c1e8c008f079f0023c32fc008f0c5d0023c2a7c008f0f7f0023c000c008f060b0023c10bc008f11730023c11f4008f047b0023c11e4008f10510023c0044008f04cf0023c3304008f0ae30023c010c008f11330023c1f24008f11010023c038c008f00ed0023c1bfc008f13130023c4c44008f128d0023c1574008f11f30023c4964008f05cf0023c380c008f05b90023c2dd4008f0b8f0023c01f41e85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1690091c3e54024707e50091c3bec024703f10091c3824024708a30091c1f2402470edd0091c40ac0247102706a8404861af6012183d98048600ba012185e9804860eda012187048048608aa012180ad804860dee012183f98048607b2090a808bc0174022f0459008bc0e44022f0bd3008bc1db4022f1019008bc3824022f0455008bc0f64022f06f70675403ae0eba00eb8714803ae0f5200eb802e803ae1cfa00eb83ec803ae202e00eb8761803ae01d6011784008045e12a20117868e8045e08b20117822a81db20227005d0089c033c23a900eb8071803ae009e00eb823e803ae1a2e00eb8384803ae23a200eb822a83a8a01d30da30074c3394160d00e783288039e0c9600e780028039e12f6) (ReplayFast.packedGroup 2 0x8bc1eac022f07af008bc2074022f045d008bc403c022f0aef008bc4534022f075d008bc4584022f020b008bc35ec022f1173008bc044c022f0181008bc016c022f00cf008bc316c022f07df008bc3204022f0d3f008bc05cc022f0e29008bc1ea4022f07a5008bc1e84022f0479008bc1134022f0b07008bc045c024301210091c05f40247))))
def a10 : List (Nat × Nat) := [(9,0x155038a0fc078027410207c03801b80bc041), (24,0x3880c004001fc0f2058020808003e019), (30,0x155038a0fc078038010207c03801bc0bc041), (33,0xaa81c507e03c013a08103e01c00bc041), (35,0x10007c83901c20d4067831413a099), (39,0x5550e283c010a070), (43,0x3f01f20f00608204082020), (53,0x63407c83b819e09d0480210082031), (84,0xba055507803200e0048), (89,0x554037017808a03e01800bc04001f0070034014009), (91,0x2f016007c038010007c032013), (95,0x1cf8aa81c509701b807c03b01800bc01c004), (99,0x8003fc1dc0e406f035016e0af), (108,0x2e815542740ba03d00f807803b), (112,0x155438a0fe07803900fc070), (113,0x5550e283c01aa070), (114,0x5001e00c005a023010007402200e), (115,0x5001800a404c02000c805402200e), (116,0x6b032e87142200500278104060029010007402200e), (117,0xe807172fc955438a16009d04001fe0fd07c83c01c80ad03801840bc05002080ec03e01d), (137,0xd5e11e070015009e04101d807c03a00e), (139,0xd6065d2aa87141e00cd04081840a804101d807c03a00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a803cc2d2c2331003f87f5800fe007e007980588029200bb0879002ec1ebc00bb07df002ec207400bb0209002ec45cc00bb0173002ec117400bb0e29002ec1ea400bb07a5002ec1e8400bb042f002ec11e400bb047d002ec007c00bb1159002ec1f3400bb0ac5002ec3d0400bb0acd002ec2b2400bb0cff002ec008c00bb005d003cc00ac00f30709003cc1f7400f300790067c11f4019f07090067c40b4019f08a10067c23cc019f070f0067c1c9c019f0ed50067c2414019f0d510067c2f040181005d806780176008a005d83358017600ba00ed8239803b607de00ed81f8803b60fb200ed83f2803b6025200ed8514803b6145e00ed8510803b60c8e00bc803cc40b400f300cf003cc011400f30209003cc45cc00f30173003cc19ac00f3005d003cc11e400f3047d003cc0f1c00f303cd003cc1f6400f300790076c03b40233116b008cc3c4402330f2f008cc1274023310c7008cc006c1839007981e3801e6202e007981db801e6079a00798816801e6019e0079843c801e60412007988b9801e602e60079802e801e61c5200798217801e608f20079823e801e60f9200798815801e61d7a00798429801e619c600798220801e61e220079803c8046605aa011986a880466179a011985038046607e201198201804660802011986b58046605820119816480466058a0119880c804660dd6011986f08275a00f30441003cc10c400f30943003cc0acc00f302af003cc124c00f3049d003cc3e8c00f3065d003cc01e4183100c1823e80306198a00c1847380306060200c1842981f220057102d0015c11f4005707730015c0f2c005708a10015c0e44005703410015c4064005711430015c239c005708630015c22e4005703e10015c2414005709010015c40ac0057030103e44008e08b2002380b48008e02da002383f28008e0fba002381f88008e079608a0800fc21e4003f07af000fc0814003f0e29000fc1ea4003f07a5000fc1e84003f0003000fc45cc003f0479000fc11f4003f001f0011c40b4004700eb0011c008c005704590015c05b4005701170015c1f7400570ac50015c0f2c005708a10015c4714005703ef0015c429c0f91001f83d78007e0fbe001f87148007e0f52001f83d28007e0f42001f80018007e22e6001f823c8007e08fa001f83dd8007e158a001f87a08007e159a001f85648007e19fe001f80138007e0182001f88638007e0056001f800f80466173e01198797804660566011988228046621de11f68060c1d74018300cf0060c0114018308790060c2074018301730060c11740183066b0060c01740183047d0060c044c01830cd90060c03ec018300c90060c192c018306470060c02f4018300c1008cc11cc02330689008cc216c02330461008cc436c023307c9008cc371402330853008cc1104210d002380b98008e08ba0023802e8008e08aa00238011804660eda0119886380466030201128013c1d74004f04590013c05a4004f016d0013c1f94004f07dd0013c433c004f09b30013c1c040f910023822a8008e019e002380228008e02e60023822e8008e0cd60023802e8008e0eda002380bf8008e0302002380c28008e17a6002385108008e244e002380898008e1aa6002383238008e1bde002380118009e004e0119867f80466017a01198060804660fda01198403804660d120119882d8046608ae09f08075c1d7401d700eb008cc4064023303d9008cc338402330e27008cc415c02330dbf008cc1b5c023303ef043f403ae0eba00eb81f8803ae01d60119836b8046613da0119843f80466078e01198384804661d4610168075c1d7401d708990075c233401d710170075c38e41b7d005b843c8016e22e6005b86408016e18fa005b864f8016e18b6005b869f8016e0f56005b83d78016e103a005b85778016e040a005b81048016e02e6005b81058016e08ba005b87148016e0f52005b83d28016e0f42005b80018016e08f2005b86bd8016e1efa005b88a68016e201e005b88b08016e1592005b85638016e0eba005b808b8016e2062005b802d803ae0fb600eb86f7803ae15e200eb83ce803ae01d6011986808046600560119801180466004e011983cf804661c0e01198403804660232012185548048610020121877c804861c120121837b804861216012181ec8048620320121876e8048624f2106e808cc033c02330045008cc19ac0233005d008cc11540233076d008cc05fc02330185008cc2f4c02330a21008cc382402330647008cc416c023300bd008cc030402330457008cc1a2413e1011783ae8045e0f5e011783ef8045e08ba0117823e8045e08b2011780b48045e02da011785318045e0fca011783ee8045e07e2011783b98045e10fe0117871c8045e11460117836b8045e202e011783e48045e1132011788158045e204e0117875e8045e209208f8802dc45cc00b70c7d002dc1eac00b707af002dc117400b70c9f002dc431c00b70113002dc060400b70141002dc032400b700b1002dc016c022f020b008bc35ec022f0ac7008bc40c4022f07db008bc2074022f100f008bc2bbc022f114d008bc1d74022f1161008bc033c022f0045008bc3204022f0d3f008bc3cf4022f0173008bc19ac022f005d008bc11e4022f047d008bc11ec022f0be1008bc3364022f076d008bc192c022f0647008bc1154022f00bd008bc0304022f0d31008bc2aa4022f0473008bc10ec022f0689008bc20dc022f0f3b008bc1f64022f0119008bc39f4022f01170090c1f740243087f0090c3a840243070103e44045e0036011780968045e0b1201178625804f201d7020b0075c1eac01d707af0075c35ec01d70ac70075c40c401d707db0075c2b2401d7045d0075c207401d711610075c403c01d70aef0075c453401d711730075c044c01d701810075c032401d7005b0075c320401d70d3f0075c3cf401d701730075c38a401d707a90075c1e9401d7005d0075c11e401d70def0075c1e7401d70d010075c1e7c01d700eb008bc1ff4022f01170090c345c0243016d0090c006c17c1) (ReplayFast.packedGroup 3 0x10190091c48bc02470f750091c0f6402470eff0091c1164024703f30091c3e9c02470cc70091c29f4024704550091c34d40247018703b6404860f4e0121853d804860cae0121853c80486188e0121823d8048608fa0121818880486085e012183358048623de0121836b804860e0a0121837e80486186e012186458048618da01218593821da02331007008cc1104023307c9008cc11f402330d81008cc25a402330373008cc02c4023308cf008cc335c023303c3008cc0ee4023307cf008cc0f1c202d00ed8803803b6088200ed88b9803b608fa00ed8001803b608f200ed81a7803b61f6a00ed85d9803b6240e00ed85da803b6259a07d08058c401c016313290058c420c1769005b81058016e168a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7810090c329c0243073d0090c0c4402430d3f0090c4824024311910090c464c0243081d0090c2b2402430ac70090c27bc0243102b0090c1e9c02430aaf0090c40c402430c470090c1e8c02430a790090c29ec024307db0090c1e7c024306570090c2bc402430d010090c1e7402430def0090c3134024301210091c341c02470e970091c1c1c0247) (ReplayFast.packedGroup 1 0x90c1d740243020b0090c2d1402430d7b0090c1f24024311730090c11f40243047b0090c018c024304790090c1174024307350090c1dfc0243))))
def a11 : List (Nat × Nat) := [(15,0x1ac0d0e1c507e83e41e20e406a021010206403081500a004101d807c03a004), (17,0x1c08db26b034384001fe0fd07881840ba01d), (19,0x70236c9ac0d0e1c508003f41f20f107201840ba01d), (21,0x7142000ff07e83e81f00f1072035019a041), (31,0x2d80ec06102b80f8070037019007c03a01a), (45,0x65d0e283c010206102080ec03e01d), (46,0x1c5cd606870e283f41e20e406a021010206403081500a004101d807c03a004), (60,0xdda1c40700244102041), (88,0xe7e100078833c18a0ad04881f80f8078), (96,0xe284001e20ee07603a01c80d406482fc108041), (103,0x38a10007f83f41f40f107603901c00d40660270108041), (117,0x2000ff07e83e41e20e406c035018a084), (118,0x1cfc38a0ef06782b810207c03c01c0082031), (139,0xe046b034387142000ff07e83e41c80d403081740a801d), (140,0xe7e5f80e284001e20ee06002bc12207e03e01e0082031), (144,0x1c507f83f41f20f007703941800b005702040c2041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19100e5c072c191d01c180dc807061bd601c1841a807060d6201c18106807061e72036080dcc1a64037306bb00dcc0d840373071903c8406d612c201b58813806d60e1201b58196806d6064201b5846d806d6106a01b5835d80d82022b07cb008ac0e84022b047d008ac10bc022b0c99008ac326c022b1027008ac37c4022b01c1008ac235c022b011500dac34ac036b032d00dac0c84036b08db00dac20d4036b06bb01b04045610b20115863a804560f8e0115859d804560f96011581d08045603820115849e804560826011585a28045610460115823d8045608fa011586f180456158a01158207804560f7201158509804560f9a011583488045611ae0115822a8045608f201158879804561936011586f880456193201158813804561a7601158226804560ee601158629804561eae011580c7804560882011584c08045616da011580da804560396011580f080456191e0115847a804560cb6011580ea8045614ea0115808a806e6037201e984d5807a6184201e98211807a61eba08da80eac0e8403ab0a9b00eac0dec03ab071900eac26f403ab04f700eac48c409e501c183e580706193601c186f880706193201c188138070618ea01c181d08070608fa01c1842c80706158a01c182178070608b201c180e080756072e01d5883c80756068e01d583b980756069201d5883180756067a01d586f9807560f7201d583e6807561eae01d581b0807560cda01d5834880756088201d5818d80756063a01d5838c80756202e01d586f58075611aa01d586a580756215601d5823c80756168a01d580bf8075603c201d584d28075608e601d586dd80756204a01d581498245a03830c9b00e0c37c403830c9900e0c409c038303a100e0c11f403830d2b00e0c06fc0383102300e0c40640383072900e0c1cac0383036100e0c0c5c0383032100e0c0c640383032500e0c405c03830c5900e0c37ac038308db00e0c1ae40383021700e0c0514123501bf8387806fe1dca08f080dec1f2c037b03a100dec11f4037b0a6f00dec1fe4037b07a300dec1e7c037b0d0900dec088c037b096107e04069e0f9601a781d08069e08fa01a7864b8069e0e2601a786778069e0e2a01a7846b8069e06e20bac80c3c0dc4030f0369025b406160c4601858310826c2030311fb046a405fe08f6017f823e805fe1bba07c680bec1ef402fb0b6500bec263c02fb07bb00bec11bc20090179800d805e6028e0cec80b9c16dc02e70b710301405b62036016d838b805b602ca016d870c8386a02d30b1900b4c1afc02d30cb700b4c1f0c02d306f900b4c20ac02d307bf00b4c416c02d303ed00b4c35dc02d3077100b4c3fcc1bd50165834a805960d2e094480a6c067c029b07c100a6c1ef4029b014d00b2c3abc02cb01ed00b2c07d402cb0cf107874056e0866015b83df8056e1492015b87178056e1c66015b8696841f2028b08a700a2c1cdc0ef9014385248050e08fa014383808050e0eba014388db8050e245e0143838a8050e23e2014387cd8050e0262014386128050e0e56014383b9823ca0283070500a0c1d740283047d00a0c11e40283071300a0c0e1c0283105b00a0c4294028311ef00a0c03240283081d00a0c2a1c0283039104a84032608f200c987d08032622c200c988138032607e210888022c0e2414350021822480086103a002187f8800860f5e002183d5800860f4e002183d18008614f2002183cf80086004200458683801160cd60045809e801161976004580798011614f600458322801161aa2004581798011605fa004582398011614fa00458684801161032004580228032616e600c98064802f2027b0021009ec1ebc027b07ab009ec1e9c027b07a3009ec1e7c027b0cc1009ec2a7c027b00f5009ec0404027b0ce5009ec369c027b0b05009ec3404027b0c17009ec1e741bdd013788078404a026307050098c41cc11fd012d8177804b60f92012d86fa80d8202530cb30094c4624167900a7832b8029e0eba00a783e48029e1c5200a783d48029e0f4a00a7823e8029e041600a7823c8029e10f200a785348029e13f200a781f98029e0dfa00a7838a8029e12b600a787ba8029e205600a788498029e204e00a784828029e089200a7817b8029e08de00a788408029e07ae00a781ec8029e168a00a7880b8029e20e600a7880c8029e257600a783a98029e14d600a7876e8029e05c200a789008029e0da200a783668029e088600a780948029e024600a782208029e122a00a7810a8029e1b8a00a780818029e014e012d8052804b6086e012d87cb804b61772012d83cf804b61966012d83d381e8a025306570094c3d2c02530dc50094c040c025300a70094c029402530b2507cb4048e18720123861a8048e078a07088031c1d7400c707c90031c11f400c700030031c11e400c70e970031c018c02470a690091c0fcc024707150091c40ac024710190091c0f64113d006383838018e0cae006383ae8018e0416006385a28018e1af6006388b98018e08fa0063823d8018e00c60123823c8048e192201238091804a6197e01298187804a60e260129838a804a6061601298071804a618b60129840e804a6158e01298958804a6232201298917804a61b56012983d3804a614fa01298818804a608c2012981eb804a614f201298332804a60fb60129842d804a620520129803e804a6189a01298593804a6198e08768091c11e40247075d0091c3a5c024707c90091c11f40247045d0091c40ac024710930091c4064024709430091c114c024703d90091c433402470eff0091c2414024710170091c11cc0247003b0091c4c0c024701250091c1e9c02470cc70091404960e0e0125823e8049619660125864980496073a012586fa80496125e012581a180496067e03608091c3244024706570091c45cc0247047b0091c0824024700030091c1e9c02470a7d0091c1e8c02470a790091c2c9c024706650091c34d402470a830091c03f4024701010091c040c024701050091c310c024712690091c32bc02470d950091c069c1701) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70f00fdc0a9c03f702f900fdc0a8c03f702ad00fdc07b403f708c100fdc49fc03f7023900fdc1c9403f7036100fdc37ac03f710ff00fdc0cec03f708db00fdc21cc03f7077f00fdc0cbc03f70923080b407b6044601ed84b0807b61e8e01ed8121807b624da01ed8127807b61bd601ed81b0807b611b601ed8408807b6041e01ed839b81c2203d7022300f5c236403d70fad00f5c093c03d70fa90460407a606f201e981b8807a6044601e984b0807a6074601e980ea807a6127e01e9811e807a6047201e984a0807a61bd601e9887f807a61f5a01e986f4807a611b601e9810a8245a03ab03df00eac1c9403ab0ea904a04037601ba0f1e80e5c216403970b4500e5c2b14039707cd00e5c46140397) (ReplayFast.packedGroup 2 0x1e98691807a60f9201e987a3807a606e201e981d1807a6142601e988b6807a608fa01e98111807a612c201e98827807a6211601e98387807a6047a01e9812f807a6047201e98391807a6128201e986f5807a603d201ff843c807fe0df601ff84fd807fe067601ff835e807fe0da601ff84ee80b8203f7047d00fdc088c03f7096100fdc07ac03f7))))
def a12 : List (Nat × Nat) := [(16,0x3761b0c38a10007f83b81bc0c005f82b813804f02080c0040011), (34,0x2000f907a0324152099), (49,0x3b587141fe0fd07c83c01dc0e406002d815c09d0408184082037), (83,0xe283fc1fa0f906002ec16c0ae0408184082037), (100,0x37683f41f20f007203801bc0db06782b4102041), (110,0x16c07603700dc06002f013007c032011), (138,0x1ac4cbe1c507f83841a80d0050024408001d), (145,0x7c83981c80d406603141700b605802b81520a4), (146,0x6b032e87142000fd07a03b81bc0cf064031813e09d), (148,0xcba1c506603200d4066), (150,0x38a0ff07703781a00ca06302fc13e084), (152,0x2000fd07d03d01cc0ad), (155,0xdda0fc0780380102041), (158,0x1ab838a14102780f806002f0100074024011), (160,0xe283f41f20f006c833c15a09c04c8204098041), (161,0x4001fa0f907803801b00c105c02b4138041), (162,0xfc07803b41980ac), (166,0x3ab1c0c38808003f81f40e206102780c005e00e), (173,0xba41c404e0240082021), (178,0xce057024011e085), (180,0x7101f20d9060828013a099), (182,0xe2037c1b20d405e02b814009f04b024011e086), (185,0x3880f8078038015c08003c018006001f), (188,0x100071037013c09a03c01800b404801d), (190,0xed61c40bc03f41c208003c81d00d0038), (191,0x65f0e285c010007d0388190080030), (192,0x4001fe0e106c034018a0a0), (194,0x4600b00380138064028007), (195,0x3841a20cf0660130090010), (211,0x7141fe0e106a8280080010), (218,0xff07203781b20d4068033c1980c5050027012208e), (220,0x1dc0e606f03641a00cf064023811a08b), (222,0x32f07141fe0e106a03401800a0048810007401e), (223,0x1c20dd06b83501a00cf066032414009c), (224,0xee07503981c20de06c83501a00cf066032014009c048823811a084), (229,0x1ac4cba0f8078033019008003e81b80b004f02280e0060029), (234,0x3f81f20f7070835c19e0c005f82b813e091), (244,0xe283f81f20f0070830015c0a004f827412e091), (245,0x1bc0dd068033c1600a004f8274122084), (246,0xee06f03741b40d4068033c18a0a004f8274136091), (253,0x38a0de06e835c1a80d006782fc15e0a004f8274130091)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x219820a808660e0e021986bf84632042b0d03010a403c60f9200f181d1803c604ca00f18509803c606d200f18695803c60f8a00f181a8803c606e200f18108803c61f0e00f183d2803c60f4200f1823e803c608f600f18381803c6043200f186cd803c615c200f18123803c6204200f18471803c608f200f1820a803c6043600f18681803c6089200f1817c803c61a2a00f185d6803c6175200f183cf803c616c600f1832f803c60f4600f183d3803c60fee00f18921803c6196600f188c4803c610b200f185a2803c6216a00f18562803c61f2200f183dc803c60f7600f1807880876230e021d80f982f7a04370265010dc366c04370247010dc439c043708c5010dc08ec04370237010dc40640437124506f5408660e06021983e480866074602198132808661426021981b4808661a56021981b8808660422021983e28086608fa0219810c8086e08a2021b86698086e1412021b823c8086e082a021b82168086e1a06021b868a8086e175a021b84428086e0f3e021b85b18086e0f46021b83d38086e0fee021b86598086e2312021b842c8086e168a021b885a8086e158a021b83dc8086e0f76021b88c383c4a04330703010cc1f24043303a3010cc099404330a13010cc0da404330211010cc11f404330219010dc406404370247010dc2524043706db010dc215c04370735010dc27ac193902198381808660f92021985098086606d2021986958086606e2021987c3808660f4a021983e28086608fa0219823d808660e1e021981bc8086611c60219823c80866082a02198681808661a2a021985d680866110a021983cf8086616c6021983d1808660f4e021983fb80866248602198659808662312021983f080866168a0219885a80866112a021983dc808660f76021988c3808661e260219870f80866085a02198220808662262021984a4808660dea021987ce8215a041f0d030107c1f24041f02110107c0994041f047d0107c0e54041f10610107c413c041f02390107c08ec041f025f0107c37ac041f09410107c083c04330215010cc44cc04330291010cc08640437073f05f24083e072a020f83e48083e04ca020f88278083e20c2020f811d8083e1282020f811c8083e1bd6020f812f8083e045e020f81bc8083e071e020f86818083e041e021b81088086e0746021b823e8086e11aa021b80fd8086e08f2021b868a8086e110a021b83cf8086e0f46021b83d38086e0436021d8695808760e12021d85d68087616c6021d810b808760e7e021d81488087604320be4810dc1c940437077f010dc3c04043706bb010dc0cec04370937010dc405c043706db010dc1ba4043703bb04844085e1f0e021783d28085e0f8a0217823e8085e08f6021789218085e1966021788c48085e0fc2021785a28085e216a0217844a8085e1f1e021783dd8085e230e0e1e8107c1f24041f02110107c0994041f03a30107c11f4041f07070107c1bec041f07030107c340c041f0b010107c0854041f0a130107c0e54041f10610107c083c042f104f010bc08ec1281021587c3808560f4a021583e4808560f8a0215823e8085608f6021582278085606e2021581b4808561a2a021586958085624aa021583cf808560ffa021585d680856103a021583d18085615de021583d3808560fee0215883d808562486021586598085623120215842c80856168a0215885a80856158a021587c7808560f72021583dd808560332021580e880856230e0215806883dda042303a30108c106c21a1020f83718083e0dae020f81d18083e072a020f88308083e06f2020f811c8083e0e4a020f83918083e1bd6020f84858083e193a020f84848083e075a020f83848083e207a020f81dd8083e067610168105c2bd4041710550105c3e1c0417079f0105c2004041707a30105c1fdc041707a70105c0994041703a30105c284c041710610105c0de4041708d50105c10440417041b0105c11e4041703990105c0e540417116d0105c1f140417047d0105c11ec041708c10105c10b40417024d0105c0944041702430105c093c0417020b0107c49b4041f03150107c324c041f10e30107c490c041f08590107c2d14041f10b50107c2b14041f07b90107c1eec041f118707894082e1f0e020b83cf8082e1002020b83d18082e0f4e020b83d58082e0f5e020b82088082e0836020b823c8082e06f2020b82298082e0f4a020b83e28082e08fa020b823d8082e127e020b82378082e07d6020b81f38082e07ca020b81ed8082e1ede020b83758082e203a020b886e8082e202e020b821a8082e0d52020b81b08082e1cae020b843e8082e08ca020b83a88082e0eb6020b83fd8082e1ad6020b82118082e1e9a020b82208082e113a020b807e8082e0206020b80828082e03e6020b84cc8082e183e020b89308082e14ae020b83418082e0d1a020b879d8082e1572020b859e8082e244a020b877381eea041306fb0104c21e404130deb0104c1e7c041307a30104c3e1c041307a50104c38a40413047d0104c0d84041308830104c36c4041309150104c1ff4041306690104c2274041301030104c0824041709330105c1cd4041707430105c1c2404170f510105c22dc10f9020983cf808260ffe020983d1808260e6e0209839c808260eaa020983ab8082621b202098368808260d9a02098221808260246125c8102c1bec040b06e90102c1b54040b0acf0102c1ae4040b06bb0102c4364040b03610102c1d5413b9020381d18080e08fa020381b88080e0446020386918080e12c2020380ea8080e047a020381008080e2116020381bc8080e11aa0203820d8080e082201e88100c284c040301ff0100c418c040309d90100c1ab41e5501ff88b6807fe142601ff8691807fe0e1e01ff8478807fe20f201ff83c0842c203ab037100eac11f403ab022300eac258403ab03a300eac45b403ab0a1300eac348c03ab08c100eac3aa403ab072d00eac4aec03ab102100eac235403ab041100eac075403ff094100ffc24fc03ff06f100ffc49b403ff0c9d00ffc42c411e1) (ReplayFast.packedGroup 3 0x21100cec0994033b03a300cec1f14033b0afd00cec2314033b094100cec07ec033b088500cec082c033b0bad00cec12d4033b04a700cec12bc033b04b300cec364c033b017500cec199c033b019d07894082e110a020b857e8082e1f0e020b83d28082e0f42020b85d48082e0cb2020b868a8082e0f92020b81d18082e04ca020b84628082e0892020b87148082e16c6020a810cc03c404331061010cc0de40433039b010cc0e5404330265010cc1f24043303a3010cc11f40433047b010cc0c4c04330df5010cc083c043308c1010cc09340433126d010cc24fc043303eb010cc0f7c0433105507b7403c60f9200f18108803c604ca00f181d1803c608fa00f18509803c601e20219810a808660eba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20b81078082e1136020b864d8082e12c2020b85d68082e1a2a020b84428082e16c6020b83cf8082e0f46020b83d38082e0fee020b88de8082e21c6020b89218082e10b2020b85a28082e216a020b854d8082e158a020b83dc8082e0f76020b80ba83c4a033b03ad00cec11e4033b106100cec114c033b039b00cec340c033b039500cec1f24033b) (ReplayFast.packedGroup 1 0x67601e2019d81d68067608f2019d81cd806761a06019d8830806760f92019d81088067604ca019d83e28067608fa019d823d80676085a019d80ce8082e04be))))
def a13 : List (Nat × Nat) := [(120,0x38a0fe07c83841b80cc06002e813e09d), (206,0x1c508083f81f20e106603001740b604f827413608e), (234,0x7141f20e1067830017e0ae050027c12c091), (255,0xe283e41c20de06b83401800a004f8270122084), (256,0x38a0f907083781a00c005b028013e09c04c025c122084), (257,0x7141f20e1067830017e0ae050027c130091), (258,0x65e31a83f81f80f506f03681a00cf06302ec14009d04d023811603a), (260,0x2e887141fc0f907b03d01e00e106f03601a80d006783301940c606002ec16c0ae04e8268130090047021810808002080f8070016), (263,0x1c507f03f01f20e106e83301800ba04f827412e084), (264,0x1f20f1070833c13e09d), (266,0x7141fc0fc07c83c01c20d106603001740ac), (267,0x197438a0fe07803681a80cc06403001580900400104078037), (268,0xe284041fc0f907283841980c005e02e813e09d), (269,0x1c5070837817c0bc05b827c13a08e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31100cec316c033b0bad00cec37d4033b118900cec2164033b0b4500cec42d4033b0b6100cec197c033b0ac500cec1eec033b118700cec321c033b044900cec035c033b00d500cec225c033b088500cec4074033b03dd00cec405c033b118300cec0a5c033b0deb00cec0a24107900f18237803c6082a00f18208803c61a0600f1820d803c608f200f18068803c60f9200f181d1803c60f8a00f1823e803c608f600f180788067608a2019d864b80676248a019d818580676061e019d869180676175a019d86fa806761d6e019d868a806761c6e019d85b080676110a019d83cf806760cae019d83d1806760f4e019d862d806762312019d842c80676168a019d885a80676158a019d83dd80676230e019d806a8321a01e303e50078c0fac01e304150078c104401e30d030078c0e2c01e3041b0078c11e401e300d10078c1f2401e303a30078c3e1c01e307a50078c1e8401e307c50078c11f401e3047b0078c406401e302490078c03c4033b0a1300cec418c033b072900cec05d4033b0df500cec08a4033b022300cec226c033b0c9b00cec435c033b0d1500cec2eb4033b0ba900cec38bc033b079f00cec2d84033b065f00cec1e8c033b07ff00cec1e9c033b077500cec490c033b0cb300cec4624033b01f300cec2164033b0b4500cec42d4033b0ac500cec1ee4033b07bb00cec035c1bb5017586cd805d613d6017583a5805d60e9a03608078c406401e302490078c0e8c01e3034b0078c0d4401e303630078c0da401e303ad0078c241c01e30d9b0078c410401e302d90078c0b5c01e309eb0078c1cd421b900d183e480346074600d1823e8034604ca00d1807880346082200d18068805d60df60175874c805d6048a017584b2805d61bea0175875b805d602ea019d8830806761426019d84a4806762266019d836d806760e6a019d84f58327202eb026500bac1f2402eb00f100bac104402eb00d100bac2bd402eb021100bac091402eb03a300bac11f402eb06fb00bac259402eb0df500bac230402eb01e900bac10ac02eb0e9900bac43f402eb044900bac3adc02eb041500bac2c0402eb038b00bac1c3c02eb045300bac08bc02eb072300bac08e402eb072500bac37ac02eb017500cec1b6c033b06e900cec3274033b090900cec44cc033b070900cec0eec033b0a1300cec405c033b025300cec0a64033b033b048e405d6082a01758208805d61a0601758442805d61f0e017583d2805d60f42017585d4805d60cb20175823e805d60df6017584b2805d61bd60175868a805d60f3e017583d1805d610f2017581c5805d608f2017583e4805d6159e01758574805d612920175835d805d60ffa017581d6805d606c201758234805d602ea019d871480676040a020880bac1f1402eb0bad00bac12d402eb04af00bac12cc02eb04ad00bac364c02eb017500cec0664110100f183e4803c60f8a00f1823e803c601e2019d836b806760dc2019d8371806760df6019d83818067601a2019d80ce8074e06f201d381ec8242a033b026500cec41dc033b03a300cec334c033b108b00cec4184033b101900cec284c033b0a4700cec091c033b035100cec0e1c033b094700cec3cdc239100f1823e803c604ca00f183e4803c6074600f18669803c60f8a00f180788067620c2019d880c806761426019d8123806760696019d81a88067612ca019d86cd806762082019d84a480676120e019d895e806760db6019d861380676081a078a8078c11f401e302650078c1f2401e303a30078c334c01e307c50078c0de401e308e30078c235401e3034d0078c0d3c01e303510078c03c4033b024500cec0344033b10d500cec097c21ed00f181bc803c604ca00f181d1803c619a600f184b2803c6118200f1895e803c60e4a00f1839e83e9a01a307c90068c084401a302650068c0e8c01a30f870068c1e9401a307c50068c11f401a3047b0068c067401a30cd30068c434c01a310770068c34ac01a312550068c03c401a3081d0068c116401a3039b0068c418401a3038f0068c2bbc01a30d030068c0de401a30d7d0068c235401a30d150068c2eb401a302150068c1e7c01a30b630068c41ec01a307030068c1e8c01a307a70068c1fdc01a312430068c32cc01a311890068c1f8401a30a9b0068c2d1401a310b50068c225401a307b90068c1eec01a301d30068c05d401a300d10105c376c04170f090105c07dc041704410105c44c4041709a50105c1bd404170f9d0105c11b4041710e9086e406760f92019d81088067604ca019d81d1806760f8a019d823e8067608f2019d820a806760716019d8681806761602019d807880676033a020b81ca8082e20c2020b81c78082e075a020b82238082e0e06020b81288082e0416020f810c8083e1182020f81078085e11360217864d8085e12c20217868a8085e110a021785d68085e0f3e0217810b808760f4e07a2810cc1f2404330df5010cc088c0433089b010cc326c04330d15010cc221404330bad010cc1e7c04330217010cc1e9c0f45020b811d8082e07be020b86cd8082e06b2093e80cec03c4033b03ad00cec11e4033b106100cec0de4033b039b00cec340c033b039500cec1f24033b021100cec0994033b03a300cec3e1c033b07a500cec1e84033b07c500cec11f4033b021900cec067404170bc50105c2b840417023b0105c0f7c04170d2b0105c1c240417093f0105c107c041706a10105c1a94041703590105c236c0417021b0105c345404170ba90105c2eb4041702f90105c1e7c0417065f0105c1e8c041707ff0105c1e9c041707f70105c324c041710e30105c216404170b3b0105c2d14041710c50105c42d404170f910105c31341e59019d810c8067601e2019d88308067606f2019d81ca8067604ca019d83e4806760746019d83e28067608fa019d882a80676033a020b81ac8082e1bea020b844d8082e12ca020b812e8082e127e020b81f58082e07ca10dc80cec03c4033b039b00cec0994033b07c900cec0e8c033b047d00cec0674041708c10105c2594041d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7a7005ac21e4016b046f005ac1f24016b07c5005ac074c016b077f005ac226c016b0205005ac1124016b02f1005ac0bd4016b09eb005ac2214016b07ff005ac1ce4016b0461005ac1d2c016b074d005ac26dc016b0659005ac22c4016b0361005ac108c016b0339005ac49bc016b0e57005ac2c94016b0e9d005ac24a4016b07fb005ac022c016b12b3005ac290c016b01a1005ac10ec016b0f4d005ac1ff4016b0b29005ac4a74016b10f9005ac03f4016b0db9044e4022e011600b5805a8307a040b02490102c23bc040b01e90102c27ac040b09d90102c1ab4136d01e98124807a607ba01e987d8807a61c46101680e9c340c03a70d1500e9c1e7c03a707a300e9c1e9c03a70f8700e9c1e9403a707a100e9c2ea403a7046f00e9c1f2403a707c500e9c11f403a7047b00e9c34ac03a7124300e9c32cc03a7118900e9c2eb403a7085900e9c2d1403a710b500e9c2d8403a7065f00e9c2b1403a707bb00e9c2a6403a70c8700e9c112403a700d700e9c035403a708ef00e9c1ffc03a7088500e9c0b3c03a702c700e9c074c03d3069700f4c0c4c03d3124900f4c0a5c20d901d384778074e046e01d3843c8074e0f9201d3823e8074e0e1201d387d88074e119601d3839f8074e0e8201d384208074e052a01d384938074e1fca091880cec340c033b0d1500cec1e7c033b07a300cec1e9c033b046f00cec1f24033b07c500cec11f4033b047b00cec1144033b0c9700cec4914033b030b00cec0c3c033b) (ReplayFast.packedGroup 1 0x5ac340c016b0f87005ac1e94016b07a1005ac2ea4016b019d005ac4064016b0249005ac3454016b079f005ac1e8c016b))))
def a14 : List (Nat × Nat) := [(69,0x12f05b01d807c03701800a404c008), (90,0x38a0fe07e03e41ee0f007403781b00d606803301800bb05c027c1380980480238100020), (104,0x38a0f9070830013e09d), (120,0x38a10107c83dc1c20d606002ec14009f), (186,0x3f81ee0de06b034019e0ca050027c13408e), (206,0x38a0fe07e03e41ee0f006f03581aa0d006002ec13e09c0480200040019), (244,0x7c83dc1c80de06d833c17c0bb05b827c10803a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10780528041e1792010782258041e05f20107841b8041e1d3a010785a38041e19ee07fc805ec19b4017b046f005ec0f7c017b0a9b005ec2214017b016b005ec073c017b0659005ec26ec017b0a0f005ec2954106d006f820e801be082a006f8208801be1a06006f81c5801be1d1a006f868a801be0f3e006f83d1801be0f4e006f8068801be1f0e006f83d2801be0f42006f85d7801be2502006f80d1801be0836006f823c801be0892006f81d1801be08de006f85d6801be1c6e006f85b0801be017a006f80bb801be08a6006f81ef801be110a006f832b801be01de006f807c801be0366006f80ee801be00de010783dd8041e09aa010780a38041e158a0107817a8041e1f2a010785fa81fda00df0bad0037c112400df06570037c03bc00df01f30037c06cc00df0d150037c1e7c00df07a30037c1e9c00df07ab0037c1ebc00df081d0037c2bbc00df07b50037c4a0400df047d0037c11ec00df006f0083c1ee4020f0b9b0083c12f4020f0c2d0083c2b14020f0107009ac2acc190d006f8940801be0892006f83cc801be157e006f83d1801be0f4e006f87c3801be08f6006f80e8801be039a006f80e7801be0fee006f87ca801be05ea006f86bd801be0ffe006f87c8801be0342006f87ad801be14b2006f86b6801be026a006f803782e3202ef041500bbc107402ef041100bbc340c02ef00d100bbc2eb402ef0b6100bbc38dc02ef0d1500bbc1e7c02ef07a300bbc1e9c02ef0f8700bbc106c02ef047900bbc112402ef128100bbc11f402ef047b00bbc11bc02ef00b500bbc406402ef07f700bbc114402ef030f00bbc316c02ef118900bbc216402ef0b4500bbc42d402ef0ac500bbc1ee402ef07bb00bbc2dec02ef118700bbc07cc02ef0d9900bbc204c02ef0f9100bbc0be4110900bd820a802f6083a00bd8208802f61a0600bd8068802f6175a00bd85b0802f61c6e00bd868a802f60f3e00bd83d1802f60f4e00bd820d802f608f200bd8224802f6250200bd823e802f608f600bd8237802f60e1a00bd8387802f602ee00bd805a802f6085a00bd812b802f60fee00bd85bf802f6248600bd8659802f6231200bd842c802f6168a00bd885a802f6158a00bd83dc802f60f7600bd80e8802f616f600bd854c802f603e200bd8643802f60c8a00bc80d1c0e8c0347035100d1c096c14250177822b805de083a0177820a805de082201778681805de016a017785d6805de16c60177868a805de0f3e017783d1805de0fee017783d3805de0892017787c3805de0f4a017783d0805de08360177823c805de250201778237805de014a017786cd805de05f201778134805de0ffe017785d4805de0cbe0177875f805de0366017780f9805de028e017780d5805de1316017785bd805de02ee01a383dc8068e158a0f9480a3c3454028f079f00a3c1e8c028f07a700a3c1eac028f07af00a3c2074028f0aef00a3c1eec028f04d500a3c2ecc028f04bf00a3c3e44181900a5822b802960e1a00a5805a8029607ca00a581f38029607d600a5823780296082a00a58208802961a0600a581c580296083600a5823c8029601a200a583e480296074600a587c3802960f4a00a583d0802960f8a00a5823e8029608f600a5822e8029608e200a584f58029620aa00a5839a802960e7200a58230802960e9600a583a68029613be00a5850c80296033a00a581a580296067200a5839480296142600a587468029604d200a5868a80296175e00a5844280296175200a580e9802960f3e00a5832c80296129a00a583d180296089200a583d380296028e00a5846f802961a5600a5892180296196600a5886e802961f4600a585d680296156e00a58223802961d7e00a5801c80296020600a480a3c3454028f079f00a3c1e8c028f07a700a3c1eac028f07af00a3c2074028f0aef00a3c1124028f065900a3c1c34028f07c900a3c1f14028f047d00a3c108c028f06a100a3c1c24028f044b00a3c395c028f014700d1c05c403470bad00d1c1fdc03470ff500d1c2d8c03470ebf00d1c134403470b9b00d1c07cc034701d103cc405c60f8a0171823e805c608f601718712805c618a60171825a805c6094e01718257805c60966017180b88068e032e0b8680a3c1124028f045700a3c1c34028f07c500a3c11f4028f047b00a3c0814028f07ad00a3c3894028f0d3b00a3c314c028f0db900a3c1ec4028f04b500a3c12bc028f04b300a3c065c028f014700d1c068c04130a9908d74081608920205832c808161a2a020583cf808160f4602058590808160f3a020583e28081608f6020585d6808160fee020585b1808161d7e0205871a8081618de020580f9808160c5e0205801c808160ce6020586868081615d60205855f81eea03a709d900e9c1a5403a706ad00e9c237c0e11019d848380676075a03608078c1f2401e303a30078c1f1401e3047d0078c0d5401e30df50078c08a401e302270078c241c01e306a70078c1a8401e309410078c0ebc01e308c90078c27640ec900b5820a802d6082200b58681802d6083600b5823c802d601a200b583e4802d6074600b587c3802d60f4a00b583d0802d60f8a00b5823e802d608f600b58078802d6086600b58135802d6076600b581d7802d604d200b5868a802d6175200b583cf802d60f4600b583d3802d6033a00b5880c802d6049200b5805a8074e084e01d381aa8074e1bea01d381148074e120e01d3820f8074e193601d381898074e192601d388718074e0ffe01d381fd8074e175a01d3842c8074e167601d385a28074e218a01d3885a8074e202e01d385b08074e0cbe01d383ba8074e1f2201d381ee8074e020201d384428074e192a0d42805ac1f24016b03a3005ac0344016b0479005ac106c016b0415005ac1044016b00f1005ac10cc016b026b005ac0ecc016b0d03005ac3e1c016b07a5005ac1e84016b0269005ac2ea4016b019d005ac4064016b0249005ac0f9c016b03eb005ac0e2c016b00b500e9c1e0403a70a1900e9c0cc403a70e6f00e9c0fec03a7036100e9c1d34202d) (ReplayFast.packedGroup 3 0x4d50083c2ecc020f04c70083c207c020f0c2f0083c3e44020f019705ab402f6083a00bd820a802f6082200bd8681802f601a200bd87c3802f60f4a00bd83d0802f6071600bd8746802f6175e00bd868a802f6250200bd80d1802f607ce00bd81f5802f6083600bd823c802f6089200bd81d1802f608fa00bd8237802f60f5a00bd863a802f61c4a00bd864c802f6192e00bd864d802f61a7600bd86f3802f60f6200bd825a802f6095e00bd8259802f6226600bd8862802f6216a00bd8509802f61bb600bd8219802f604d200bd812b802f603ce00bd80f2802f603de00bd80fa802f603ee00bd85d4802f61ece00bd80bf802f6088200bd805e8041e016a0107880c8041e14ea010782538041e02e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xba90052c197c014b00ef0052c07cc014b01dd0052c095c014b047d0052c11ec014b030b0052c1dcc014b077f0052c3454014b079f0052c1e8c014b07a70052c1eac014b07af0052c2074014b0aef0052c4a04014b01a30052c106c014b046f0052c4064014b00a50083c0f74020f02f90083c405c020f03370083c241c020f04730083c1e64020f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x38b0052c3a34014b00bd0052c2eb4014b0b610052c1124014b04790052c38dc014b0f870052c1e94014b07a10052c0e8c014b006f0052c0da4014b0a130052c09a4014b) (ReplayFast.packedGroup 0 0x52c1054014b041d0052c1044014b0d030052c0344014b))))))
def a15 : List (Nat × Nat) := [(55,0x197838a10107c83dc1c20dc067832017e09f), (82,0x38a10107c83dc1c20dc06b033c17e09f), (90,0x1c508083e41ee0e106b030017609f), (94,0xcbe1c508083e41ee0e106e033c17e09f), (120,0x7142020fe07d03841b60d806b03001740b805b027c13408f), (206,0x4041f40ee07083781b60cf065031813408e), (233,0x7403901b00d606a03401980c606282d8130097)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x229003bc109c00ef0269003bc099400ef026d003bc09ac00ef0433003bc02d400ef0415003bc419c00ef047d003bc4a0400ef0a4f003bc226c00ef0c9b003bc1a9c00ef06a9003bc0d7400ef0351003bc029400ef00770087c29fc021f07f90087c219c021f0c930087c438c021f07a30087c2164021f079f0087c2b14021f0d070087c1eec021f010f00a3c041c028f008300a3c04d4028f00db00a3c3374028f0a6f00a3c1bc4028f06cb06cf404d60ff2013583d1804d60f3e0135888f804d616760135842c804d623c601358734804d61cd6013587dc804d610d201358537804d614f60135837a804d60d960d9e8087c1104021f009b0087c47dc1af50107853f8041e2572010786728174200ef0433003bc09ac00ef026d003bc099400ef0269003bc109c00ef0df5003bc08a400ef00b5003bc419c00ef1281003bc029400ef0a9f003bc207400ef047d003bc11ec00ef0313003bc226c00ef0a4f003bc01dc020f07bb0083c493c020f12530083c2b14020f0f410083c2164020f0c930083c317c020f07a70083c1f9c020f07a30083c3954020f0a790083c205c020f079f0083c343c020f0d070083c197c020f066b0083c0354020f00f30083c03d4020f01010083c0ed4134100d583d38035614f200d5823e803560d5200d5835380356193600d5893b803561b4200d58623803560de20d9e803bc10cc00ef026b003bc09b400ef0265003bc09a400ef0427003bc37d400ef0229003bc02d400ef1067003bc4a0400ef00a5003bc0d5400ef0351003bc0d7400ef1245003bc326c00ef0f87003bc105400ef075d003bc095400ef03a3003bc01dc01ab1277006ac30ec01ab00d50083c2984020f0bc3080c401de002a00778833801de248a0077844d801de149e007787c3801de08fa0077823d801de00ee0107853c8041e0ffe010783d38041e0f3e010786498041e21c6010789218041e1a1e010786838041e246e010783f08041e230e0107831a8041e0cbe010783358041e01de0107807c8041e03e6010784c48041e08e6010784dc8041e1536010785408041e20460906803bc005400ef1067003bc226c00ef0a4f003bc11ec00ef0097003bc1de400ef00f5003bc01dc020f0c930083c1e9c020f07a30083c1e7c020f0d0f0083c341c020f06350083c2d44020f11f90083c1f7414ed0077800a801de012e007783bc801de01ea007780d5801de171a00778833801de248a0077844d801de08f60077820a801de10b200778078801de0f4e007783d1801de0f3e00778683801de223e007781da801de0266007780a7801de1b32007786bd801de08de0077803b8041e1cb6010788fb8041e07a609cc8078c1de401e301f30078c040401e301ab0078c226c01e30a4f0078c11f401e3047b0078c438c01e312430078c461c01e30d990078c319c131100a58833802961f0e00a583d2802960f4200a5823e802960d4e00a5864d80296113600a585278029608f600a5820a802960eba00a5820f802961a2a00a58052803c60f1200f18658803c6175a00f183cf803c60cbe00f18335803c60f4600f183ff803c60f4e00f18649803c621c600f18921803c610b200f1859b803c6167200f1859d803c6218a00f188f1803c6158a00f1867f803c60f7600f1800a803c6230e00f18077803c6190e00f18080803c603e600f18699803c6131200f183fd803c608e600f18916803c602220130805ac09a4016b0265005ac09b4016b026b005ac10cc016b0d03005ac02d401e30d150078c02f401e3079f0078c2d8401e307a30078c1e9c01e300f10083c11ec020f047d0083c4a04020f0f870083c293c020f089b0083c4914020f0c930083c438c020f07ff0083c490c020f0cb10083c2164020f11e30083c197c020f0ac50083c1ee4020f07bb0083c359c020f0ddb0083c07cc01dd00f1868a803c60f3e00f183d1803c60f4e00f183d5803c60f5e00f1840e803c615de00f18238803c608ba00f1882f803c61cca00f18838803c61fa200f18251803c6234e00f1897f803c61b6e00f183d8803c6020200f183d6803c60f5200f18978803c6173600f187c8803c6033e0ed2805ec2eb4017b04b5005ec12cc017b0c9b0598402d61a0600b58052802d620be00b58731802d610ba05a08052c3454014b079f0052c1e8c014b07a70052c3e1c014b0c9b0052c324c014b07ff0052c2eb4014b08590052c035c014b07bb0562401be0746006f823e801be08f2006f820d801be083a006f820a801be0822006f81c5801be07d6006f81f3801be01a2006f8681801be00de00a5838a80296075a00a581d780296014a00b5805a802f6203200bd895d802f60e5600bd8394802f602ea00bd8213802f61bea00bd8114802f601e200bd8350802f60d5200bd886b802f6059600bd8493802f6044600bd864d802f6083e00bd87c3802f60f4a00bd83d0802f61a2a00bd83cf802f60f4600bd83d3802f6192600bd8871802f60ffe00bd85d6802f60fee00bd842c802f6167600bd85a2802f6218a00bd885a802f6013200bd892f83cb2014b047d0052c1c54014b070f0052c1c94014b03df0052c1c84014b08f10052c1e04014b0a4f0052c0cf4014b0df50052c40f4014b08c10052c092c1281006f820e801be1f0e006f83d2801be0f42006f820a801be0822006f8681801be01a2006f81f3801be0716006f823c801be0892006f81d1801be2502006f823d801be08de006f822e801be08e2006f8746801be175e006f805e801be175a006f8037802961c6e00a585b080296089600a583b98029606d200a585098029604d200a585d4802961ece00a5832f8029601de00a5807c8029601ee00a580f980296014a010782298041e07be010783908041e110a0107843e8041e0846010784b88041e15da010784fa8041e006a010783398041e020e010f855f8043e0f32010f84dc82baa020f0d150083c1e7c020f07a30083c1e9c020f07ab0083c11f4020f047b0083c1eec020f04d50083c131c020f11a70083c3a24020f010f0083c26ec106d) (ReplayFast.packedGroup 3 0xa5842c802960f4600a58562802960f3e00a583e6802960f7600a5868380296014a00b58220802d6012200b5804d802d6150a00b586bd802d60e0a00b581e6822ba014b07f90052c1e8c014b079f0052c447c014b12810052c2164014b0b3b0052c219c014b0d290052c29fc014b047b0052c11f4014b12430052c041c014b01e30052c020c014b00a5005ac374c016b0e69005ac39ac016b0ad3005ac3ee4016b01fd005ac21a4016b0a6f005ac2a14016b0a7b005ac42141af500a583fc8029601be00a5806d8029619ba00a58537802960dfa00a583658029605ca00a58171802961ba200a5821d802960eb200a5880c80296130a00a5880b80296086e00a581f18350200ef0df5003bc107c00ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb888e8036e1a1e00db86838036e02ce00db80038036e0c6a00db800c8036e15ae00db802082632016b07a3005ac3984016b079f005ac3944016b0d15005ac0244150900a5853f80296083e00a5823d8029608fa00a5852780296113600a5864d80296248a00a586498029621c600a58189802960d4a00a583548029610ce00a585d6802960ff2) (ReplayFast.packedGroup 0 0x36e0f7a00db832d8036e012200db804a8036e02a2))))
def a16 : List (Nat × Nat) := [(55,0xe284041f20f7070833c17e09f), (59,0x3f81f20e1067828413e08f), (82,0xe283f81fa0f806002f815c09f04e026812c090042810004000e), (90,0x18d03880f1057024006202f), (94,0x7f03f01800900428100040010), (106,0x65c0e283f81fa0f9057021408203f), (109,0x5fa0e203c413809803c8134092031017808002200e), (120,0xd6265d0e2830010a08003f813c08203e01800bc04000e), (131,0x5d00e284401980c8060013c080030010007402200e), (154,0x358997838a12e07e83e41980c80600290128064027810007c030017804401c004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4983de801260cb200498731801260f82004983df801261db20049874380126010e004980e28012616f2004987698012601420049861880126035e09c0800dc1f04003707bd000dc3b6400370b09000dc384c1669000b82198002e04d6000b81368002e04ca000b82138002e04aa000b86fa8002e0452000b812d8002e04b2000b803b8002e014a000b83de8002e04d2000b800d8002e06c6000b804a8002e0016004982ce801260b3e0049824f801261ed2004982d1801260b3200498651813ba0017026d0005c2a3c001707a50005c09a4001702650005c09ac001704330005c002c00930049003fc01c400ff0501003fc140c00ff0e01003fc13f400ff0505003fc055400ff018f003fc067c00ff01fd003fc3b4c00ff01b104c0401c61cc6007183df801c60f7a00718132801c604da00718219801c60cb200718038801fe0bbe007f82ea801fe0a6e007f82f2801fe000e007f80aa801fe0c6a007f80cf801fe166a007f804f82d4a00e307bd0038c196400e307c10038c107c00e302690038c099400e3026d0038c10cc00e30071003fc01fc018b0a8d0062c175c018b05310062c344c018b05630062c1fe4018b019f0062c1e8c018b0ed30062c1e7c018b00870062c0214018b00890062c4bac018b0f490062c3a1c1c2d00718136801c600e205d2804ac0d8c012b087b004ac1f0c012b07bf004ac105c012b10b9004ac2e5c012b0a05004ac0f2c012b0739004ac0f44012b03f9004ac1b74012b119f004ac239c012b07490169401fe000e007f80b3801fe1866007f86a2801fe02aa007f80fe801fe1b96007f831a814e200e300070038c059c00e307bd0038c196400e3026d0038c29fc00e307ab0038c1ebc00e3081d0038c2bbc00e302650038c10cc00e30bb30038c14d400e30e730038c3e0400e301b70038c466c00e300350417401260f860049837e801260882004988978012601220049804a80126007200498634801261f5e004981e780126043e08ae801cc0f2c254d000b83e08002e0f7e000b83de8002e151e000b83d28002e0f42000b868a8002e0962000b85d68002e1752000b85d78002e1ece000b825a8002e0902000b82558002e1f9a000b87c48002e0cb6000b83d68002e02ce000b8005800e60f620039801a800e6091a00398417800e60d920039803d800e6009200398038800e60072007f804f801fe12e6007f802a801fe0386007f85a3801fe1472007f888e82d1200e307bf0038c1bbc00e307c30038c110400e3112f0038c3ff400e310b905a2400e61cc6003987ec800e60f82003983de800e612fe003985c5800e6038e00398239800e61472003985cb82d12003707c1000dc1efc003707bd000dc2a3c003707a5000dc1e8400370433000dc031400370e63000dc006c007300390038c12c400e30ba90038c2ebc00e30f670038c120400e304ad0038c12ac00e30fcd0038c3e2400e3065b0038c059c00e300350038c20bc00e30bd90038c01ec00e300550038c021c00e3097f0038c027c14bd00358731800d62012003583de800d6006a00718639801c600da00718057802aa00730fd9001cc1f04007307bd001cc107c00730071001cc176c007305d5001cc14dc007304d9001cc140c00730565001cc178400730019001cc001c00730151001cc18d400730659001cc466c00730b35001cc2a8c00730dcb001cc00d400730039003fc013400ff01630405401c60f82007183de801c6151e007183d2801c601b60071826f801c609fe00718687801c61c020071827e801c60a0a0071800c801c60f3e00718518801c60f4600718038801fe00fe010f80418043e0ff2010f87698043e0f5a010f80d48043e034a010f80cf8043e0f62010f86bc8043e167a010f85a28043e17ce010f888e8043e03361204806dc398c01b707c1006dc1efc01b707bd006dc036c021f06350087c14c4021f05330087c3414021f01670087c001c021f01510087c25ec021f00410087c020c021f09390087c2fe4021f009f05bc4036e0f7a00db832d8036e1cc600db88048036e0f8200db83df8036e14fe00db806d8043e137e010f806f8043e0fa6010f82988043e0ba2010f86898043e0f62010f84178043e10b2010f88cd8043e1db2010f87438043e00f6010f84488043e0846010f80028043e02a6010f80438043e12fe010f85d88043e0ae2010f821b8043e0d92010f83778393201bf0167056b4036e008200db806d8037e0a6200df82998037e1a0a00df80a882be201b700af006dc010401b70055006dc196c01b70bdd006dc036c01bf0019006fc2e7401bf05dd006fc20bc01bf01b7006fc00d401bf006d00554036e12f200db85188036e1a260b088062c1484018b059f0062c127c018b0f690062c1664018b059b0062c13bc018b00190062c196c018b01510062c059c018b00070062c2b5c018b004104c64006e0882001b83e18006e0dfa001b843d8006e0f7e001b85478006e0f4a001b88978006e003600c5842c803160f6200c583d680316175a00c583fc80316012200c5804a803161cbe00c5805a803160b1600c58634803160dde00c587fe803161ff200c587d9841aa0037112f000dc1104003707c1000dc1efc003707bd000dc2a3c003707a5000dc1e8400370433000dc117400370b95000dc2b1400370d7b000dc1f34003707bb000dc105c0037083f000dc196c003701b7000dc02d4003707f9000dc2c6c003707ad000dc2a34003707b1000dc2a24003700db000dc345400370ba9000dc2ebc00370f67000dc431400370167000dc002c0037048d000dc4474003706c9000dc1bbc00370075000dc006c018b00c5006fc25d401bf0423006fc35c401bf1033006fc4bf401bf03c70468403161cc600c58804803161fb200c583e0803160f7a00c5820f8031600aa00c5805780316018a00df85ec8037e12d600df87f78037e105e00df80b78037e107200df8036802aa001701670005c196c001701930005c019400170ca10005c002c01bf0073006fc070c01bf099f006fc194c1325) (ReplayFast.packedGroup 3 0x1900a8c01941815014f81bf8053e0d8a014f83b08252a028f036900a3c1f0c028f06fd00a3c1efc028f07bd00a3c0c54028f037700a3c24ec028f093f00a3c243c028f03ff00a3c101c028f02c300a3c1a7c1f95010f81b48043e0f86010f837e8043e10f6010f81128043e0452010f86fa8043e0746010f81cb8043e060e010f80628043e01b6010f81e78043e13c6010f81738043e1cea010f81ff8043e14a2010f81bb8043e06fe1018806dc0c1c01b70369006dc247c01b70921006dc0cc401b70353006dc1a6c01b7090f006dc0ddc01b7037f080c40316066600c581e48247a00ff0a7f003fc1eac00ff07af003fc2b1400ff1115003fc216400ff079f003fc1ec400ff07a3003fc1eb40ff1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49f00b5c381402d70ba100b5c3da402d7059b00b5c13bc02d7059d00b5c1e7402d70153000d405461d3a015183de805461cc6015180a8805ae0962016b825a805ae095e016b87768123202a3015100b5c05ac02df05d900b7c14d402df057500b7c006402df00650605405ae033e016b84c1805ae0362097c80a8c14e402a305dd00a8c15e402a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe9d00a8c119c02a307c300a8c1bf402a3042700a8c24ec02a3090f00a8c222c02a3047900a8c101c02a3042300a8c3f2c02a3046300a8c111402a3015100b5c148402d7) (ReplayFast.packedGroup 0 0x2a3))))))
def a17 : List (Nat × Nat) := [(5,0xfe07e838419e0c8050827c11e040), (13,0x57e2aa07100a0038018008003a01900a004401c004), (26,0x1c403b016007002f0100064028007), (28,0x3f41e20e106803341760b0), (36,0xd5e5540e203f810a07903880c005e01d00c804401c00b), (56,0x7101fc0f807803841900a104f8214080030017806402200e), (63,0x3b51554180040), (74,0xe203f41e20e1067833417c096), (98,0x3f41d60dc068033c19a0c4), (109,0x7603841b80cf066832411e085), (111,0x8c01e40920380100064028011), (135,0x3880fd070833c19a0c905f027c13408f), (163,0x3880fd07683841bc0dc06b833c1920c405f025811e085), (167,0x3f41c20dc06a8324188085), (168,0x1c407f03f41f40f807803b41c20de06e03601a00cc06483181880c005f02b81500a404e026012008f02000a8040004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15383d68054e0f5e015383d48054e1592015385928054e1a1e0153868a8054e1a02015389758054e0f3a0dee80a3c36b4028f0fd900a3c2174028f07bd00a3c195c028f00ef00a3c06cc028f00f700a3c1efc028f014700a9c21dc02a70da500a9c027c02a7085900a9c3d2402a707b100a9c2c9402a707ad03d44051e1b5a014787ec8051e10ba014783de8051e0cae014780778051e03660147807e8051e01ee0147807a8051e0f7e014785488051e0f42014780a38054e0ece015380b78054e02a6019b85d48066e1712048a80b7c29e402df07a700b7c1eac02df07dd00b7c16bc02df05b100b7c148c02df0ff702784051e0a4a014782508051e0b5a0147800c825e2014b06dd0052c1d7c014b02d30052c1d24202d000b86fa8002e1136000b83e18002e0dfa000b84e98002e10f6000b83df8002e04aa000b812d8002e021e000b81b48002e04b2000b81128002e0452000b81d18002e014a000b81738002e028e000b81d58002e071a000b81d78002e0016016f80b78066e02d608fe80a3c226c028f07c300a3c21ec028f06fd00a3c0b9c028f09d300a3c1efc028f036900a3c0e8c028f0cdf00a3c0544028f093b00a3c05bc028f041700a3c3fec028f016b00a3c051c0337101900cdc0c24033706c504a54054606ee015181bf84062014b089b0052c1f0c014b03f90052c0fdc014b000b0052c029402a3037700a8c0dfc203100a5844d8029613a600a583e1802960f7e00a581b480296127600a5820b805420017089b0005c274c001707bf0005c0da4001703ab0005c408c001703150005c051c001701770005c0d7c001703bf08194000600ee0001812c8000604b600018112800060452000186fa8000604aa000182138000604ca000181368000604d60001821980006074600018052800060f7e000183e18000610f6000184e9800060016000181b480006021e000180008066e0756019b88118066e071a019b81d78066e062a019b849f8066e02ee019b80cb8066e06be019b80cd8068607ee01a1873780686077e014680cdc1bf4033702e700cdc05bc0337101f00cdc1cec11fd0197837e8065e1022019781fb8065e0eb602e68000c09540003025b0000c10cc0003026b0000c09b4000302650000c109c00030df50000c08a4000302590000c01dc000300a50000c002c0003010f0000c0da4000307c30000c1bf4000309d30000c21ec000307bf0000c0894000303a30000c0004032f008300cbc105c032f03b100cbc0544032f02e700cbc240c032f06dd00cbc1d7c032f016f00cbc337c032f033700cbc0d4c032f101700cbc05dc032f074500cbc1d2405a501778445805de0d4208de80b7c1d8402df101900b7c0c5402df093f00b7c467c02df075700b7c1d6c06bd015181fc8054607ee015181fe805461022015180a380546203201518184805460d8a094a80a3c0c54028f093f00a3c0d7c028f03e304994020e1276008384508020e06ee008381bf8020e07f210188000c09540003025b0000c10cc0003026b0000c09b4000302650000c109c00030df50000c08a4000302590000c01dc000300a50000c002c0003010f0000c0da4000307bf0000c1ef40003041f0000c09a4000301470000c1a84000306a90000c0c340003016b0000c405c000309ff0000c0004010705210041c167c0107049f0041c381401070ba10041c3da40107059b0041c13bc0107065b0041c1e740107008300a8c167402a303cd00a8c40cc02a303b700a8c244c2499008388088020e02a6001a8000c37d4000301470000c1aa4000304330000c09ac0003026d0000c0994000304270000c0954000302290000c096c000302590000c01dc000300a50000c1efc0003000b0000c1a840003030d0000c05ac000310170000c27fc000306a50000c043c000307c30000c1bf4000307c10000c1ef4000302690000c398c000301510000c11ac0003112f0000c05c4000309290000c22940003082d0000c10ec0003016f0000c054c000300010041c25ec01070e490041c020c02ef057900bbc344402ef019f0769405be0962016f825a805be17e6048c8000c44bc00030e630000c1ef4000301530000c05bc000300650000c00140003000100bbc3e4c02ef0e010579405be225e016f853f805be0f56016f83d7805be0aee016f8271805be0a3a016f8688805be00920b0880b5c1f0c02d706fd00b5c21ec02d703f700b5c1d4c05cd015186fa80546061a015181b4805460452015181368054604d6015181d18054602a2016b8220805ae1d3a016b820b805ae2066016b849d805ae065608ce80a8c37d402a3030d00a8c095402a3025b00a8c043c02a3036900a8c08a402a3042700a8c09b402a3026b00a8c0e8c02a3015100b5c105c02d7103300b5c273402d7032b049d405461cc6015187ec805460f86015183e0805460f7a015181348054604ca015181368054604d601518219805460bb20151828080546095e0151829a805461ce6015187c0805460aea0151800c8054600ca0151889380546000a01518551805460172097e80a3c0954028f025b00a3c10cc028f026b00a3c09b4028f026500a3c109c028f0df500a3c08a4028f025900a3c01dc028f00a500a3c002c028f010f00a3c0da4028f07c300a3c1f04028f07bd00a3c107c028f022500a3c09a4028f03a300a3c051c02a3014f00a8c406402a30e7500a8c337c02a303f900a8c10ec02a3075300a8c278c02a3029b00a8c0a7402a3035300a8c0f3402a3029f00a8c3f5402a30e9d00a8c054402d7045500b5c0ec402d7094f00b5c1ba402d7092b00b5c108c02d7016b00b7c398c02df016f00bbc140402ef04af00bbc14d402ef0e7300bbc15d402ef11270432405be02e2016f80b7805de09620177825a805de17e6048c80b8c176c02e305dd00b8c2fcc0ae5016f80a9805be12f6016f8724805be00a6016f8020805be09c6016f828e805be1a22016f85ec82fe202d7059f00b5c127c02d70f6900b5c166c02d704ef00b5c167402d7065b00b5c054c1b95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x26b0005c10cc001703a30005c226c001703690005c043c001707bd0005c1efc001707c30005c21ec00170fd90005c2174001706570005c002c028f035300a3c065c028f070f00a3c39d4028f038d00a3c0fe4028f033700a3c10ec028f0a4b00a3c051c0343045500d0c0ec40343008300d0c253c03430d5f00d0c0f340343046d00d0c3f5403430dad00d0c3a7c034300f700d0c03f40343010100d0c07240343019b00d0c1e8c034307a700d0c1eac034307af00d0c207403430aef00d0c451c0343015300d0c2b1403430f7d00d0c2164034307b100d0c1eb4034307a900d0c1ffc0343097d00d0c21dc0343086500d0c30ac0343019f00d0c0284034309c1073f4066e0f3e019b85418066e1a1e019b85368345202a707cd00a9c2f5c0f750147821d8051e1136014783e18051e0dfa014783de8051e0cae0147842e8051e1fb20147843d8051e0f7e0147849d8051e02ee0147823c8051e082e014782318051e1a9a014780778051e01f20147807d8051e0366014780e48051e014a014787fd8051e08ce014786af8051e1faa014786d68051e028e015380a98066e02de019b83ff8066e0f52019b83d68066e0f62019b842c8066e168a019b85628066e1306019b885b8066e0f9a019b83dd8066e036e0eaa80b7c1e7c02df0a8300b7c343c02df0005068a4054e1b5a015383de8054e0cae0153842e8054e1fb2015386938054e10ee015386d28054e164e0153842c8054e0f4e015383d88054e0f56) (ReplayFast.packedGroup 1 0x1700010005c01dc001702590005c096c001702250005c08a400170df50005c0954001704270005c09a4001702650005c09b40017))))
def a18 : List (Nat × Nat) := [(0,0x7f03f41c20cf050827c11e040), (5,0x7f03f41c20cf064828413e08f), (65,0x10007e83b01c20de06e03401920bb), (82,0xfd07b03d41d40e905f02dc164096), (168,0x7083681b20c9), (169,0x3b585e01fc0f804001d00b0037), (181,0x3880fd07683ac17c09a), (183,0x5f80540260120009), (184,0x7f03e01980c005d82a00e204c02000ec06e02f), (187,0x1d00d8068032418c085), (203,0xfd06d03301960be05d82c813408a), (205,0x5f80e204a02300a804c02400b0041)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fd00aec1ef402bb065700aec217402bb100900aec3f6402bb087b00aec1f0402bb07bf00aec107c02bb07bb00aec455402bb015300aec06dc02bb046d00aec23d402bb046300aec064c02bb010f00aec1b2402bb06ef00aec1bac02bb069d00aec1a8c02bb092700aec249402bb043700aec0a1c02bb044100aec02ac02bb087700aec318c02bb0d2700aec10ec02bb007b00aec385c02bb07fd00aec41cc1159011f83de8047e0cae011f842e8047e0f82011f85628047e0f76011f88aa8047e02a6011f80db8047e23b6011f83498047e11ea011f80c48047e1ada011f80d282df2009b01f30026c0724009b07bd0026c195c009b085d0026c1f04009b004d008fc1ea4023f07ad008fc2a34023f07b1008fc2164023f0e2b008fc2b14023f07cd008fc1eec023f0161008fc047c02bb015d00afc06dc02bf017d00afc2adc02bf069300afc075c02bf0c6506c84013601ee004d807c801360f82004d83de80136083e004d81348013604ca004d81368013604d6004d8219801360f4a004d80b3801360f9a004d85628013610b2004d83d880136001a004d853b801360976004d83e9801360a12004d829f801360f5e004d8743801360f4e004d831a801360f46004d84df801360f3e004d888a820ba001b01f30006c0404001b00ff0006c03f4001b00f70006c03d4001b00f90006c1ef4001b06570006c2174001b0fd90006c1f04001b02690006c0994001b026d0006c09ac001b04330006c003c001b01630006c057c001b000d0026c0134035307af00d4c1eac035307a700d4c1e8c035312e700d4c1e7c03530d2700d4c345403530d0700d4c3d2403530e87070b401360f9a004d8562801360f4a004d83d08013601ea004d83de801360cae004d842e801361fb2004d83e0801360f7e004d81328013604d6004d821980136103a004d85338013615de004d873f8013625fe004d8026806a625ae01a985d7806a6012e01a98619806a625f20f7c8026c075c009b01f30026c03dc009b00f90026c18d4009b004d00d4c25b40353097100d4c19ec035300a303b44003e0f9a000f83d28003e0f42000f83de8003e0cae000f842e8003e0f86000f83e08003e0f7e000f828d8003e0a32000f826b8003e090e000f89708003e1746000f86878003e25fe000f88178003e012e000f85188003e1bde000f87b28003e001e01a980cf806a625f6051280b3c1e8402cf01f300b3c077402cf01c900b3c041402cf010100b3c03fc02cf00fd00b3c03dc02cf00f500b3c03e402cf07bd00b3c195c02cf085d00b3c3f6402cf01a900b3c06cc02cf016700e1c047c03870ba900e1c2e8c03870d0f00e1c213c03870be700e1c025c03870a3100e1c35540387079f00e1c469403870d2700e1c003c0387111d00e1c1e8c03870cff00e1c1e9c038707ed00e1c1eac03870def00e1c1ebc03870ae500e1c3df40387015504bd406ce158a01b3842c806ce0f6201b383e0806ce14ee01b383e9806ce0f5e01b383d3806ce0f4601b383cf806ce1a1e01b3868a806ce1a0e01b3888a806ce154a01b38026846d20353085d00d4c3f64035307c100d4c1ef4035307bb00d4c4554035301b700d4c06a4036701a300d9c1ec4036701b100d9c31c4036701d700d9c3ba403670d9100d9c3f4c0367067d00d9c319403670b4500d9c44b40367078500d9c4a8c03670d0700d9c01d4223901b183d0806c6175201b18687806c61c1601b1804b806c61da601b180cf806c618ca01b185a2806c61d6a01b1860884472035307bd00d4c06dc035307a100d4c195c0353085d00d4c1f0c035307c100d4c1efc0353016700d4c047c03530a3300d4c2ea403530ba300d4c343c03530be700d4c11b40353009700d4c28c403530d5500d4c31a40353111d00d4c3d940353042500d4c0064035307fd00d4c067c0353050d00d4c0e5c168501a383de8068e0cae01a3842e8068e1fb201a383e08068e0f7e01a3853b8068e0fa601a383d78068e0f4e01a383d18068e25ce01a383cf8068e1a4e01a387668068e181201a386878068e1a2a01a386838068e1a0201a3831a8068e1d0e01a383ce8068e137e01a387598068e247a082e805cc03dc017300f9005cc1f04017307bd005cc29e401730a91005cc1e9c017307a1005cc1eac017307af005cc02e4034701a100d1c1ea4034707ff00d1c1e7c03470d0f00d1c345403470d0700d1c18d403470e8700d1c26fc0347082f00d1c44540347111f00d1c1f34034707b100d1c059c0fa501a180f980686039201a1807c806861fb201a183e0806860f7a01a183d680686151a01a183d88068610b201a1871580686158a01a183e6806860f7601a180b08068602ce01a1808f8068602ba01a185b280686174601a1855b806860caa01a1888b80686009a096c805cc2a44017301f3005cc0724017300ff005cc217401730fd9005cc1f0c017307c1005cc1ef40173041f005cc06840173079f005cc1ffc017307a9005cc1eb401730a8d005cc1ec401730859005cc38ac01730ac5005cc1f34017307bb005cc054c017301b7005cc194c017308f5005cc063c01730d79005cc064c01730b45005cc4aac01730b83005cc1fec0173111d005cc02e4034701a300d4c1104133501a383df8068e0dde01a383648068e087201a383e18068e0dfa01a3843d8068e0f7a01a388d88068e0f5201a383d68068e0f6201a3842c8068e1c5601a385628068e0f9a01a383dd8068e02a601a380db8068e08da01a3847a8068e0dd601a382318068e0d3a092480d0c03dc034300f900d0c1f04034307bd00d0c343c03430d1500d0c341c03430bbd00d0c3a1c03430c5500d0c15841c2d014780f98051e03920147842e8051e0f82014783de8051e0f5a014785468051e0f620147842c8051e1c56014785628051e0f9a014783dd8051e02a6014780db8051e0d260147847a8051e18ca014785be835e2021f00f70087c03e4021f07c10087c1ef4021f07fb0087c343c021f0d150087c341c021f0c550087c2ef4021f0e870087c157c1c2d) (ReplayFast.packedGroup 3 0x46d00b0c1a4c02c3046300b0c063c02c3019300b0c062402c3010f00b0c1b2402c306ef00b0c1bac02c3069d00b0c249c02c3092500b0c10dc02c3044100b0c21dc02c309a100b0c349c02c3007d00b0c20341345015f80e48057e0206015f80808057e0f7a015f832b8057e10ba015f88048057e1fb2015f843d8057e0f82015f83df8057e083e015f80db8057e17ae015f847a8057e08da015f83498057e08c6015f80c78057e0326015f80c48057e021e015f83648057e0dde015f83758057e0d3a015f84938057e124a015f821b8057e0882015f80558057e10ee015f86318057e1a4e015f86048057e00f6015f865e8057e1c2e015f888e847d202bb01c900aec040c02bb010100aec1f0c02bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10100b1c1ef402c7065700b1c217402c70fd900b1c1f0402c7018f00b1c063402c7019300b1c043c02c7007d00b1c3e3402c70e510805401f61a4e007d843b801f61342007d803e8058e101a09a280b0c1ef402c3065700b0c072402c311db00b0c040402c3085d00b0c3f6402c3087b00b0c1f0402c307bf00b0c107c02c309a900b0c23d402c3) (ReplayFast.packedGroup 0 0xb1c1e9402c7))))
def a19 : List (Nat × Nat) := [(6,0x18d838814107f03e01c20a104f81e00b204902080bc01c004), (7,0x31b07102fc12e09604a02200fe07c027013009003c012408202f010006001c004), (38,0x38814107f03f41f00e1064028413e08502c810405e00e), (62,0x25c0c003f01c80e0066032013808203e01e00ec070030017809804000e), (92,0x7102820fe07e83e01c20c80570270130090042810405c020), (135,0x2fd07102820c8054027013009002c0104050004), (143,0x1c0c38817e0bc03f81f007902c012408202f), (163,0x197c38814107f03f41f00e1064016008202f), (174,0x3b597e838814107f03f41f00c8060027013009004281e40b004902080bc04000e), (175,0x3b517e8388141064030017809c04c024010a08003f81e40b004902080bc04000e), (176,0x5fa0e205041900c005e027013009004282000fc07903b016009c04902080bc04000e), (177,0x3b518d8388141064030015c09c04c02400fc07903901a40cc058027012408202f013008001c004), (208,0xcbe5d20e205041fc0fd07c038419009c04c0164082020), (209,0x34407102fc12e08e04601900c004e026012008504001fc0f204802080bc04000e), (216,0x6b12fd071025c12c064026012008504001fc0f204802080bc03000e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf88b18003e001e004d80268027e0eea009f832f8027e0cc2084a8007c2a7c001f081d0007c2bbc001f11630007c4914001f089b0007c293c001f0f870007c11f4001f047b0007c03d4001f01f30007c003c013f00a3004fc2164013f0ac5004fc1f34013f07b9004fc1eec013f00d7004fc06ac013f00b9004fc3954013f07a7004fc438c013f124306ed4003e01ee000f807c8003e1136000f85278003e14f2000f83ff8003e0f4e000f83cf8003e1926000f86878003e1a2a000f86838003e10b2000f832f8003e0c6a000f85628003e0f9a000f83dc8003e01be000f85e381692000300770000c09640003025b0000c089c000302250000c08a400030df50000c0954000304270000c09a4000302650000c09b40003026b0000c10cc000300010007c002c001f000f004fc11ec013f047d004fc4a04013f0f87004fc293c013f0c9b004fc4914013f06a5004fc0c4c013f035d004fc0d44013f009f0066c03d4019b00f70066c07cc019b00cd0069c29e401a707ff0069c1e9c01a7079f0069c324c01a710e30069c490c01a70d0f0069c345401a70d070069c447c01a708590069c197c01a706350069c2b1401a707cd0069c1eec01a70dd50069c037c01a712770069c169401a70af70069c110401a70f910069c3e3401a70df70069c0f34168900cd87c380336014600cd842c80336158a00cd83e6803360f7600cd88aa80336017200cd822080336013200cd87c680336168a00cd81e680336082e08d0805cc06ac017300d7005cc11ec017300f1005cc2e34017307a7005cc10dc017307a3005cc1e7c01730d15005cc341c0173111f005cc19ac017303b5005cc04cc01730f03005cc366401730a7b005cc11bc1a8100a385278028e192600a383d38028e0f4600a3872a8028e0f3e00a386878028e1a2a00a386838028e16a200a386728028e0fba0a76804fc2a7c013f081d004fc2bbc013f0f87004fc1e94013f07a1004fc11ec013f047d004fc0c4c013f1245004fc326c013f004d004fc01ec013f0ac5004fc2164013f0c93004fc1e9c013f07a3004fc3954013f079f004fc343c013f0d07004fc197c013f066b004fc03cc013f0775004fc49dc013f0da1004fc311c013f00cd004fc034c013f0479004fc451c013f06fd004fc3744013f02e5004fc0b8c013f1019004fc1d64013f1017004fc278c013f03e3004fc285c013f074906a0401ee0f9a007b83dd801ee22aa007b8330801ee01ae007b83ba801ee0ef2007b8335801ee012e0bae8026c11ec009b047d0026c0c4c009b0c9b0026c3e1c009b0a790026c1ffc009b07a70026c1e7c009b0c930026c343c009b0d070026c2164009b065f0026c19ac009b0ac50026c1eec009b11550026c2b0c009b00ef0026c3e44009b0f8d0026c3dcc009b12770026c30ec009b108505a24003e0016000f80008003e00ee000f812c8003e04b6000f81148003e1bea000f812a8003e084e000f81368003e04d6000f82198003e0f7a000f83e08003e0f86000f87ec8003e13a6000f842e8003e0cae000f80078013601e6004d84fb801361fbe004d84188013625fe004d88aa801360f62004d8805801360f5a004d83d4801361f1a004d80b0801361ca2004d896f81292001f07bd0007c195c001f07bf0007c107c001f02690007c0994001f026d0007c09ac001f04330007c03d4001f00f70007c03f4001f00ff0007c0404001f01f30007c02e4001f004d0007c051c001f07a90007c043c001f07cd0007c0554001f000f003dc027c00f709c3003dc028c00f5009f83e68027e0f4a009f83d08027e0f7a009f832b8027e1ece009f831a8027e012e009f86198027e25ae009f86838027e25ee0548803dc1f3400f707bd003dc195c00f7085d003dc1f0400f707bf003dc2b5c00f709c3003dc00d400f711a7003dc027c00f712f3003dc20bc00f704cd003dc01ec1b65010f82198043e04d6010f81328043e04d2010f805c8043e009a010f80a38043e0f52010f83d28043e03e6010f80e48043e0202010f807f8043e01ee010f807c8043e10ba010f83e18043e0f82010f83de8043e04da010f80878057602aa015d83dd8057622aa015d80a980576036e015d80d1805760d26015d83d8805760362015d8632805761f7e015d86c8805760176098680aac29dc02ab07af00aac217402ab07c100aac2b1402ab085900aac1ec402ab07d300aac1e9c02ab07a300aac4b9c02ab079f00aac343c02ab0d1500aac341c02ab111509634043e0866010f81358043e04ca010f81348043e0172010f80268043e028e010f83d48043e0f4a010f80e48043e01fa010f83e18043e0dfa010f83de8043e0cae010f820f8043e04da010f80ae8043e02aa010f897f8043e040e010f80b08043e02be010f80878058e0326016385f18058e0ca609928087c1e94021f00f70087c1ef4021f06570087c2174021f02690087c0994021f026b0087c10cc021f010f00b1c058c02cf016700c4c153403130c55028b4059e0f4a016783d08059e01ea016781348059e04ca016787288059e02ce018985d1806261aaa04ec80b3c03dc02cf07bd00b3c195c02cf026500b3c10cc02cf0c5500b3c346425f1016383d08058e0f820163868a8058e1752016388d38058e09a2016389418447202c30f8d00b0c025c02c3009300b0c402c02c30e51024a4057e0f7a015f83df8057e0142015f80dd8057e08de015f83458057e040e015f897f8057e0202015f807e8057e0f86015f837e8057e0cae015f842e8057e1fb2015f843d8057e0f82015f843b8057e00fa015f821d8057e08be015f85df8057e05ce015f80878057e07ee015f83778057e206a02d280aac1e9402ab07a100aac072402ab010100aac03d402ab00f900aac1ef402ab065700aac217402ab0fd900aac1f0402ab07bf00aac107c02ab11db00aac057c02ab016100aac06ec02ab00a100aac058c02ab0e4f00aac264402ab0ba900aac2e8c02ab0d0b00aac195402ab069300aac025c02ab0bdd00aac2b9402ab0b3300aac055400f9) (ReplayFast.packedGroup 3 0x53805a83dea001f047b0007c11f4001f12810007c293c001f089b0007c326c001f12450007c0c4c001f000f0029c29fc00a708490029c02f400a708550029c219c00a707f90029c324c00a710e30029c490c00a707a30029c216400a70b3b0029c34a400a7079f0029c224400a70ac50029c341c00a707cd0029c1eec00a706350029c198c00a701f90029c461c00a7004d0029c376c00a70ae70029c337400a70a6f0029c024400a701070029c014c01370041004dc2f1c013700df02e8402460f460091804d802461cc2009180488027e1762009f884282a12009b06630026c18d4009b01e70026c0794009b0bc70026c037c0ba1000f854f8003e103a000f85778003e1136000f85278003e19f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11a90003c3404000f079d0003c006c000f0e630003c29fc000f07a90003c1f04000f07d30003c001c00e300710039c466c00e712f90039c385c00e7082f0039c270c00e7006d0039c28ac00e70073004dc021401370c63004dc046c01370e9b004dc2a1401370e5107f14014e158a0053842c8014e0f62005383d68014e0ff20053853c8014e225e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xac50003c2164000f07b10003c1eb4000f02650003c09b4000f0b2d0003c01fc000f02690003c1fe4000f07a30003c1e7c000f0d0f0003c18d4000f07bd0003c1964000f) (ReplayFast.packedGroup 0 0xf04330003c107c000f))))))
def a20 : List (Nat × Nat) := [(0,0x3f81fa0e1067828413e08f), (3,0xed41c407f03e01c20c8050827c10a04001800bc02200e), (7,0xe283f81f80f8067830017c0ae04f8270130096048021404000e), (38,0x5fc1980c806001f40f20400100074032011), (41,0x1da83880c00570240080031), (61,0x1dacba414007f03e018009c048010405e020), (72,0x3a098d01c80c005d82dc15c09002000c405e011), (81,0xd601c5088032015c09c04c024010a04f02080bc04000e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b0002c0964000b00770002c0004000b000f0002c1ef4000b07c10002c1f0c000b0e650002c274c000b0ac50002c2164000b07b10002c1eb4000b07a90002c001c000b00050006c29e4001b07ff0006c1e9c001b079f0006c1eac001b0d0f0006c3454001b0d070006c1ebc001b06350006c2074001b11150006c2bbc001b11630006c27dc001b00f90006c03dc001b0e870006c26fc105d00058213800161bea000581148001600ee00058000800160866000581358001604da000581328001604d20005812d8001604b2000580078001613a600058003800161cca000585628001610b2000583d8800160f5a000583d4800160f4a00058002800360132000d804b800360126000d8047800362016000d888e83452000b04330002c09ac000b026d0002c0994000b02690002c109c000b0df50002c08a4000b025b0002c0964000b00770002c0004000b000f0002c1ef4000b09d30002c001c000b06570002c2174000b0e650002c2b14000b08590002c1ec4000b07ad0002c1ea4000b07a50002c1e84000b0fd90002c1f04000b0e9f0002c03e4000b00f70002c03f4000b01010002c0014001b0d150006c2ea4001b0baf0006c3d9c001b11a70006c1e7c001b127d0006c1e8c001b07a70006c1eac001b07af0006c0164001b0f7d0006c4bbc223900058219800160002000581358001604da000581328001604d200058213800161bea000581148001604b60005812c8001600ee00058007800161cca000585628001610b2000583d8800160f5a000583d4800160f4a000583d0800160f7a000584e980016000e0005832b800161fb20005842e800161a4e0005867f800161d3e000580808001601fe0005807e800160c26000583e080016000a000d85d1800361a1e000d8427800360fda000d83cf80036234a000d83d1800361bde000d83d3800361da6000d83d5800360f5e000d840e800361e82000d890d8003615de000d88b180036001a001987be8006625ea00198432800661e320019876d80066221e00198343800660d020ab88006c1e8c001b07a70006c1eac001b07af0006c2074001b0aef0006c1ed4001b01dd0006c0724001b00f90006c30a4001b019f0006c42dc001b0bf50006c39fc001b01950006c062c001b0bcb0006c330c14cd00058219800160002000581358001604da000581328001604d200058213800161bea000581148001604b60005812c8001600ee00058007800161cca000585628001610b2000583d8800160f5a000583d4800160f4a000583d0800160f7a000584e980016000e0005832b800161fb20005842e800161a4e0005867f800161d3e000580ee8001602020005807f8001601fa0005807b80016000a000d86838003610a2000d83f7800360f3e000d88d2800360f46000d86f7800360f4e000d897b800361da6000d83d5800360f5e000d840e800361efa000d83da8003615de000d874a800361852000d80cf80036216e000d873f80036032a000d80c5800361d22000d85528393a000b04270002c37d4000b02290002c01dc000b00010002c10cc000b026b0002c09b4000b02650002c09a4000b025b0002c0964000b000f0002c274c000b00070002c3f64000b0e9f0002c0404000b00f70002c03d4000b00f90002c1ef4000b06570002c2174000b0d270002c3994000b0ac50002c2164000b07b10002c1eb4000b07a90002c1e94000b07c10002c107c000b03a30002c1174000b06350002c3a1c000b09bf0002c20bc000b006d0002c01c4000b07a30002c1e9c000b07ab0002c1ebc000b0ac90002c4454000b0f7d0002c2014000b00050006c27d4001b097b0006c25e4001b00190006c26b4001b00df0006400160f82000583df80016084600058002801ce0ff60073888e801ce0d9200738377801ce18c60073821b8393200e307bd0038c1e7c00e30d010038c385c00e3079d0038c49c400e30def0038c3fc400e312190038c3dfc00e30e510542401b60f82006d87ec801b61d3e006d807c801b61d0e006d807b801b601ea006d83de801b60cae006d842e801b61a4e006d8235801b61866006d849a801b600b2006d83d7801b60f56006d853b801b60f4e006d81b4801b60f46006d83cf801b61a02006d870b801b60f3a006d85de801b61bde006d822a801b6244e006d822c824ea00b30e95002cc3f6400b30e9f002cc07cc00b301dd002cc072400b30101002cc03dc00b300f9002cc217400b30e65002cc2b1400b31009002cc1f0c00b307c1002cc1efc00b307bd002cc207400b30aef002cc012400b30b31002cc01041cfd00498577801260f6a004985da8012618520f648020c2fd4008306910020c2a9400830f0b06024001e0866000787328001e158a0007842c8001e0f62000783d68001e2012000787ec8001e0f86000783e08001e0f7a0007820f8001e04d2000781328001e04da000781358001e14fe0007805e8001e165a000783fc8001e00fe000783d58001e0f460007853c8001e2352000783d78001e0f3e000787318001e103a000787a08001e1a1e000786808001e0f6a0007832c8001e0c6a000783ce8001e00a60007800d8001e000e00418225801060082004987be8012600aa00498024801661c2e0059858480166105e005984b88016600da0059804280166015e005980ec8016601560059859f801661da6005984bf8016603760059856e801661852005980d7801660176081e802ac178c00ab0b3102f2401060f3e00418687801060c6a004183e0801060f7a00418235801060082005584df80156105e005588cd801561d0e005580b780156010200558043801561ca20055889182a120083041f0020c343c008306350020c1ef4008306590020c46a400830d010020c1e740083001b0020c398c008310090020c1f040083045d0020c015400830041002cc016400e300850038c02bc00e30e870038c4bac00e309790038c3b4c00e30e170038c20bc00e300190038c209400e3006d0038c28ac00e309ad0038c02ac00e306770038c05641221) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x598680801660c720059831d801661fd20059860183f5a0033062f000cc48640033124b07eb4003e0f7a000f832b8003e10ba000f87ec8003e1d3e000f80778003e1062000f89738003e013a000f88cb8003e0f4e000f83d781eaa001b0ac50006c2164001b07b10006c1eb4001b07a90006c3454001b11b30006c1ef4001b06570006c2174001b0fd90006c29e4001b07a70006c1eac001b07af0006c2074001b11150006c2bbc001b00070006c3a7c001b00ef0006c3e34001b12df0006c3944228d0007831a8001e01f20007807b8001e01f6000788da8001e25d6000782168001e12e200078215834f2000b02690002c0994000b026d0002c09ac000b04330002c109c000b0df50002c08a4000b) (ReplayFast.packedGroup 2 0x361a0e000d868a800362366000d8687800360f7a000d832b8003610ba000d87ec80036158a000d842c800360f62000d83d6800360f52000d83d280036001a005980078016601ee0059807f80166000e0059897180166222a005983d7801660f56005983d3801660032005986f7801660f3a))))
def a21 : List (Nat × Nat) := [(2,0x1fc0e1067828413e08f), (3,0x5d02aa07102820e106f027c11c0380100074032011), (6,0x1da8ba01c407f03841bc0c004f8270130090047010405c020), (7,0xbf41c40a003e01800af0480104040011), (12,0xc685d00e2046013809801c00b8026011), (32,0x3811abc2f817808e04601800b704001f40f204101f00ec06e032018008003a019), (36,0x37685f825c0fe07e02ec16e08003e01c407c03b01b80c005e00e), (42,0xe203f81f80f806001e0080020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f83d78017e03c2005f83d58017e1d5a005f83d38017e0f460fce800bc017c002f07c1000bc1a44002f0157000bc46b4002f07bd000bc4494002f088f000bc3a14002f045d000bc477c002f0441000bc3f64002f1219000bc0664002f0097000bc1ebc002f07ab000bc1e9c002f07a3000bc1e7c002f1129000bc01d4002f0065000bc3bac002f00170042c4464010b08270042c2c0c010b0a450042c3844010b12ad0042c203c010b0fed0042c186c16dd001788ef8005e0882001788928005e1fb2001780ec8005e03b6001786a78005e11ca001788d08005e002e0e10803ac066400eb0691003ac1f0c00eb07c1003ac02ec00eb00750042c26d4010b11ab0042c07841d590065802f801960f820065865b8019608f2006583488019602ae006588d6801960f7a0065889280196111e00658742801960cb6006588ef80196088200658804801961fb20065800e801962432006580cc801961dd60065804c801961336006584468019603b6006584018019622320065858180196148a006587f680196101e0065830c82fc2003b005f000ec1f04003b0691000ec055c003b11ad000ec4494003b07bd000ec3a14003b0859000ec1ec4003b07ad000ec1ea4003b0475000ec196c003b0d5d000ec477c003b0441000ec1efc003b001d0032c1e9c00cb07ab0032c1ebc00cb119d0032c2aac00cb00970032c26a400cb09910032c465400cb01ad0032c028400cb01910032c060c00cb076f088d4007602ae001d802f800761aba001d88ef800760882001d8892800760f7a001d83d180076163a001d83cf80076150a001d885980076003a0065815a8019600ca00858432802160322008587c980216010a008980448026e1c96009b82128026e23ba1112804cc18e40133005f004cc1f0401330cb7004cc11e401330691004cc055c013311ad004cc4494013307bd004cc196c01330bd5004cc477c01330441004cc3f640133043d004cc18fc01330641004cc486401330199004cc025c013307af004cc1eac01330a77004cc1e9c013307a3004cc46ac0133079f004cc3a0c0133001d004cc340401330d07004cc1e7401330def004cc3f1401331121004cc3354013311a3004cc2a1c01330fc306874025e0f7a009787428025e233a009785558025e23b2009780ef8465201270cc30049c2024242d008f86b78023e196e008f83e18023e0df2008f83df8023e0dda008f84158023e23be008f81168023e0126008f86308023e12aa008f847b8023e0dca008f83748023e0d86008f804b8023e1d16008e804bc1efc012f022d004bc41fc012f087b004bc1f0c012f0e03004bc37e4012f0097004cc406401330249004cc3a9c01330765004cc05b401330727004cc1cbc01330699004cc1acc013302e7004cc0b4c01330d5f004cc0fa40133090304984025e045a0097838b8025e0e36009788958025e05a600978359833ea012707bf0049c08b401270cb70049c1f0c012706f90049c1bb40127082b0049c477c0127087b0049c1f0401270093004bc08ac012f06ab004bc025c01330099004dc347c013706e5004dc1ba4013706c1004dc3f2c01370e03004dc37f401370deb004dc1024013702dd004dc1cbc01370e19004dc1c7c013706b7004dc0b4c0137028b004dc279c01370d8f004dc1ce4013708ad004dc0ffc13b9009983df80266045a0099804980266012e009983558026623be00998115802660f860099837c8026610560099843d802660132009b86078026e0492009b80b681d920133023f004cc1efc0133022d004cc024c01330097004cc1aac013311df004cc08ac01330cb7004cc1f0c013306f9004cc1bb40133082b004cc1f040133105d004cc406401330717004cc442c0133112b004cc37f4013302a5004cc0a2c013309e7004cc0b7c013302db004cc1a6c0133069f004cc363c01330735004cc3f2c013308ad004cc101c13a9009788ef8025e0456009783df8025e0e1a009787168025e1f8e0097852e8025e0d3e009781468454a012707bf0049c08b40127107f0049c35bc01270cb70049c1f0c012706f90049c1bb40127082b0049c477c0127087b0049c1f04012709f30049c3a2c012708c30049c0b7c01270093004bc30f4012f105b004bc023c012f1019004bc1b9c012f069f004bc0a34012f0711004bc33ec012f020d004bc1abc012f1251004bc0b4c012f0d8f004bc102c012f02a1004bc240c1261009383df8024e045a009384158024e11860093883f8024e0dda0093843d8024e0f860093868f8024e1c5a009383608024e1bfe0093867d8024e0d5e02d28047c20ac011f0c3d0047c29742031002d8211800b6005a008f847b8023e0852096e8043c1e9c010f07a30043c1e7c010f0fe1053f4020608320cb6803bc44441a29007383d6801ce151a00738545801ce00160e448038c3f6400e307c10038c18f400e30b950038c1e1400e301d70533401b601fa006d807b801b6202a006d87ff84bb2005f07cd0017c1eec005f11550017c2cc4005f11170410400360f82000d807c800361d0e000d831a8003601ee000d88da800361612000d82168003612e2000d8215834f2000f07bd0003c195c000f085d0003c4024000f0fd90003c1f04000f045d0003c10c4000f0d0f0003c46cc000f0d150003c341c000f06350003c0034000f07cd0003c1eec000f11550003c3c54000f0b310003c36dc000f01b70003c3acc000f00f90003c03dc000f00ff0003c040c000f01050003c0724000f01f30003c001c005f0f830017c0064005f07a70017c1eac005f07af0017c0164005f0d010017c1e74005f0def0017c18bc005f06310017c19c4005f12270017c45fc005f0aed0017c2b24005f0d870017c4aa4005f08210017c00bc00db10690036c05ec00db08250036c26bc25210059831e80166172a005987f78299a00330d07000cc345400330d0f000cc1ef400330657000cc217400330fd9000cc4b9c00330019002cc37bc00b3079d002cc340400b30639002cc18ec00b30fe9002cc300c1fad) (ReplayFast.packedGroup 0 0x5f804b8017e134e))
def a22 : List (Nat × Nat) := [(3,0x17403880fe070837818009f04e026012008e027010405c020), (6,0x155038814106f027c11c0380100074032011), (11,0x1c083880c104001f40f207103080b403e011), (12,0x31a1740aaa1c4096046018009c04c024008202e), (14,0x7020e2038018208003e81e40e206101600a803e011), (22,0x8e02e014009904b00f004001d00d004401e009), (23,0x3b587102fc15c07f03e00c005d02a0130082020), (44,0x357871027407f02b015004601d), (47,0x1c0838817806082c410007d03d01e40e807103601840b405001e00b003e011), (54,0x2fd1744aa81c40a082bc0e2038016008003200a), (56,0x6af0e204e80fe05602a00f804601a), (57,0x65f07f03f41c20d804f823c09c048), (59,0x5d00e20384120021), (64,0x1c407e83841820a0), (67,0x32e0710180021), (71,0x1c4060828013e099), (73,0x2f017004001f80fa07903901c40d806a03401980b405401c00c005c012)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2473 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2473 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2473 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2473 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2473 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2473 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2473 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2473 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2473 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2473 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2473 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2473 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2473 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2473 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2473 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2473 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2473 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2473 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2473 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2473 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2473 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2473 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2473 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2473 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2473 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2473 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2473 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2473 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2473 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2473 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2473 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2473 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2473 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2473 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2473 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2473 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2473 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2473 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2473 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2473 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2473 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2473 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2473 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2473 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2473 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2473 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2473 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2473 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2473 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2473 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2473 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2473 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2473 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2473 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2473 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2473 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2473 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2473 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2473 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2473 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2473 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2473 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2473 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2473 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2473 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2473 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2473 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2473 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2473 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2473 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2473 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2473 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2473 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2473 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2473 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2473 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2473 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2473 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2473 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2473 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2473 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2473 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2473 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2473 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2473 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2473 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2473 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2473 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2473 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2473 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2473 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2473 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2473 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2473 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2473 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2473 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2473 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2473 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2473 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2473 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2473 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2473 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2473 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2473 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2473 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2473 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2473 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2473 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2473 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2473 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2473 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2473 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2473 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2473 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2473 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2473 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2473 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2473 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2473 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2473 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2473 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2473 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2473 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2473 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2473 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2473 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2473 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2473 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2473 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2473 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2473 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2473 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2473 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2473 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2473 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2473 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2473 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2473 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2473 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2473 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2473 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2473 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2473 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2473 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2473 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2473 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2473 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2473 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2473 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2473 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2473 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2473 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2473 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2473 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2473 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2473 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2473 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2473 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2473 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2473 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2473 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2473 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2473 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2473 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2473 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2473 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2473 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 25, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2473 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10713) : outRef i%2≠0 → outRef i/2<2473 ∧ newAt (outRef i/2)=i := by
  by_cases he0_84 : i<5376
  · by_cases he0_42 : i<2688
    · by_cases he0_21 : i<1344
      · by_cases he0_10 : i<640
        · by_cases he0_5 : i<320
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
              · by_cases he3_4 : i<256
                · have h := routePg3 ⟨i-192,by omega⟩
                  rw [show 192+(i-192)=i by omega] at h
                  exact h
                · have h := routePg4 ⟨i-256,by omega⟩
                  rw [show 256+(i-256)=i by omega] at h
                  exact h
          · by_cases he5_7 : i<448
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
            · by_cases he7_8 : i<512
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · by_cases he8_9 : i<576
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
                · have h := routePg9 ⟨i-576,by omega⟩
                  rw [show 576+(i-576)=i by omega] at h
                  exact h
        · by_cases he10_15 : i<960
          · by_cases he10_12 : i<768
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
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
          · by_cases he15_18 : i<1152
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
      · by_cases he21_31 : i<1984
        · by_cases he21_26 : i<1664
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
              · by_cases he24_25 : i<1600
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
            · by_cases he28_29 : i<1856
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
        · by_cases he31_36 : i<2304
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
    · by_cases he42_63 : i<4032
      · by_cases he42_52 : i<3328
        · by_cases he42_47 : i<3008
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
              · by_cases he45_46 : i<2944
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
          · by_cases he47_49 : i<3136
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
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
        · by_cases he52_57 : i<3648
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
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
          · by_cases he57_60 : i<3840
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
      · by_cases he63_73 : i<4672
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
        · by_cases he73_78 : i<4992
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
              · by_cases he76_77 : i<4928
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
          · by_cases he78_81 : i<5184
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
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
  · by_cases he84_126 : i<8064
    · by_cases he84_105 : i<6720
      · by_cases he84_94 : i<6016
        · by_cases he84_89 : i<5696
          · by_cases he84_86 : i<5504
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
            · by_cases he86_87 : i<5568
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
              · by_cases he92_93 : i<5952
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
        · by_cases he94_99 : i<6336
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
          · by_cases he99_102 : i<6528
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
      · by_cases he105_115 : i<7360
        · by_cases he105_110 : i<7040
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
              · by_cases he113_114 : i<7296
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
        · by_cases he115_120 : i<7680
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
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
          · by_cases he120_123 : i<7872
            · by_cases he120_121 : i<7744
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
    · by_cases he126_147 : i<9408
      · by_cases he126_136 : i<8704
        · by_cases he126_131 : i<8384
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
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
          · by_cases he141_144 : i<9216
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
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
      · by_cases he147_157 : i<10048
        · by_cases he147_152 : i<9728
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
        · by_cases he157_162 : i<10368
          · by_cases he157_159 : i<10176
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · by_cases he160_161 : i<10304
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
          · by_cases he162_165 : i<10560
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · by_cases he163_164 : i<10496
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10713 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10713 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10713 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10713 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10713 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10713 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10713 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10713 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10713 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10713 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10713 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10713 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10713 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10713 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10713 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10713 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10713 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10713 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10713 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10713 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10713 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10713 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10713 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10713 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10713 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10713 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10713 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10713 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10713 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10713 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10713 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10713 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10713 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<10713 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<10713 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<10713 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<10713 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<10713 → wantedMask (newAt (2368+i.val))=get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 41, newAt (2432+i.val)<10713 → wantedMask (newAt (2432+i.val))=get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2473) : newAt i<10713 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_19 : i<1216
  · by_cases he0_9 : i<576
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
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
          · by_cases he27_28 : i<1792
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases he34_36 : i<2304
        · by_cases he34_35 : i<2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases he36_37 : i<2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
