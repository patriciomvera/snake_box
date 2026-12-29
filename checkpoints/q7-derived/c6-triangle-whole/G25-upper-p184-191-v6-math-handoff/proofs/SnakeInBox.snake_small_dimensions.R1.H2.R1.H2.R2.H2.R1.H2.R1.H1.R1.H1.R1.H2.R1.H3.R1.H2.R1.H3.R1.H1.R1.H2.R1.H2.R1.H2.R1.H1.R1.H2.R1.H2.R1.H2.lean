import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x33a0ce2ab46a9caa2ca3845bca5456588b521ac8872242aa8aa6ea8aa9e1191aa9ea9aaa26a77116930f0ea2a99aa22a764658222aa62a87a9d6a86a9d04553364394335ccd60e4ea730c40a75083820d29c820c0bd05b8169c59e16741ea07a436511104430d683550c102ff0bf81dc else (if page < 2 then 0xaa86a7f6f34f5c6e28e3038d8e2638d2af431acc696a2c8df23708d4235eaaeaa3ea7e164059417445d06de5b706dbdaa76865a150c741956879a180645a126842ae3ab76ad3ab26abcaaaea9eaa36a7b3e30f8d3f38f8f567589d564158d5efcf285209674ab4aaaaaa76a7a32e4ce3 else 0x9e2a59f96865ab9e1e5b99e525a2a0865ad9e268105e4563a9b5a7479ac27839b067389a86137962e58c93a24eb84823d68f923d788ddfcb6605986ac5eaf3aba6ab3aa95c6dabcaaa4aa4d7ea71397f0abc6aa370f5c2b5b25c2c73f6af0aa454a852954a76e85b9a4f593e473daaef)) else (if page < 4 then 0xa896a27a45ea26a8a6a2ba8328a6a8369ffa0be83b9f6e7a49e8e7aaa712a4e9dca9ad9dbaa4a9bc26ef9bde97a985a61a98625d3972e9baa7c69a2a5da96fa66e9b1a5aa969a646222a4ee140a60e980a4aa928805da2b68a9a3668d5a33678d9ed67919ee67959ef67c59f3968e5ae else (if page < 5 then 0x3a14e4238f46e11b646d81b5c6c01ac467f19d866e199464e19205e465469266815dc476d1d997655d7775cdd5e74b5d1c7451d0a7395cb971cdc5d7101c2d703dbde6be5a9a636d73e57b95d853213e64c7d2de46a0f630004cf23204a9517504690ecc32308c419ba452915a89291a else 0x4349c472a49c25687da1d687097a25e4127387d73431852bb59b89fc28055ed44e95e844d112e42cd09542509f2249835f0d50225084c21107781840530141060016204aeb6074fdad369bda6d696da576951625511944550f143b506d4154da93634d7934f48e4ec83b0ceb23ab0e9d))) else (if page < 9 then (if page < 7 then 0xa5e4faa3e10a1ca5a0eb43add02b55323bca429a82a976716a62a67f99f664da51e946a61ea08a5563aea50e942a505f089d428c59d3e877a1da49f9b8a8659b86804924a6d9a00e7eb990a121841e1048049f4d7c81fd27c85f127375d6f57b131e4691cf844f5a24688d0d843510d3 else (if page < 8 then 0x9bc6b537c41df0018003906c5cc10029b957402b516e580b09b54015422c013009801a27709d5597d44a4e212445e51cab6fa9b687115bfd6ff1adb755dd0c01b1a7c7619d92a3c1b505e5ddbf76beb5cad5ab4fad3ab4bad2ab49ad22b47ad1ab45ad09dad00fd87505d284232aa9aa else 0x98c23e9efc3c00a3498b0a189b30fa26099d7289f877a57b8f42607a716249a3d28bf898286093768e1a85e3ff94161dd996e60b980e03998066059f427ce771a246a38a8e487921f67efe266a839dbea0fdf8d97080a60fc13e0ad6805b5b8468f02bd8074a9693c97ee766a4fe7b8)) else (if page < 10 then 0x4fe9adc6b7538a4919c465e596615131a7e6fadbe36fb4cbb5bfa9939e044717e3c39d26c17e8055c7ea26e09c39ed24dfa4fa764a17e00aa2290a5a252211070a86e7ea5e86a758fa338509a6262581c2a401f60e189c64d99a6b6b2c54d0b1023f620988413804fd55cd5751354560 else (if page < 11 then 0x9441d646746e472a42ea6e088ab9a1de4888151b303707990ba53df3a711b46985a6246d498287a075724d002fad60285243a6cd6bd68500bac0a90f6440800b1404253c6f36e65bdf120015c437837c26101fdad6c70b61d1f7e6f904616e0c51a092dc34a0c8c7a892c4fe9811f93 else 0xbe833108f52c01d841b021785a1042490f0a407441eb06ff295c38c268a0613d4a1309ef596a4558c8776b1d491b6c63e508d448750d422490d43f438808115756e602703b61dbc6f813c46f714209c215f01a7402423597aa8d74f21532096875427a438b754dcbf0bb6b54437c985)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x23e1092424ce39774a5c1817a6e02695d6a126095a09a04d17070fe16ed0f4360744cb239e9e6a56e6b99eda5e87051ce6239aa3d067a8437e458b9606e6369ed52697049f06598820831ec29b97654b773841a0a790f4437700b543f04275ed953a40152ac46aa6227dde84c03fdcc4 else (if page < 14 then 0x5ed66ec094825c82cc2611565f0ea75d7c86db114426d9c769a015bc14e85695a521f498c170142ec048a2c1d559f341974865cbb747475806d0c9e36bc7af024c89b128aa3b0a048bc695811c52888f73e791f1528c94b1429b9740ca840a098f9d7518bf71b94ecd3af9be26b60ed2 else 0x315e6e81cc0ddd10403ce5eb567e7aca8d506cc3602fed171a370ba037f01bb58cc49c43cdeb60f3d635a4415d3885037778f9d8e74f0ec4395da7b723c8f958d055e56b55b297e67995f85dae3fe29e3018d44e47cc0614e1943e4de5e3c78f6819a329e222491e3f61698675e34685)) else (if page < 16 then 0xad7a6341a328d41c607a71fdd97e5c787593c817e362b953e77dd5c1a88e94409ec043671d9e91a3612f28be6a90c948e57068e79561d5b1566559c56b01ba97156433169d54754a8af56aa39870411f53ffd534a331167ad4aa301ca05da302080426a40c0577871a0cd83c811e8490 else (if page < 17 then 0x1ea855687fe5df5fc40ae73828ac970e77302c46e256c21e5329a5f44eedebe5975ec746bdeba7b9a5e783fc8f39a9690b6c828259d9dee49a5a6b1a3468cf6729eb797d802e00d1e25a9127eaa7527c0864e7a79e9a5cea0829b4a701d60757ea2ea70685ca7a29f89e865c8a742a2d else 0x8c84b80541ece66e02bf25317866d39b4f55b50dd1b8dc9e272cdec0675ce46e1151284003dc751ca133ba8c9b6dae9400f91f7f6c5a82403166089d465e967359cea2927bb7c059c8a41675462cd9d07acd5c30a5d5af7de9eeb9d59f0f56ce21f56e9d01ad02b3f002c11d9d5dfc2))) else (if page < 21 then (if page < 19 then 0x58e1737793de4a7514a5d6749514220c4b6a575dbc238070d68858a6a06d8b00910c1058be8b15899c164fdd5863b3cba5269cbc49e6ce7a75a56641ba40c71c65c0762a18a79dd1c717b2240111b1959975854e8ef677a5ec159a7b7dd2c755807111f164e9d491c0238d1c15c6c2ec else (if page < 20 then 0xcc2064204c32b4005bd46d745340c906f41b99ecb753979b752998ca0b075696fd51f56d62569e5a5bc03405a0989e6de22eea3a729c7219a7537e7b35ef11e609ba3ee20cb0b41a556a0d527a3fa21524cdb4a267499307b02191be87de0af9ec06290fb05cc8a5c2e002da78c6798 else 0x5a315634a7282897ad8c263058b269718be62fda5057451bb7b15ef701f0bd3019416c039c9300e294f32e240e02e38389017c067085405e08514aa4b2160428c4a0b4165ca64a78e9e553d7b1028812333016e923855a556995a9a20c062663d5e36ba0e223ab66be698019c16f1c93)) else (if page < 23 then (if page < 22 then 0x6841e60ed59dc14d92ec65ad8319df458c76e818115518650e7dee178b59d58ff4dd096b0de006f5e325a48e28375500c02350b02eecdb524c4dfe26b54a10199ee23750dab3d31ef2759803e753c51d934cfe204141023d24b9a62895664f39d7d669552f05ac537a34100054b14f9 else 0x9af67301e907e11f5c507377979a59c479d1fac8e41e42213966a5942231ada1ecc4f8386093d216a18302588be964c7948922255964878f3b41abb46c4008539c7c9a07c79c1f2c4a3375dd5022c11b95e9c8b21e8a78e1dfcdae76707d41f31a536af08a11f4c7bd22fd58f1df46da) else (if page < 24 then 0x1e288b11f406fc0cb0ac4377d6f496797c0182ce1154540b91a1c0bb383e6ac87c80bc66de5c415e279c549086867247c41f687b51f0c7c57bce5be22f48b823387895e647959e3c7c61e6c79e1f1dee002a07c19b719cb1f0849996c48d022e58cf1ec877c5be0dd3764595812866a0 else 0x2b611bc46fb1c9ce0e1f2160712743715ca5fb71ee0e0d03940e653658b7385c2761c907201f00e1a759eb41ad0c72b38665855ed19a4030862567595b9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x54bc7aa1d26b3968b178322008cc1651773123c0851ebe68d1ed542e07240561e147a137b878d04788e166847ce61d9a3c92dd98e97e658901c806061d5ed566411921e2157502008ba65f46807a8657a56599591bc08a722605090001a3d120c59903147b222847c31ed07c25d0cdf2 else (if page < 2 then 0xace6b39ace6b39ace6b39ace6b39ace5a3b0626b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b396636b395662b39ace6b39ace6b39ace6b39ace6b39ace6b39ace446aace6b391241a361a16674ace477c7ac8606220ab391ab08a5 else 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b3930eab3901b2b39ace6b39ace46ecace679858feb39ace53069fdeb39)) else (if page < 4 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace65dface6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else (if page < 5 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b391c66b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace5a3eace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39))) else (if page < 9 then (if page < 7 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else (if page < 8 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39)) else (if page < 10 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39a012b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else (if page < 11 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else (if page < 14 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39)) else (if page < 16 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else (if page < 17 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39))) else (if page < 21 then (if page < 19 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else (if page < 20 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39)) else (if page < 23 then (if page < 22 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39) else (if page < 24 then 0xace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39 else 0x2b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39ace6b39)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0xf603f01d806ff01d80ac03737097cdc23b3708ccd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4081c4082031e20410188046080c4052011820310168046080c405e01197847e5e11d9784665e111de02f015809e5a11f9684765a1199684471016809401bac07602f015f602f015802e5211d94846652111ce037017809f7017809c00f1f08ec7c2331f088c742331d088dd00e806c01b6c07601d00df601d00d802ed807c03a01bec03e01d00dfc03a01b005c6422364032017004d701b806402f5c032017003ee01900b801eb807c032017f806402e007a20110068026780bc03e00f9e02f008803e7807c02200fbc03e011007de011007801fe011007801fe011007802e6807402200db403a011006da01d006802fa011006802e480a4022009920190088026900c804401348064012007,0xa2c09fe09d109bb09a5098f092b08c708630834080607d807aa077c07660750073a072406f606e006ca06b4069e067106430616060005ea05d405a605790563054d05370521050b04dd04af04820454042703fb03e503b70389035b032e030002d402a60278024a021c01ef01c20196016a013c010f00e200b60088005a002d0000) else (if page < 2 then (0x16108ed84223840be059028ff030817c03ffc0c205f027fd02e815403bf40c205d00ee102e813403b840ba05b00ed6428be40b204900cd902b8124033840b2057024f1028813c023840a204f008d102781240234409e04d008d3c23f4f08cd3c2234e06701780a004f025011801d4e06701b80bc050027811801d9e06f027803f3c0be04f007e781bc0a204fcf02f814409fbc0be051027e7814409e04bda05d0268116e814409a045b20490228027140aa045002e281940aa045c502a813408b8a0490228017140ca049022e28154092045a084ee82137a084be8212da084a68211fa0847682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c0082800c00400104078038018008304102041018e0820408203fc102080fc0630204101f80c7f810407e03b8203f01d807e080fc07602f8203f01d80de7612f9d847e7611d9d8446740ba03d00f807803b019006bd80ec05601b,0xb410b2b0b150ae70ab90a8b0a5d0a2f0a0109d309bd098f09610933090508d708a9087b0865084f083907d507710742071306e406b506870658062a05fc05ce059f05700541051204e304b4049e04880472045c04460430041a040403ee038a032602c2025e022f020001d101a201740146011800ea00d400be00a80092002e0000) else (0xff05f82dc15f7e0b7057827efc1760af04fdf82ec16e09fbf05d82dc15ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057e082fc1760b7fa05f02f01760b205500eaf81700b7059029812c036f106082c4153e20c105882b7c41620ad054f883041620aff105882bc153e20b105782b6c415e0ad054dd82bc15608be1060828413fc20df050827efc14209f04ded82ec13e09bdb04f826c1174209f04c825f5c16e09f04bdb827c132097cf057827c11f52099044821e040f2071020c081f40f2041bf8586fe141bf84eefe11fbf8477f81ec0de05fbe8506fa11dbe8467f81ec0d603bfe07b035816ff81f40f603bbc8506f211df207703a8167f81dc0ce057fe07903b80dff81e40ee057fe07903b819ee2141b88467f81bc09e02fde06b02780bf881bc09e02ffe071037813f881bc0ce04ffa06d02680b7e81c40da02df2071034819ec2141,0xab80a890a5a0a2b09fc09cd099e096f0940091108e208b30884082e07d807a9077a074b071c06ed06be068f06600631060205d305a405750546051704e804b9048a045b042c0416040003ea03d403be0390037a0364034e032002f202c402ae0298026a023c020e01e001b2019c01860158012a00fc00ce00a00072004400160000))) else (if page < 4 then (0x2020fd0788386020fd07c8386020ff0708306020ff0788386020ff07c8386020ff07e8387fc1f60eb06dfe83ec1d60bbff07e83ec1b7f20f70748367fc1ee0d705bff83e41ee0b7f10748344163fe0ef06782bfc41de0cf057ff83c41de0afff07883bc19f0107e83c41dbfa0f107682b7f41e20ed066f883b41d60adfd07883b41d7f20e906482a7c41d20c9054f883a41ce0a9f1074839c193c20d90688287841ba0d9050f0837c1a20a1ff070837c13fc20df067827ffc1c20df067ff83841be0d7fd070837419bf20e106c8327841b20d7064f883841a20cdf1070834419fe20d10678327841a20cf064f0834419e0cdee06f034019e0ca063023bb41ba0cd062ed833c19608beb06d833c197d60cf066832f641920c7062e8832418e0c5d7067831c10fca0c504281175418a085022f2835418a045d5066831408baa0c90628117041720a1020e082e4162041c105e8284083820bd05881070417e0a1020e082fc162041c105f82e4083820bf05e8107fc17e0af04fff82fc16e09f,0xbee0bbe0b8e0b5e0b2e0afe0ace0a9f0a700a410a1209e309b409850956092708f808c90899086a083b080c07dd07ae077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f0460040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x3f816c09e03f00d803de009e038008c03d5809e016008c03dfc0fc04801f80f8010fe07802400fc0700087e03c012007c0380043e01e009003c01c0021fc0cc04801f8098010cc06402400980480087802b81200700170043f815809003f00b0021980ac0480130058010fe05402400fc0280087802400e002300857024005c0230087802400e001300867831418204f02281078a0c4e2811202081fd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a7940cbc2061df02fee8177640b3ae057d502ae881473409b92049bf01fdc80e6cc06762031af017d680b6ac05752029a7013cf807e7403b3601b9900ccb805e3c01f1a00d8b005c480261c00f0a0058083c41c20c18083e41c20c18083e41e20e18083f41e20c1,0x8e20899085d082107d8078f074606fd06b4066b062205d905900547050b04cf0493044a0434041e040803f303de03c903b4039f038a03750360034b03360321030c02f702e202cd02b802a3028e02790264024f023a0225021001fb01e601d101bc01a70192017d01680153013e0129011400ff00ea00d500c00090006000300000) else (0x1940477c0ba05bb205700bf702c815fa815408b740aa045b2055022d7009d5009d100c8054026012008a0048203d00ef902080e6080e4033040720298203901bca015e402bd406798097b01b80cf280b404b680a404b9808e7011ca023e806402b7009cb006802fc01a00b8e027003c700b801e700b801e7004801e2809400b1401a0058a009002c6005980178017b51d5ff81f80f003f01f00e1fc0cc03f01cc099fc0e006401f80c0048f807003200f00600247f033019007e0260123301900730260123c01980c80380130091fc0f005b01f80e0036fe07e02b80fc07c0177f03e015c07e03c00bbf81e00ae03f01c005df80f005701f00e002efe06402b80fc04801766032015c04c02400bbf81980ac03f0130059fc0c805601f809002ccc06402b00980480166602e815804c01d00b3f81e00a803f01c0051fc0f804f01f80f001efe07802780fc07000f7f033813c07e027007bf819809e03f013003d980c804f013009001e,0xb450b310b100aef0ace0aad0a8c0a6b0a570a4309ec09cb09aa09890968094709340921090d08fa08da08b908990886087308600841082f080e07f007cf07ae078e076e074d072c070b06f806e606d606be0675063905f005a7055e052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0x38a0e5064d0018008002080f8060020a0030010004101e00e005e0208f013c07c02000f806802dc50668326020c104f01e00e006000f40418209e03f01e00c001eb002000c205e02e01400417004001c40dc06c0278134061bc0be050027c134096e106f03701b00d0060f1409a049fd07c83d7ac1960abfb075832fdc1ce0a7e9073829f9418a0a5f50728317b41ca0c5fb06d832fec1ba0dbd906b831f5418a095f506a8317741aa0c5d906a8317901a80cc0640314109fa0bd056fe830417b820bd056fe82f4177820bd05dfc82e4133f20b9054fc8304173820b9054fc82e416f720b704cdc82dc153820b905bdd82dc1675a0a9052d5826c1175608f045cd823c1178e0a7043e2825410b8a089042c5821e2c10b0e085f2075032fd03c81d7980cfd81ac057a40ce027ee069033e502280976819408ba40ca045e6023d6023ce023,0xa1e09fb09a4094008e908c6086f081807c1075d071406cb06a8068606640642062005fe05dc05ba0598057605540532051004ee04cc04aa0461043f041d03fb03d903b7039503730351032f030d02eb02c902a7028502630241021f01fd01db01b901970182016d015801370116010200e100c0009f007e005d003c002800140000) else (if page < 8 then (0x10007883b81d80d0054f02358f883901a80d106783141099809c0480234114084e405a02a00dc04401900b8028009550014006002554042802800dd58e0606a0330192700b8044012008003c01400600275638181c40de064027f5638183900f207103501a7761abfab1c0c1c807f037819009f55010804f00f803c009e20ec073834019e0b0054f203501980c8022009002800c004ac81c80d4066032008b901680ac05401100480140060025b404401200500180091701100480140060025040e803c01c00c80480148e81d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce02770236c83680b5b68d620d402a6d835783500a9ac0d0e0cc0267563a083c00e1d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e38a0ce06071418004ee200ebb583f80fddac1f807ce7c717e046dbd60689d5c687d0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57fed20fe07e01f80f955010c0840030012fc08003f81e80ec04f01f47008a03c01000740340058003e41ca0d806282e27407a01f00f007602a00d7141ca0cd,0xe050dbb0da30d4d0d040c950c630c310bf20b830b370ade0ac60a6d0a2109cb095c091208a30859080f07b80761072f06fd06cb06990667063505e905b705850553052104ef04bd048b044c041a03db03b603930370035a0335031002f802e002c802b0029802800268025002380220020801f001b10172011b00c4007a00230000) else (0x11002800c0040011007002220030010004401c00c0044001fa0f1077033c19a0b088014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e017007802000e80680291c02e00f004001d00a0032000fb070836c1b00a08003f41e80dc06682b6000fd07d03d01b80bbe105f027c1340960477f030017e0ba05b027bd81bc0d806b831812d0007083781b80d00504001c20de06e03601a1c00c005082701300908083f81f80f80700302000fd07a03b01b80bcf006002c41580a80484001f20f607a03a0171f40de06e036c19409aff07d03d81dc0de05f4001fe0fa07b03b81bdf00d906b0350190098fc06e83681a80cc04e6f02f813e09a04b023bb817c0b005782a814d0007083781b80d80504001c20dc06c0340141b00b804c8258128088e106f03701b00d00504001c20de06c03401410007883b81d80d00584001e20ee074034016190098048022410c084c005082781380980484001fe0f6077037817d0007f83e81dc0de05f6f02f814009f04b023b7817c0a004f826811d8c0a604b0238110087f006883381980c80484001fa0fa0760373b584001f40f607703780fd0007c83a01aa0c505c714192085ff07083701b00c104fd5400f804401e0048e00ec03e01d00c8033ab1c0c0fa06d03300b7a01c0f901a80c8037014809c02400a00271416e037b604800d802155005e01f00780138a0bb01df5638185c0100071032013c09a030014c001fe0e106a834019e0c5ff07883841bc0dc0668282000fd07a03c41b80ad8003841bc0d50680316000f1077039418a0b0,0x1281122a11d3117c112510ce107710200fc90f720f280ede0e940e4b0e020db90d6f0d250cdc0c920c480bff0bb50b6c0b230ad90a900a4709fe09b5096b092108d8088f084507fb07b10768071f06d5068b064205f905b00567052a04d104870464041b03dc03920346032e02bf029c026d022e020b018b013400de0094004a0000))) else (if page < 10 then (0xc6c0b605700d805da2419804cd5c0cc0265f805600b2fc02a0051b6c1b405acb80ba01d63405b00db1a02b805da18190048d620d606a01580a9c08d5e05a02b0153811abc1ae05a02a71427407a01f00f007603700d5e010007903b015408a0388003f41c20de06c033c19b0007883b01a00cf05802be3c03e01b807c034019008803b8a0cd042d04076030016808003a00b8e013407802000e80680297c04001f40e807103580ee3803c0100074034011002d800fe07d030813c03a0118e017007602000f80740291c03e816c07602000e8052000f1072833c18a0b0fa070836c19e0cd04d7f83c41c20d50678316000f107703a01a00adfd07c83d81e20e805c7402e01600a9052021e000fd07d035418a0bb9601b0078030016808e000fd07d03e419a0bbee05f02bc1540a90474580ac03600f005c00df80fb0750368175ac0b604c025c10da809c04c0254109f80f807a83901a98008003081780b805002080f80600209d02e80fe05b01f00ec06401d8c01a409204501c00800320148c012407002000c80580297c04001f40f405502280f2f008003c81d00ae03800bc6006e02000c80500220078e017007802000e80500171c03d816c07802000e8052d807c03681a80c804c0165600f006002c81580a8048b601f00e006d03501900992e03700f806002f013003a5006801c00c00520240044400a00200088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400eb802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b80dc03e01800bc05400e,0x12c412851260123b121611f111cc11a71182115d113810f910ba107b10170fc00f690f120eae0e8b0e340ddd0d860d2f0cd80c810c2a0be00b970b4e0b040abb0a720a2809de0994094b090108c50889084d08110794073006cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 11 then (0x140070030010006402c014008803801119027812405e02600b002000f8d8ba20ae05400dc04f5f8120010d620e00305540148044014009d5e0e003f817c0a804fb802000fe071036013c0600118003e41e80f007203601900b80547c839c1900b005482901300900427702ec1600af056827c11d8d019a0bb01700b0051c80c805a02b0150098048022804800955022004f02480c004001d008d5400c8044014009e806ed03e81b40cc02de283c013c070026012003d8d8ba20ec05d80b8058028d6065d0e28130091ab838a04c02463407602ec05c02c014554009ef02ec16e09f04d026411d55022004f02680c0040019008c600b00380100064027d000e405a02b015002400a00300139f1bb6300380100064026008f007203001680b205602a0120025f20f1070833c15e0a9eac70303e81b40cc04d8003e41ec0e106a82e2aa012402200a004d54027804401e004aa8110028013c08a030010004401941036017008202f016808003a00cd403a01700ac02400a00300132e03c41dc0be056823807402e9b02d807c03801b80980271802c012407002000c8050023d00dda07f037819009fabc1c006002d01580a910027812406002000c804401d10027811406002d010004400bda8d5e02388014009e030016808002200be046af009c400a004f01800a4040011003f6a381c780bc04f01f008003e016008df810007f039813c07dd80c505e02b4154085d6205a02b0152f808003e81d009a04501e0037811abc0fe05f02a013e3c05b02780f807602000f803a2004f018008002200c00470235781e40c205a02cff83f41f20d805bf0235781e40b405900cc001c20de06c034018009e04c02423c07f03080f804001f00d003bf41c20de06c0340141ab838a085,0x141d13a1133d12f112cc12a71268121c11b8114710d7108110350fb90f530f140ec80e710e180dd90da70d5b0d430ced0c870c3d0bca0bb20b680af90ab00a640a1a09db099c092908b8085607f00799073506e9069d063905d505b0054c052704c304ab044703fd03b40382031e02d2026e021701cb018f014300d2006e00250000) else (0x15500a004f01d80c003a0190088026aa04a00700300148098048011005714220061016808002200e0060023000f2071037014008203e01e00a70008203e01e00a404c02400c8046aa04a006002901300640140069701b809e03e01b80bc052011aa81100278114060020008803f901a80cc06401600a004a004f807803a81900b405602a004b0008203e018007403201600444009e049018007c0320119601b006002d01200740231c03e813404001d00a00478a13603b010407603700b47009a03b010007403200b8c01600ae0370100064029f20f105802a4148088d5e0e003f817c0a801feb06682c015a0a4045fc83c41dc0e106482c2f007d03c81d80b00419401e40ca030014809a3807d02a808003a01ae7e0fe07e01f80f9cfc1fc0f003f01c3a083c01200700085d204f024003c010b4e0cc057013005d5541fc0ae03f00bb9f83f01e007c03855506602b809802eaaa0fe05401f8051d041e00ae03800bb81808f58955023c0d402f015007c02000f807401c004c004001b808203e01e00e006002f015003bab1c0c2f817803e81e40ec07101d80e2aa04b80dc06701f00ec06002f0070012800f006002000e806802801100700325811c01800b405402000e80680230004101f00e005a01d00d00500231e02b813c07c02000f806401d1c02d813404001d00d00500231e02f00f807602000f807401d0007d03a016c07602000e80525c07103580f8076030017803b901a80cc0290128048014006b002000fe06102c013c09202088014004001d00880380160088003841bc0d80668314141fe0f907b03b81c20cf05f5f010007d03c81ac07602db802000e206e036012408a030dc05001f00c005e026010004401c00888013c0920300178080032011a081a40ca03c01c00c80291c01d80b404001d00c802f5883c00e1ac40d40660325540148064014009eae6b1d62023d62013,0x159d152a14b7144613d613661300129c123611d41172110f10b81061100a0fb30f5c0f050ebc0e700e270dde0d940d4a0d000cc10c820c430c040bc50b860b470b080ac90a8a0a7209d8094e08ce084e07d2076106f1068d062905c5056204fe049c043803d4037d032702d0026c01f0018c013500de00b900870048003000180000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xfe07e03e4180011ba05a70115d22d4808ae9169c13c02200f5d827c13608604270835418209ff807803901900b805802a41480888003e41e80f106c02e01530007d03c815c06e02000c80535881ce2004f02680c004001d008803a740ba01f00f007602a009de01f00e004001f00c805802800e0045e02e00f807602000f807402800edd81c502d015a800c003c818408203e01e0082000e106a833c18a0a0027f02357817c0a804f00fdf010007d032817008a03c8f00f804001f009803b5707140a204f008eae0e2835758197438a0cc0647883b81d60e806802b41530007883941a00c50584001c20de06e032418a0a0d5c1c502aeb032e87140cbac0cba1c5028813c023ab838a0e5d6065d0e28017e41ec0e50708314171ac0cba1c5042dd02d815c04101fdf010007d03d01e409a04501e66832c18a0bc05802b4149e20ee072834018a0b096014409a04501e00c005a029d6065d0e28156000fd07603901980c806282f01090007c83a01ae0be05c02dc06d1802c00e004001900a001f5881e40b405900ce0016008203e0180074032008ff07e830417c0b805802835881fc0de064017eb00e282140cbab838a005d6065d0e2835758817c0a804f00feb10b002000c2054027812408a02000ed5402780bc01e0049401bc0ce03801800a40492c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03bb802000e206e03281140616004001840bc0550228083ab1c0c2e008003e81c40dc05001800a71a02d815c0a8013f403981700b605802b81520a4c505c02d81600ae0548216000ff07c839c1b00c905c55409701b807c02f01680a403e004eac70307303900cc064,0x1344130812e312be127f1243121411a4114d10ea10d2106e10170f9b0f2c0efa0e960e3f0df30d9c0d520d130cee0caf0c590c0f0bb80b930b610b150af00abe0a750a430a0709a3094d090408a0086e07fd07990742070306a0064a060b05d905b40582054304c30484042d03d6033c02e5028e020e01cf016c011600bf004c0000) else (if page < 14 then (0x18d02000ff077037816c09e04e026012004f01f00ee000f907a03841920a9b005001c00c004001900a004401c00888014005e029010004401c008bc05d02c015c0ad052023011580080028010407c030010004401c00897019c09e03e01800bc05200ef907883a41a80cc06282136107141a974023809e04e02600b804101df141fe0f90275fa2e882b01500258e013407602000f8074029abc1c006a03301900c1dc0e605f02d81600af05502a31b174415c0a802080c65c03e01800bc04600ec6812e06082ec13409601f00e806c030017803afc08003f81e80f204f01f00df7816e0a004f826811dd80c105802b41540a4bc02000f207603281140713a05d01e807c03c01d808eaa04400a0030010005c0220080024001fa0e506e0314179c0c1e0070fd07883b81d00d005871409a005aaa1c50540130090028e0607203501980c9ab819c0ba05702b01380900376ae2aa071422004f0180080032011aa804500e804401a0069d02e807c03c01d808c0351c02a811407602000f80765804101680a805201d008f56381955025c06e03200f806e0300178038009dac1fc0fc06001b80bc04101f00dc060011d6065d2aa071422004f02080c003a0110076b032e87141cbac0cba5540e2844009e03001000440117e81580a802080c4023c507803940e004c02476a357955025c072032013c07c03b01800bc009da8d5e06f032013c05ffc0f907a83000238008003081540a004502080f8060020c6c5d1077033c17c0aa04f80b8051d58e0606f032013c05f80080027810407c03c01c008003e013d6211e02b015009e03e010007c03a00eeac6af07801fc0de064027e5d0e285801c008002f01540410007c83941ae0c505c7f83e41e80d806082de80079030810407c03c018008358840418207e0385d004801b80a004f01f00dc05e0290100066e802400215541fc09e03f007aaa838013c06000f76a2d381680ac054aaa0fe06601f809974013c01e,0x166115ba157014f41490142d13b0134c12f612d1126b123b11fc11a5115910f610aa10600fc60f620f190ed00e790e220daf0d650d400cf70cd40c880c490be30b700b240acd0a760a1f098508f8086b083907b9076d07230689063d06010584051104c5044803c8036f030902bf0276021201d30146012100e200a3006400250000) else (0x1c50a082d80f205702080ec06e0198003fc1fa0f907703781ae0c5054d802801240820300168074032011be047010007d028813408a02000edf023808003e81b009a02000e8033000a004101f00f00520190088032fc08003f81c40b604f01f00eefc08003f81e40b604f01d80dfb81bc0be05802bc14009f0427f83f41f60f9072038419e0beaa812c03600ec06002d006001a800ec06001d00c804401c00ba804001e409203001480800333605b01fc0f203e01d80dc04d0007f83f41dc0e406f035017df40b603e01d80a804001d00cc001f40f405501c00c804801daa811c01d8074034019008801af816e0b2054826410e03688014008202d00e804401d2803c819c06002f01480937819e0bb05b828013e08488014008202900c8044019ec0b7057827c10e036ff07e83d01d80db060f8030015c0a804800c7b81820b705782a411d1c01d8074032011005e082b415208f04273f07f03e00fc078e7e0f807801e00e15541e009e038007aaa82a013c02800f55507f03200fc048d5e0e00398182020f90788047d817c0b7053027c10e0369701fc09e03e01800bc05400ebf00ac04801040638d015c09002080c7fc1fa0e106f034019a0a08003c41d80d0067830415fdac2f80fc07c01fc0b803bed60f906082f81600a003e65f0e28240082020ed45550e28356e8026006e02200b80280098d0afc13609704a016c0ae05402100dc04f02280f807003701800beaa82b815002e01457e01b806402e00a00255507f02b00fc02cc6c55507802b80e002eaaa0e005601800595e09f04782133c13e08f0424001fe0e406a033c17c0b7ff07c83b81c80de06a030417ddc0be05782b415208e04257e2aa804b3c15e08f0426b10bf03901a807f03c81900a804f02080fb5885f81c80d404001fc0f206402a013c07dfa0db05f02ec16409f01d555057024005c010,0x154914d8146713f81387131612a6124211de117b111810b210500fed0f890f250ec30e600dfa0da40d4d0cf60ca00c490c000bb70b6e0b250adb0a9f0a600a2109e209a309640932090208ac0848080907ca0774071d06c4066b062c05fa05a104c60487043b03fc03b003710342031302bc0259020301de01af01220095003f0000))) else (if page < 16 then (0xed073ffd07303901760b005682932f030015009003880c40210007f83e81dc0d406782fa3803c016808003a01a00c80465803c01800b404601d008c780b604f01f00ec04001f008f3f07f03b81c80d006682c010207e03801075885e010007d03c81a00ba05a01c6b108c016809203701000640237e03f81e80f206101f00dc03fc0c0fa07b0330190077978c6c0ba057027808203fb802000f2071037013c092030de06782f816e09f04d0228109fe0ef0678104063c508003fc1fa0f90728386000fd07d03e41ca0e1062c400a0030016808003a0110045d208c027813809801c00dc04402000f0028010004e7e0fc07c03c0102041c105682a40839781740b604800cc021960bc05802b414808bcbc5f905d02d810004101f00e0060026010005b2418e0c505c02c015a0a9ba012e08800f806002f0100064024011007003001597438a0f0028813c023c08cba1c502d015b1b02b813c09002080c403d8d816c0ae048010406c031c6c1c5078035415c09002080c71b02b812007102080c7f81e00ac04801f8082031c6c0ae0560240082031aa811c02d811407802000e80640280110034001fe0fd07703901c20c104ff382f81700b7059025806d7804001fc0f205501b8067b51bb41e0070ed46af07801c2000fd07d035418a0bcbf00a80480104063ca0c505e02e0164094cba1c507281571b03c41820b101700a35785801fc08003081600a004f0228082e0080038819409e0450184001fe0ee07203781a80cf06382fa5c0cf028813c07c030017809bb51d04d5fc58d6065d0e283923805c02680ec04001d00c8046d415541200120086002000f205702080f80780370100066000fe06e03081640ae04f01f007c0237808c02000f2074024811404001900a55402800f007003000f80740320110025e026c0b604001f40f206701f00dc0653c09204501800b405202000e8064023550230030014809804001900b00500157407a03700f807603001780b401c00cdc05001f00dc05e029010006402200edc05001f00ec05e02d010007402200e,0x178c1774171e16c5166e160a15b3154f14c2144f13e91385133912e0127c121911dd1186112f10cb10240fd80fa90f5d0f140e7a0e240d7d0d310cf20c990c400bda0b8e0b380aec0a5f09fb09a5094e091c08ea08a00861081807e6079a071a06c3065205ee05c9058a052604e7046a03ed036f02ef027101f5017500f8007c0000) else (if page < 17 then (0x12c035810406002d0120074023ac425c06e03200f806002f01680a401dbc0dd06c835017c0a004f823bfc1c20dc06a03401820a0ed60e407083781820be05781f40f603bb5009002780bc02400f00265d0e282140cbfa0fa07a03841b80c105e70837c18209ff1072834019c0c505802baaa013c03e00f0026b12e91554120010c6c5d106082b8120041018f0830416e09f04b023b8a13a01f00f0076032015006a000f907883841bc0c90506b10b802000f207103701900a0030016f703501a00cf05f028013e0848003e41e20ea07202f816e0af01b72033c1760b0057827c1098d8ba20e406782f811c08401700b0051a80cf05f02ec14009f0424001e20e406a033c18a0c10548212000fd070835019e0c90628283e41c80de068033c19a0b005682a411c08bfd07c83c41c80d406783141800b00420047f41f20e405782b4153fa0f9070837c1a80c1aa80e406f03501a00cf06282bc10804ee283fc1f20e406f03501820b7ed610007f83f41f40f9077037815b0007883b81a80d006282c0152084f105f02dc15e0aa054f883901760b705682a7fc1f40f6072035019e0beff07c83901c20d406782fb9f83f81f80f004081075019e0be05b828013e0848003e41c20cf0668283c00e407002d01580a80120050018009abc0e406a033019004400a0030013c41c80be05782a411c084f907883a81d3740b6059ff83841be0d48003e41e20ee072034019a0b08003c41c80d0066830415a08cff077839015fe20ef07202bf841be0d404fff83e81f20e105f02df841be0d4067f883bc1c80cfeae072ed47410397f83c41de0e4ff077839019ffe0f907b03841be0b8fd07083741adf20e106d0367bc1c80cf057ef835019e09fda06b0353a81cc0e4,0x13f1138d130d12aa125411d4117b114910f310c4106e102f0ff00f970f4e0eea0e930e130db00d3f0ce90c690c130ba20b3e0ab40a2a09e10998091808b4084107d00787073e06e80692064605f005a6052904b604600431040f03e0037c031802e902ba028b0242021301e401cc01a701780149010000d100a20073004400220000) else (0x2e8155400fab8aa81c5088013c06002d010004401d1002280c00400110070016000f907883901c20de06a0314140084e7e0fc0780304102041cb80ba05b02b815009e04e026007002000471428011e02080f8078038010007c027f40c105e02ec16e09a01d7c82e409dfa0bd0277030b802000fe07903901c40d406402800c2aa008fb51554120010e820fe07001f80c174023809e04e013407602000a6870b003e019808003081780a002000eeb00e28330190005cba1c506603200cbac40fe05f02a013fb583901aa0cc06403141820bb04201f00f00410187703ac1bc0d6068033c19008e045c7007802000e804c019c507f03c01980c803f01c23005502280e004001900b702357858010006102e014008a02000fe5c05d02a010007a02080f80780320180080035c507f83f41c204e8003c41dc0e50680316000b804101f00e006002000e80500198a0bc05d02c015c0ad042f1410204e8003f41f20f107403901c20d106082dee815501c20c105081400780380180064022004fd07c83841bc0d00504001e20ee07203401920c506082b6000fd07883841bc0c906282839f83f81f80f80408107b583f01f0081020c001fa0f907883a4177c508003f41e20e406a033c1920b08003f41e20e406a033c1920c505802139f83f81f00f004081078a10007e83c41c20ce0668306000f1072033c19a0c1056e5c05d027808203ff4077039018a0c105802bc1420940470210083dc0de06082c015e0a004f82138a04e018dd005b027013003e01c00dc0640260100058011820ae04801040638a0b805b82c015e0a9042c001e20e4070835018a0c105802bc15a0848003c41dc0e1066830415bc80e106a034419e0c50425f806082400820318003fc1f80f807202f81740b605802bc11d7e8ba20ac0540104063ac40f207103501a7589740aabda8d5e5d02aac801a80cc0640110040014006002756381955025c0ae042019009e03e01d80c005e004fd07a03c41b80c1056f2030415e0a904f8238110087,0x16fa16d5165515fe1580153414a7142913d313b1138f130212ea12b81279121311931154111510d6102f0fbf0f750f1e0ec70e470dad0d700d260ca90c530c300bb20b180acf0a5e09fa09ae096f092508b4083607ea0786072f06f0065905f605d3053904fd04a7041c03c5036f033002a50259021a01f501c3015300ac00630000)))) else (if page < 21 then (if page < 19 then (0x5f02e016e0b205702a012c08f01b5fa0540260082039e506603141820af0568270120084e506403141820b00548260120084e7e0ef06782bc0fc070cb813605d02d815c0a801c005bfc1f00f007283841a80c506082a013e08e0420107b583fc1e00e506a031418209c03c0104061de0c104001c409a04101800b402300071037013406002d010004401dab838a0cc0645550e283f81980c803f7f033019007e028813c02374023009c04c00e0052016008e5d066032018a055022e082bc10a04101fc001fe0ee07203781a80be05be5e05d02d813c04101fdd004e026009e038018008002c0110060022f011804001e40ec0490228080033c80d406783341960be05b821006d0007e83d01cc0dc06282f2100fe07d03d81e40ee036d6065d0e281c80d406602d015b1a03c41c80cf060821006c02ee283e41e00e10670334061c507c838419c0cd04f007aaa044418a05502280f007002000e80663005702380e004001900a4700b604b0208074033fe0f907203841a80c1057dfa0608278120041018807bab1abc0e7fe0f907083781820b701b47007802d0100074026011c104001900c2054027013409004101f00c003a0110024d022810406002d014808003a019008f141c00cc06401800ab978c6a1c507f02e810a04101fdd02aa87141fc0ba042810407f0007f03c41ca0c505802bb5787141fc0e0066032013c05f8003fc1f80f807202f81600af04f8213e01ee0d906a032013141026811408203001000740280110074001fc0f9078033c1920c10270107c41c20c105f02f01700af05065d0e284b81fc0ce01f00c005e0260077f83501820a004f826812d0007d83e01e20ee07583901900be05b82c015f7e04001fc0d605e02780f80777e8ba20c103881040630007883901c20d4062830415e0a90426b032e87141fc0f006701bfb51cfc1e0070ba012e037010407c030017806c02e0120088038009ac0cba1c5088013c060029010006402200ed906b82f81700b7059026406d0007f83f41e20e406483141820adbf45d10608104058028cba1c5070014409e011bf00c102080b00517804001e40e605801c554022805c014009,0x18a3183317f41784171416c8166215be153114c11451141f13d3137d131712cb128f122b11df115210e11071101a0fc40f5e0ef80ea10e4a0dca0d730d290cd30c7a0c550bff0ba80af70a7b0a3109cb0965090e08a8082a07e1076306f2068f060f05b9052104bd047103f3039a036802c1023401d10160011400c80089003f0000) else (if page < 20 then (0xbf05d0094046015009801c00dc0600260100044015700af05682a414c088d605d12aa044018204f02080c005e020008dd02aa046013809801c008002c0110056af0b003f810006102e014009e0450107c8330120061028f142000fe07e83e419e0cc064813b5807142200c80570270130090042813c08202f010003afc02a0130090004c600f204901c0080032014008eae0e2850409e03e01800bc04001d00900478a0ff07703781a00ca06302fc13e084aaa1c507803540e1740aaa13a05d01e807c03c01dd550e283c010a0708103f8106000fd07c83601ae0b7d5c5540e2830009e04101f00f006002000c8047f41c20dc068030413fc507c83c01a20ce0608240082030c680fd07c8390120041018f141ca0cc06082bc15a09c0484001e20ec06803141820af8003f41e20e1064831418209faa8110027813406002d0100044009c08aa81c5060818009e038018008002200ff1075039016e0b00548292000f907a039c16e0a9c6c0ae0540240082031008f6a358155438a0e5d5e5d02aa83800c155018005802080f80760300100074032011f1077039c1a00cc05802b0153c507803541580700164001f20e4070835019e0c50500212000ff07883901a80cf06282c015a084cba5d00e2844019804f02480c004001d008cb023804d022810406002d015008003a014ba011004f027012004f02680c0041ba0ba04e026c1157e8ba212805602a007003001300238a0f006a81c0098048e28138093f20f106783141820a902080c2000fd07c83941c20c5060f141820b705782a411d1802480e0040019009f1413e04ea082000e206e028012408a0380180080032014aa814101f00ec07003001780b404001d00c805230038010006402800f003f1426c04101d80dc05e019003eb032e95f838a1410240104078030017808003a014008f140c204e02680f803a011ba011806f035017c0a004f826011c08401c0080011dc0e406082f815e0a904f82132f07141fc0ba057021408203f8083e41820410180083e01c00a803001040737e02300a804e026012003800b4701d80d0066832808203c010007403401994019408a03801800a4011e20e406082f816e0af0470213e41e20e406803341820af,0x195c18b5186c17df175f16df16a31632157e153f14db144e13d01391132b12ec12ca128011e6119d112c10d3106f10180fb40f410eb40e5e0e140dbb0d7c0d3d0cb00c4d0c030b920b140a8709fc0989094d08da0890086d080a07b30769071f06fc066405ca0573050f045b0404035d02fa0294024a0201019b011000b900560000) else (0x3b583f81f00c0037017808203c01be5d0e285c01f00d504001c40dc04f01865d0e283c01ca0c002080f80600298003fc1f20e506282dffc1c20d506803141418d438a0fe07282e808203fcb80ba05b010407fc507f039417409e02080feaa871410a04c02465e2fc82e815c04101fe5c05d02b808203fe283c010a07002601238a0ff06782bc15a0a904f82380637e038a0ff06782bc13e08e01880b0051c80cf05b82c015e09f0427f839019e0b705802bc1098d0aa80c005d02d809404101f00ec06001d00c8038009bb0aa81c508f013c07c02000f80678a14105b01c80a804101f00ec06e02200e806c03200a002714180078039018008203e01e00ec06001d00c8016aa030010006e027810407c0300178074032004d5c1c508e046007803801000740320138e00f005602000e8064017ab8ba01c50b8027013008003881b809e04802080f806197438a14105b027808203e01d80dc03c01d00d80678a14105b015008203e01d80dc03a01b00c80580091e02780f8076037017808003e01d00cf6030016809004001d00c802efd1744aa812808c02b01500380180080032014005001357955023c11807f013c08a03b01c008003e01900500130016c04101f00ec06e03000e806400f550230038014808003e01900a00280098004101f00c004e01d00c801f2e87141e006f02780bf5887141e00c0040810405397019e0c505802bc15a03a01b4d816c03e01c00dc046016d6065d0e28504078038010007403401900b41010e5d0e283c41a20cf03075638199742e00cc06402000e206e032013c082030014f141aa09e026012003dac42e008003c81c40dc04f02680c358197438a17e04001fc0fa07903701a809e03e01df5638198d0aa812e05b02b80dc06401f00c001c004eac70332f18d8bf2554097035019e0b7050027c10806402780c000997038a13a05d02d80f403e01e006b5785f02f00fe07e03e00fc06402e016008203c01c6b006603200a204f008f141e20e505782a013c09002080c78a0ce054027c120041018dfa2aa83c015009002080c6020fe07d03e01e80f107003701800bbafc03700f805c014004e7e0fc07803901c20d406783141400840408106740ba03681ac07c03c01d80cbab1ac0cba1c507b033c14c07003301680ac04dbe02000fa079035813408201daaa0cc04f013003dca0c505b82c015e0a9aaa0cc064013009197438a0cc06400178a0cc064024009e01f007f4107c03800f0060,0x1c0e1b9b1b1b1aa81a5e1a1519bc197d192618e7189b185c181217a1172116cb167515c1154e148f13ea135012d0127911c5111e10790ffb0f9a0ee60e320db50d350cd20c860c2d0bc70b700ae30acf0a8309cf09850912086b07c406e9067605cf0583051204bb046203e4039802fe029a0200019c015d011400d50096003f0000))) else (if page < 23 then (if page < 22 then (0x5d02aa801620030013808002200c003dd02aa802e4408374023c09e04e026007c03b01b808001dac0ba212c06602b015003c01800abb585e01f80f803b0160083dac2f80fc07c02000f405c01e7f83c41ca0c506082c015f97038a0d406082e015c0ac05402000dc04101f00f001d97438a10007c83d01aa0b703f65d0e284a00d403801800a40480059704b00d603e01e00c005e02d014803b5795542fc0fe07e03901c008003201800a804f01f4b007803001780b404801d005c001e20d4068033c18a0b00548213b81c80c105d82c015e08e0427f83c41a80c1057828013e084020c001f00e106f03581a80d0066832013197038a14106782e815c09e02780f80780300100077fc1e20e406a030417c0b704feaf32e87142c00fe04001e40c2054027813009202000ef202d01580a803600f005c024006f1072030416e0af04702135785f81c008003f81e40c806002f013c07c037ed60f4078830415a05d0268077579974ba05550e285041c00c004c0200078038010007758197438a16004001e40c205e0278130041550180080037010407c03c01c00dc06002f01680380092e02780f806002f011e5d2aa0714180085040010407c0300178074033974aa81c508f021409e03e010007c03b97438a14101e00e004001d00c804eaa04b025010007883b81a00b001e00e006002d01480775795502820fe027811407c03c010007c03a01a00a6af07f01bc0c804f017d54094030008203e01c00c005202400e8064014004ff07883841a00cf06282c0152084cba1c50a083f01980b005702b415208504001e407603801000778a141067813c07c03c01d80c005e02000f80772e87141fc05f027807ffc1e20e4070833c18a0b00568212e815540e78d8aa812e05702780dc04f01f00ec06002f0030013579740aaa0f003870232e955038a08003701840bc058028013c09203e010007c01dc505f02f01760b7055026b2e974038a141070027813806002a013c07c03c0106af2e815502820e004f02700c0054027811407c03c01000135797402820e004e01800bc04f022810407c03700f80136183f81c005f027807f2e97e438a0ba05b026009e04101f00e003e01d00ce5c06a033c1740a0042010407f97438a17008083841aa071037013c0617c03e81e40e205c02080b7b583841bc0d005001f00f1ac0cba1c507803841ba0d40678320140081020fc83c01aa0c102080c23004501c0080032016002eb12e8047813c09802a013c07c03b010003bfc1fa0e4070835019e0bed6216004001840b00500278114041f20f0072838418a0c102080c32e87141fc0e50708300152080038810407c030,0x1e271e021dab1d861d711cf11c7e1c251bbf1b691ab51a4f19dc195e18b7185317e2177f170f169115ea158714d31464140e1374130e125a11cd111910cf10350fb50f420e8e0de70d9b0cf40c840bb60b1e0ad20a620a3d0996095708890832078b06ca061605ca052304bd043d03e6038d02f302aa025301c6017000fd009a0000) else (0x19e0c505f02e016e0b005782a758197438a0cf05f02c015e0ade046b032e87142c00e0040013c04001d008eaf2aa85801fc0fc070030010007e027811408201d008e5d0e285041f80f006002bc10004101f00ec06201d008f0235784780a804f01f00ec04001f00e803b5885801f80e0040014009e04501000775885041fc0fc040013c08a03e01e00ee7413607f83b819e0ba05b02c015e09f02080f807803b01beaf2aa84781e009e038015009e03e01d808003a011d5e5d02aa85801fc0fc070013c03a011ba05550e283c00a204f008dd00a082d809e04501f00f007603801b80c005a02000e804758197438a0f1067832015e0ad054823b8a0f106782dc15e0ad04ff8833c18a0b705782a413fac425c066032013c07c03b01800bc023ac0cba1c507882dc15a0a904581325c110067813c08203e01d80bc05a01d008e5d2aa07142820f106002c015a03e01e008003e01d00d003b6c9abc2820fc078033c16e09f04b023811608003801900a804f02080ec03b740aaa1c50a083c419e0b805b02b415204101f00ec03a013ba05550e285040d404f026010407c03c01800bc052011f105b82b41540a9046756381955025c06402780f807603001780380097e8ba20c102080c4023c506082dc15e0a904fe5d0e285c025c11004001c409e03e01d80c005e02000e80478a0fd07883341800b7057827c1380980487141fa0f106782c015e0ad05482701219e0c505b82c015e0a904fd54088014009e04501800a404001d008f6a3579748aaa09e00f5550e2833818204e02676a3579974c6c5550e283f41e20cf05800b8058028a082e80e405402780f807803b010007c03a011007002800c004ed65550e285001e20cf06082000c204c024010407c03c018678300100061028013c09a04101f00c003a011e284001fe0fd077037817c0b7d625d22aa847823809e027811407c03b0100074023ac0cba5d10e284001fa0f106002000c205002080f806001d008eb032e974438a11008003f41e20e4060014008203000e804401dc0ccba5d02aa871427411c078833c07c03c01d808003bda8aaa0f003876b357997438a0fd078830010006002080f807803b01880472e07141fe0ba04f810407e03101600a3a01c08d5e17e07802000fe06402f015009e03e01df6b0e285001fa0f106002000c204101f00f0062011ed66af32e87142c010107e83c4100061027808003a0118003fc1c80de06a02dc15f5502820cf027811407c03c01d80c004001f00e804758955028204f02280f807803b010007c03bdac1e20e406a030413e07e03e65d2aa07142200fd060827c0e006002080c003a011ed66af32e955038a14007e8304132080038018408203e018007402397438a10007e83c41c80d406782c00e004c02465d0e2833818204e0265f82aa044018209c028013c08a0410180047581974aa81c5088013c08203000e804757155038a110040013c08203e01c00c003a011e283f41e20e10678104062011cb80f106782e813e04101f80c75807140c204e01f007803a011ba455507802400e0010,0x22e922862220219320df202b1f9e1f1e1e9e1ddf1d381cb81c5f1b9e1b1e1ac71a7119f1197e18f31832173d167c15c8157f14e51499144f138e13031285122f11af1163111710700fa40ee30e4c0de80d410c730ba50af10abf09fe097e08d70830077c0725067e05f1058b04e40409036f032302960216017c011800b2004c0000)) else (if page < 24 then (0x17e027411c08c030408203e01d807c03a011d601c506782bc14004101f80ec062011d6065d2e807142200e0030013c08203000e80463806102680f004001d00a0046aa04400a004f02280c004001d00c80440150407601d00c58010006102a813c08a02000ee5e2e883c41c80c105d02d815e0a004f827010808002080f80710007f83901bc0d406782e816c0b0057827f1b17e41c80cf05802bc10804101f80ef8116a0282054027811408203e00f8074034010e046b032e87141c00c0040010407c03000ef6b32e87141e00e1067030414007802080c2e904b81f00f004081b80c804f02080f80760300178040009ac038a14107c03c0182080027810407c03b01800bc02174825c0f004801c00dc06402780f80760300178040009ac41f00e0040014009e04502080f806001dd6065d07e83e41c80b005682a758197438a0fd07c83c41bc0cf04c823bb504b812006402780f8076030017804000997438a0f006a83041020418003fc1f20ee072038418209fe7c1c5097013c07c03b01800bc01d0007f83f41c80e106a030415fc507c83c01c20d406703041400410186ae2e8071422009e04e013c0820300148047579740aaa0f80780204083974ba01c507c03c013c08102080f807603000e8046fc87141f00f006082b813c08102080ec03a01188038013c060028013c08a04101800b403a011ed45f90e2830415c04f02080f807603000e8047b51abccb81c509704b015c0ac02780f807603000e8046000fd07883b81c80d4062830415a084d6065d0e284001fa0f1070833818209fd6065d0e284001fe0f106782bc082031008e5d0e283f81e20c00408104062011fe07e03c018008103c010402397038a0c0027810407c03b01c00c003e01d008e5c2bf155438a13a09b04001fe0ee06f02d808203e01e00ef76071428204f01f00c005e02000e80478a10007f83f41dc0de05b82bf58197438a0fc078830015e09e040810407603000e80472e9740aaa1c509d04782380f106782780a804f01f00f007602000e8047b51abcba455508f02780a804f01f00ec04001d008eb032e87141fc0fd078830015e09e040810407603000e8046000f106a034019e0c505782a4109fc09e03f013c02200f00276a32e974038a09e027810407c03b0180074023ac0cba1c508003f41f20e106f033c16e0a9d620fc0780204083ac0cba5d10e284001e20ee06002b809e04101f00ec06001d008eb032e871418004f02080f806002900e804401d0007f83b81c80de06a02dc13fcfc1fc0fc0600204082011d601c5078838418208402080c4023c507883941820af04e02400fc03fcba5d10e2830417c0b7057821010007d03c81c409c04101800b805801d008e5d0e283f01e20c105c02dc15e08003f013808203f018007803a011cba1c50bc03c41820be05c02dc15e08003f0138082038d6214104001f40f206802280ec07002000ee5d0e283c41820b805b02bc15209f03c6b032e87141e20c10578138083ac0cba5d10e2844018204f02080c003a01100778833c18a0b705802bc15a0a9,0x22cd224021c0212620c2203520071fa31ed51e4a1dca1d301ca31c161b551aa119ed196018fa187a17ed1794173016bd165915db154e14f5144e13b4131c128211ce115010d010430fd00f6d0ed30e120d920d2e0c7a0b920aeb0a2a09b9096308c9083c07fd072f0695063105d8056504f403ff0324027001e3016300fd00630000) else (0xed45d20e2850413c09003c01040760300100074032014ed45d02aa871423811004f02700760300100064028011ed465d2e9155438a11e08e027807c03b0100074028011e0465d0e284700ac04801d808003a019008f6a04f820008203b0180077811974aa80c105f027c08203b01800740239701bc0d406082e814009f02080fc06dac0cba55406f02f814009f02080ec06001d008803a7411c02080f807603200e80400177e038a118070837816e0af056827c13809a04c024011c038cf06282dc15e0ad054821b58197428204f02080ec06002f00e8047b502000f204101d80c003b7e8ba25540e285041e20e405b82bc13e08401d80e006002000e80640097e8ba25540e285041e20cf05b82bc13e03b01c00c004001d00c80135807142800ff07082e813c08002080f0070030d601c507f83901a80c105d02d813e04101ff022fc850416c079024010407601de0465d0e2847023007901e00ec07002000e8064022008ed45d22aa871428209e03c80ec07002000e8064023550230100070837817c0ba050027c0b004f01d80e006002000e8064023da8aaa14107e83c413e04802080f807603000e80478804101d8076d481cf9f15579f169f581a1c2380fd070837407602000e8064023c004101d807758197438a0f1077033c17c0a004fe3408003fc1c80de06a02bc13c09c04c024009e03e01df6b07f83c41c80d4060827c102041ba0554072033c1740b605802bc15a0a9047021007c03c01d80e006e02000e8064022004d601c508e013808203b00e8043fc1c80d406082f81740af04f8210083ac01e20c1057827c082031,0x128411d0111c10680fdb0f820ef50e750dce0d5d0c9c0c460bc60b6d0a8509aa091008830810075c06b505cd052604f604de04c604ae042103f2037f02cb0258013c00d600590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1571 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11105 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000200000000000000000000000000000000000000004001000001000000000000020801000122100000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11106 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11106 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11106 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11106 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11106 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11106 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11106 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11106 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11106 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11106 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11106 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11106 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11106 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11106 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11106 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11106 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11106 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11106 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11106 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11106 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11106 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11106 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11106 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11106 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 35, refAt (1536+i.val)<11106 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1571) : refAt i<11106 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11106, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1571) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11106, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1571
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb8358803ae0c3e00eb831f803ae103a00eb807580a2607620289814480dce02a60373812f80dce040a0373847c82f3a05130af90144c0a140513068b0144c0e44051303950144c0e6405130c190144c190c051300b50144c02a40513040d0144c28cc051307270144c2fd40513028901b9c104406e707d301b9c290c06e70c3501fa40a2618320289857c80a26050a0289834580a260722028981ca80a2607320289831f80a26075e0289838980a26181e0289835880a2604ba0289830f80a26112a0289814480dce05060373807580dce07620373840e80dce0c860373831980dce0c92037381ce80dce073e037384d080dce02720373808a80dce014e0373805480dce14660373839380dce0736037381cb80dce04b6037385fa80dce059a0373817380dce05d60373820980dce1856037380be80dce08860373841c80dce0ab6037381de80dce07520373825380dce12ae0373828d80dce042a0373840a80dce08920373834c80dce0432037384c380dce0492037382ca80dce0b960373836680dce0a260b228075c303c01d70c190075c2be401d702850075c1a2c01d703910075c0e5401d703990075c187c01d7081d0075c18fc01d70bf50075c0b9c01d702eb0075c28cc01d703730075c1c5401d700eb0257c054c095f01710257c10bc095f042d0257c0854095f0219051a403ae15f200eb8142803ae0d1600eb81c8803ae072a00eb81cc803ae183200eb8321803ae016a00eb8054803ae081a00eb8519803ae0e4e00eb85fa803ae01d604af8208812be0fa604af8521812be186a03f48075c0dcc01d70af90075c0a1401d7068b0075c0e4401d703950075c0e6401d70c190075c190c01d7063f0075c048c01d700a70075c096c01d70bf50075c0b3401d702e70075c28cc01d704130075c05f401d704430075c156c01d700eb0257c2564095f062d0257c0944095f075101c54110e0722044381ca8110e07320443860c8110e0d62044381d78110e100e0443831f8110e0e2a044381138110e181e0443830f8110e103a044383218110e015e044380538110e01520443857c8110e1466044383938110e07360443812d8110e17ea044381668110e05d60443826b8110e0bc20443810c8110e07ea044382248110e147e0443810a8110e0f0e0443842b8110e0d4204438111826d206e7025301b9c306406e70af901b9c0a1406e7068b01b9c0e4406e7039501b9c0e6406e7061f01b9c1ac406e709a101b9c04bc06e7028301b9c28cc06e7072701b9c0e6c06e7039701b9c097406e7025b01b9c2fd406e702cd01b9c0b9c06e70c0f01b9c0bac06e703d101b9c267406e703cf01b9c0a2406e70be301b9c097c06e7090901b9c1f5406e7020701b9c1d9c06e70bbd01b9c156c06e703a701b9c12bc06e70acd01b9c0c5406e70515046340a2615f20289814280a260d160289851980a2618320289839380a260736028981cb80a2617ea0289817380a26059a028981c880a2607a2028984ce80a26079e0289860780a26072a028981cc80a260c3e0289840e80a260c860289831f80a260d620289832480a26073a028981cf80a2613420289805a80a2601660289805680a2601520289820680a2604ba028981d780a2614ae0289812580a26147a0289855c80a2603f20289855680a26172e028980af80a260822028983e980a260af6028981e680a2613320289861a817d2050b0c190142c2684050b00ad0142c029c050b00a50142c02a4050b02830142c1034050b025d0142c096c050b0bf50142c0b34050b02e70142c303c050b021b0142c28cc050b07490142c1b04050b05510142c17c4050b05650142c158c050b0bf70142c23ec050b047d0142c11cc050b04770142c08d4050b00e50142c0fd4050b000d0142c0854050b023b0142c0bcc050b020b0142c0094050b01510142c0e64050b03950142c13c4050b04f90142c0a14051303af0144c0a2406e70a6b01b9c08bc06e7009301b9c30c406e7014301b9c2d8c06e703a901b9c13dc06e709ad01b9c1aac06e70a6901b9c2a1c06e7098501b9c0efc06e70b5701db40a26181e0289860c80a2604360289820680a261466028985fa80a2604b60289805280a2613420289805480a260e92028985fb80a26046a0289817380a26014e0289816680a260ac60289823980a26042a0289823b80a260476028982f880a2611f6028981fa80a26004a0289814180a2602a2028981cc80a2609e20289814280a26075e028980e180a2608fa0289800680a26072a0289827c80a2605820289810580a2605f60289817980a2601ca0289836080a2601620289805680a2604ba0289817580a260f3a0289827780a2602fa0289861880a260286028985b180a2609ee0289822480a260d9a0289855b80a2604320289827480a2605b60289824e82332050b086f0142c054c050b036b0142c2194050b016d0142c0db4050b032504d84054617ea0151817380546014e0151816680546146601518054805460e92015182b18054608e60151823b8054605f60151860c8054604b60151817980546047601518052805461342015185fb80546046a015182f880546181e01518175805460d66015183e4805460a2e0151801b80546099a0151823880546074e0151811e8054603fe015182218054602a2045e8141c2be405070a330141c3064050707270141c0e6c050703970141c0e4c0507040d0141c09740507025b0141c303c050702410141c2fd4050702cd0141c0b9c050702eb0141c147c050703fd0141c30b405070c3d0141c3114050700a30141c027405070c270141c1f9c050700910141c229c050700930141c0dcc050702890141c1724050706430141c1a24050702850141c2c2c050706470141c14f40507025f0141c00ec050705ff0141c15fc050706fb0141c252c050702fb0141c0a0c124b0369061f40a160742028584d580a16170a0285814282496124a03b48622c2be4188b0a330622c3064188b07270622c0e6c188b03970622c0e4c188b0bf50622c0b341889) (ReplayFast.packedGroup 3 0x317851980c5e05d6031785fa80c5e05ce0317860c80c5e04b60317807580c5e05120317860780c5e075e031780e180c5e0b0a031781fe80c5e15f20317814280c5e0d16031781c880c5e072a031781cc80c5e13420317805880c5e05060317839380c5e07360317820680c5e04ba0317812080c5e059a031781e880c5e15860317852b80c5e110a0317812580c5e147a0317808880c5e04860317818b80dce06160373851880dce0752037381eb80dce03f20373820480dce172e07d28144c029c051300a90144c0b34051303870144c0ae4051300370144c18ac08ed00eb857c803ae050a00eb8345803ae072200eb81ca803ae073200eb860c803ae134200eb8141803ae04ba00eb812d803ae181e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7a101b9c04e406e700a701b9c02a406e70bf501b9c0b3406e702e701b9c0bac06e70a3301b9c1dcc06e7070501b9c18ac06e708d101b9c0bd406e7062901b9c127c1201) (ReplayFast.packedGroup 0 0x49f80978127e062a049f85c48127e09aa088c81b9c306406e7025b01b9c045406e7))))
def a0 : List (Nat × Nat) := [(117,0xd605540a0827c10004101f00ec06001d), (168,0xed665d2aa050413e04101d80c003a011), (321,0xed408002080ec06001d), (322,0x5540a0827c10004101d80c003a011), (324,0x1ac428207902280f00760380100074032005), (395,0x2aa05041800ae04f82000f204101f00ec06001d), (441,0x35895502820e406a030010007f03c81c409e04101f00ec06001d), (545,0xd605d12aa05041800be057827c09a04101f00ec06001d), (591,0x1ac428208003e81e40e204501d80e004001d), (1570,0x3b5050413c07802080ec06001d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa79015fc1504107100eb8519803ae05d600eb85fa803ae181e00eb860c803ae050600eb857c803ae050a00eb8345803ae072200eb81ca803ae073200eb8000803ae0e4e00eb8206803ae14da00eb8046803ae082200eb8049803ae075200eb80e2803ae00fe00eb8117803ae073600eb81cb803ae04ba00eb812d803ae05ce00eb8129803ae051200eb807580afe075e02bf833a80afe02a602bf84b080afe169602bf838a80afe180602bf856e825ca01d701c50075c096c01d70c290075c079401d7058b0075c127c01d703a70075c07d41665007f8097801fe0246007f8053801fe0152007f812d801fe059a007f8358801fe0c3e007f858e801fe03ee007f80fa801fe0762007f81d3801fe062a007f83c7801fe0ab6007f826b801fe00fe063a8000c0a14000300b50000c029c000300a90000c30640003040d0000c2be400030a330000c1c9c0003025d0000c096c00030bf50000c0b34000302e70000c0bac000300eb0000c0004057f0411015fc1f4c057f0c35015fc0474057f03f5015fc0e1c057f0a8b015fc0304057f0037015fc00a40a2d011d805980476014e011d80128047600ea011d815f811ca00030c190000c26840003025b0000c09740003011d0000c097c00030c0f0000c054c0003086f0000c03ac00030af90000c0a140003068b0000c0e44000303950000c0e64000302830000c0bac000304130000c05b40003000101b9c0ec406e70be701b9c081406e7093d01b9c2dc406e7025701b9c269c06e708bd01b9c1ca406e701e7046040006181e0001808e8000602a600018437800060cea000180758000615f200018142800060d16000181c880006015a00018053800060152000181418000614660001860c800060e4e000181cd80006072e000182068000604b6000185fa80006059a000181738000605d60001810d8000605120001800080dce07a2037385a580dce079a037383b380dce06e6040b81c08102e06fe040b84ea8102e04de040b82f08291a06e70af901b9c28cc06e7072701b9c0e6c06e7039701b9c1a2c06e70b4b01b9c0f3406e7076701b9c0ff406e7041701b9c161406e7039101b9c0e5406e7039901b9c268406e7013901b9c045406e7025d01b9c096c06e7031701b9c136c06e7042101b9c21cc06e7096301b9c09bc06e7070701b9c102c06e703a901b9c1a3c06e705cb01b9c2044172d031780b680c5e02720317808a80c5e014e0317817380c5e14660317838a80c5e13060317860180c5e085e031782c580c5e07520317810a80c5e0f420317846881c1200030a330000c0bac00030bf50000c0b9c00030c190000c096c000300eb0000c0a240003011d0000c05b4000304130000c1614000303fd0000c2be4000302850000c1a2c000303910000c0e54000303990000c2684000301230000c02c4000300ad0000c1c9c0003039b0000c0e5c000302cd0000c2674000306190000c242400030b4f0000c2614000305d30000c21cc000306d50000c0004062f021f018bc0944062f073701c54047601d6011d833680476050a011d805a804760152011d860c80476081a011d857c804761466011d839380476181e011d81208047617ea011d817580476062e011d852c80476023a0373820880dce0fa60373852180dce186a03f4808ec303c023b0241008ec0bac023b00eb008ec19b4023b0bf5008ec3064023b0317008ec2964023b0283008ec0ec4023b03af008ec1614023b03fd008ec2be4023b0285008ec1a2c023b0391008ec0e54023b0399008ec02c4023b0a33008ec1c9c023b039b008ec0e5c023b025d008ec0b9c023b0335008ec0dcc023b0c29008ec162c023b011d0211c29ec084706410211c0f34084701e9054040476181e011d860c80476022a011d84d08047615f2011d8142804760d16011d81c880476072a011d81cc80476075e011d80e1804760506011d818b804760762011d819a8047601d6011d85198047617ea011d8173804760e4e011d81cd80476072e011d81208047605d6011d83368047614b2011d80588047607fa011d82c28047606e6011d8614804760b16011d812d804760f42011d81f6804760846011d80be804760272011d812e804761072011d81d48047616e2011d83b98047606ce011d80fe8047609b2011d826d804760842011d85178047612c6011d81e68047611b6011d828b804761392011d824780476023a0600826cc303c09b301fd026cc0d9c09b30c19026cc0ebc09b301c3026cc0e4409b309a1026cc02c409b300a7026cc2be409b30a33026cc1c9c09b3039b026cc0e5c09b3025d026cc096c09b30bf5026cc0b3409b302e7026cc289409b30895026cc12bc09b3023b026cc072409b301bb026cc18a409b30475026cc0d2409b30901026cc11ac09b304d901e7412be03fa04af84ef812be1016045e8211c097408470a950211c108c095f04030257c0914095f0235024340dce181e0373860c80dce075e037380e180dce072a037381cc80dce13420373814180dce15f20373851980dce0e4e037381cd80dce04ba0373812080dce17ea037381e880dce15860373852b80dce110a0373812580dce147a0373808880dce04860373810180dce1462037381d480dce08060b96818bc03ac062f0285018bc02d4062f00a9018bc3064062f040d018bc2be4062f0a33018bc1c9c062f025b018bc2fd4062f02e7018bc0bac062f0289018bc0c5c06e7041101b9c1f4c06e70a4301b9c30d407e90317818b80dce14660373817580dce17ea0373817380dce18320373812d80dce01d60373814480dce04a6037381d780dce0b0a037381fe80dce15f20373814280dce0d16037381c880dce072a037381cc80dce13420373808a80dce0e4e037381cd80dce072e037380be80dce1852037382c580dce0f42037381f680dce14560373853e80dce0fca037381b9812be070204af81bf809ba06e7028301b9c28cc06e70bf501b9c0b9c06e70c1901b9c096c06e7049f01b9c0e9c06e703af01b9c303c06e703730257c2a1c0751) (ReplayFast.packedGroup 3 0x285806980a1601a2028583ba80a1604320285801b80a16018e028581d380a1606de028580fb80a1602fa0285822480a16150e0285810a80a1607520285823a80a160a360285848d80a16091e0285828480a16022e06c480fbc0f4403ef071900fbc1c7c03ef039100fbc07fc03ef08af00fbc057c03ef067d00fbc1fd409f100eb857c803ae146600eb8393803ae073600eb81cb803ae072600eb812d803ae056a00eb815b803ae057600eb815c803ae0cf600eb828781e52000302830000c30640003025d0000c303c00030af90000c0a14000300010075c08bc01d7008d0075c024c01d704110075c0ea401d701c50075c03ac03ef03b100fbc24f403ef033500fbc07dc057f01e9015fc0ebc057f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x285800080a1613420285809c80a16022a0285805780a1601520285814180a1615f20285839380a1607360285812e80a1604b60285817580a16073a0285855f80a160c920285835880a160c3e0285831f80a160c8e0285861780a160ab6028581da80a16073e0285838580a160e260285849380a16001e0285826b80a160f2e028582f280a16071e) (ReplayFast.packedGroup 1 0xa1614660285805380a1617ea0285817380a16059a028584f680a16181e0285860c80a16075e028580e180a160742))))
def a1 : List (Nat × Nat) := [(0,0x2aa050413e08002080ec06001d), (63,0x76b358197438a14107f83841bc0b7057820007e03c01d808003a019), (117,0x155438a1100278104060005), (142,0x2820b601f00e006e0320100064028007), (251,0x31b169caaa12c07e83901c20d4067832418a0ae04201c007803001700a003a011), (322,0xd6065d0a0830016e09f04001e408203e01d80c003a011), (395,0x76b35885041c80de06a03041740b7057828013e08404001e409e04502080f8060019), (599,0x3f41f20e106f03601a00b7)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1150076c02d401db00b10076c029c01db00a90076c103401db025b0076c303c01db02410076c2fd401db02cd0076c0b9c01db02170076c0bac01db021b0076c2be401db0a330076c2b1401db001b0076c164401db0b5b0076c19f401db09270076c13e401db038f0076c156401db070b0076c0b2c01db02ef0076c0bc401db054f0076c19a401db08d50076c262401db04990076c088c01db02110076c03b4050b0b510142c0bb4050b07a10553406a6181e01a9860c806a6075e01a980e1806a6074201a984d0806a6014e01a9812e806a617ea01a98166806a605ce01a98519806a60d6201a9830f806a60c7e01a98617806a6112a01a98094806a602fa01a9841c806a60cfe01a98257806a6047601a980dd806a60a6203b48094c28cc02530c190094c2fd4025302e70094c0bac02530abf0094c1c2c0253038f0094c0e740253039f0094c187c025306330094c0efc025303af0094c02d4025300a90094c2be4025307270094c0e6c0253040d0094c0b3402530c0f0094c0f44025303910094c27940253067d0094c09540253049d0094c0b3c025302d10094c0b4c025305bb0094c1af4025303c30094c0f5c025305f70094c08640253024f0094c13dc025304c90094c194c025305c70094c1bf4025305e50094c07f4074d001f80008007e1832001f84d08007e016a001f80588007e15f2001f85198007e0e4e001f81cd8007e072e001f81c98007e081a001f85fa8007e05ce001f86078007e05d6001f800f804a610de012980a9804a6025201a98345806a6072201a981ca806a6073201a9855f806a60c7e01a983ca806a60cf601a9835e806a6158a01a98131806a6043201a9838a81b620253016d0094c303c025301530094c21bc02530c190094c2684025300b50094c02c4025300a70094c103402530bf50094c0b34025302e70094c0bac02530a330094c27b40253010d0094c29bc0253055b0094c0e64025303950094c0e440253012900d4c1c2c0353038f00d4c19f4035306bd00d4c2b140353021900d4c13bc03530715036c404a6072201298053804a6015201298173804a6042e01298175804a6043601298519804a605960129849d804a612ca09048086c02a4021b0c190086c096c021b0bf50086c0b34021b02eb0086c28cc021b09270086c135c021b02130086c08640859001f80008007e1832001f84d08007e016a001f80588007e0152001f81418007e15f2001f85198007e0e4e001f81cd8007e072e001f81c98007e081a001f85fa8007e059a001f81738007e181e001f81758007e075e001f80e18007e003e010d8345804360722010d81ca804360732010d81ce80436157e010d830f804360c7e010d831980436073e010d83ca80436077e010d833d80436059e010d8169804360b76010d8369804360d7a010d85628043604c6010d81eb8043604aa010d824e804360432010d80be80436062a010d8273804360786010d83f180436074e010d84058043603520452800fc303c003f0c19000fc0ebc003f01c3000fc0004003f09a1000fc02d4003f00af000fc029c003f00a9000fc1034003f025d000fc096c003f0bf5000fc0b34003f02e7000fc085c003f02eb000fc086c003f0af9000fc28cc003f09ed000fc0a14003f0399000fc0e54003f0391000fc2794003f001f0086c0e04021b037f0086c0674021b0a070086c1c4c021b09270086c135c021b001b0086c0864021b00810086c13bc021b0c330086c26d409f1001f85198007e17ea001f81668007e0152001f81758007e0002001f860c8007e081a001f805a8007e072a001f81c88007e13ca001f824e8007e04aa001f85558007e102a001f80538007e05ce001f84f68007e181e001f81d78007e0386001f80528007e1342001f80758007e025e001f80918007e0506001f800f8043609de010d80be80436021a0129815a804a604720129809480ade075202b7854380ade107602b781d380ade04a202b782f280ade0baa02b782da80ade0a1205588094c3064025309a10094c096c025301150094c28cc025302eb0094c2fd4025302e70094c0004025300a50094c03ac025303af0094c303c025301c30094c029c025302cd0094c27b4025303910094c1034025300b50094c2794025302550094c02a40253049d0094c05f40253010d0094c0ad4025302390094c1e8402530b690094c23fc02530aab0094c1d24025300af0094c0974025302170094c086c0253010b0094c04a4056f0a51015bc17e4056f0487015bc23ac056f04f7015bc040c056f0523015bc2d0c056f0157015bc0f84056f07f5027c408e615560239840a808e611fe02398054808e60e9202398053808e6059a02398553808e60776023984f1808e60c960239852a808e60ab2023982a6808e609ae023983cb808e6047202b7810c80ade047a02b7840180ade08a602b780d481f8a056b0c19015ac2684056b025d015ac2fd4056b0217015ac2be4056b0a33015ac2d8c056b0b61015ac13e4056b09ef015ac00340a1d010d80a180436181e010d80e1804360002010d860c804361342010d808a80436015e010d805380436014a010d80548043604ba010d812d8043617ea010d81668043605ce010d810b8043605d6010d810d8043615f2010d851980436032e010d80ca80436140e010d849380436001e010d826b804360f2e010d8069804360a1e010d810c804360102010d80638043613de010d861980436136a010d81b78043616c209bc800fc0004003f0391000fc2aac003f0815000fc0bac003f0c19000fc1034003f00b5000fc2794003f0a33000fc029c003f0bf5000fc0b9c003f02cd000fc27b4003f09a1000fc0454003f00b1000fc0294003f00a9000fc096c003f0217000fc086c003f0af9000fc2b14003f001b000fc2d6c003f067d000fc249c003f04f9000fc0e3c003f0559000fc1c2c003f02cb000fc19a4003f08d5000fc1524003f0523000fc2624003f0223000fc0c44003f0211000fc007c021b0b510086c1b34021b010d015ac0fac090d) (ReplayFast.packedGroup 4 0xed8141803b6003e00ed81d8803b6000200ed860c803b6134200ed805a803b6016200ed8054803b615f200ed8519803b60e4e00ed81cd803b6072e00ed81c9803b6081a00ed812e803b617ea00ed8166803b605ce00ed8607803b605d600ed81d7803b6038600ed8076806a60d1601a981c8806a6072a01a981cc806a6073a01a9855f806a60d6201a9830f806a60c7e01a98319806a6073e01a983ca806a6112a01a981df806a60cf601a982dd806a60da601a9835e806a6158a01a98131806a604aa01a9824e806a6043201a980be806a6078601a98264806a6103601a98329806a6075201a980dd806a6024a01a9825780e9a01db0c0f0076c306401db03af0076c070c01db02830076c007c01db03b10076c104c01db00a50076c268401db00010076c03ac01db01150076c02d401db00a70076c02a401db040d0076c2fd401db02cd0076c0b9c01db02eb0076c28cc01db07490076c06a401db03990076c0e5401db03910076c2aac01db08ff0076c279401db08150076c095401db049d0076c03b4047304ef011cc05f4047302b5011cc206c04730b69011cc0ea40473067f011cc042c047309e7011cc2a9c047303bb011cc08e4050b064b0142c2954050b054d0142c03a40a61010b80fe8042e066a010b82b88042e02160285812480a16090e0285821380a16048a028583178202a01db03910076c306401db00a50076c268401db00010076c03ac01db))
def a2 : List (Nat × Nat) := [(15,0x1ac02820b704f82000f204101f00ec06001d), (118,0x1ac02820c005b827c10004101f00ec06001d), (133,0x5c01fa0fa07c838417c0b704001fc0e205002780d8060011), (134,0x5041bc0be050027c09a04101d80c003a011), (148,0xed66b032e95542820f906002b808203e01d80b803a011), (346,0x2fc04401e20cf05b82bc13e04101d80c003a011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b0015c29340057002b04814047e1466011f80538047e17ea011f81738047e059a011f84f68047e0152011f83a48047e181e011f860c8047e075e011f80e18047e003e011f80528047e1342011f80008047e01d6011f80918047e016a011f80598047e0506011f82068047e04b6011f810b8047e05d6011f85558047e11fe011f84f28047e04aa011f824e8047e0216011f80408047e0732011f82788047e05b2011f808f8079e09de01e7808d8079e075201e780c18079e03ca01e782288079e04a201e782f18079e00e601e782718079e05a203f6808dc1d940237011b00f3c0b4403cf072302f14047e1466011f81758047e17ea011f81738047e1832011f812d8047e16ce011f816c8047e0152011f83a48047e016a011f80598047e0162011f80538047e059a011f810b8047e0436011f85628047e0e46011f84688047e00ea011f80388047e12ca011f823a8047e149a011f80238047e023e01e784318079e07ae01e780288079e061605ee8040c0bac010300010040c30640103040d0040c02d4010309e50040c0e84010303af0040c2684010301150040c02bc010300a90040c0a0c01030af90040c28cc010307270040c0e6c0103025d0040c096c01030bf50040c0b34010302e70040c303c0103039d0040c2afc010306b10040c187c0103063f0040c191c01030c2f0040c156c010303b50040c0e7c0103070b0040c249c0103000f0040c135c010307970040c17940103038f0040c034c010307750040c020403cf00c700f3c0e9c03cf09b500f3c0dbc03cf04f900f3c2a9c03cf01f700f3c056403cf01ff04574042e1466010b80538042e17ea010b81738042e059a010b84f68042e0152010b83a48042e15f2010b860c8042e0e4e010b81cd8042e05d6010b81ca8042e07a6010b86118042e0732010b83bf8042e0b76010b855f8042e0c6603dc800fc0004003f0c19000fc2684003f0283000fc0974003f025b000fc303c003f02eb000fc104c003f001f0085c222c021703910085c0e54021703990085c042c03cf086f00f3c054c03cf025f00f3c05b403cf023900f3c0ec403cf0be700f3c24f403cf020500f3c2dc403cf025700f3c269c03cf08bd00f3c1ca403cf01e70460408e6181e02398085808e610de023980b6808e615f202398519808e6183202398393808e60736023981cb808e6072602398000808e6003e02398434808e602a602398086808e613420239812d808e604ba0239812f808e60cea02398445808e60722023981ca808e607320239808a808e6016202398053808e6014a02398141808e6081a023985fa808e6059a02398173808e605d6023984f6808e614de02398122808e6062e0239811c80a1607a2028585a48162a048b03810122c0dfc140d02398103808e602da023980a9808e610de0239833a808e613420239812e808e604b60239856b808e616e202398455808e6117203488085c00040217001f0085c222c021703910085c0e54021703990085c2be402170a330085c3064021707270085c0e6c021703970085c0e4c021708690085c104c021709a10085c0294021702830085c096c02170c0f0085c2fd4021702eb0085c0ebc021702850085c0ec4021702390085c0f440217017d0085c098c0217058b0085c1f240217010b0122c0794048b01e902cc4042e022a010b81fe8042e0b0a010b83d08042e07da010b82438042e048a010b819a8042e0272010b81d48042e16e2010b83528042e021602b780fe80ade08aa02b7812a80ade04a20388811cc2be404730a33011cc306404730727011cc0e6c04730397011cc0e4c04730001011cc007c04730869011cc2684047300a5011cc2fd404730591011c40a161832028581d780a1600020285800f80a161116028581c880a16072a028581cc80a1615f20285851980a160e4e028581cd80a16072e028581c980a1610d2028582c280a1607fa028584d080a16022a0285805380a16014a0285812e80a1604b6028585fa80a16059a0285817380a1605d6028584f680a160472028581e880a1604c6028582c580a160f92028583d080a1607da028582fc80a1610be028581e680a16079e028580ab82d0a04c709a10131c097404c70b630131c2d8404c703cf0131c0f3404c7000d0131c000c0a1d0239857c808e614660239860c808e60e4e023981cd808e6072e023981c9808e600020239800f808e610d2023984d0808e604b6023985fa808e6059a0239800d808e6124e0239811c8098e0702026381bf8281a04730c19011cc000404730bf5011cc0b340473025b011cc2be404730a33011cc1c9c0473039b011cc0e5c04730393011cc007c04730869011cc26840473001b011cc249c047300ed011cc02c404730115011cc02940473088b011cc0e4404730395011cc0e6404730b49011cc162c047303af011cc303c04730817011cc0444047301f9011cc06040e210111860c80446075e011186078044614660111805880446022a0111857c804460e4e011181cd80446072e011181c98044600020111843480446134201118052804461116011181c880446072a011181cc804461692011182c580446036a011185ad80446079e011185fa80446059a0111812d80446003601118493804460152011183a4804460cda011182c080446015a011181418044605ce01118175804460752011185b88044602220239839a808e603fe023980ed808e6092a02398028808e6098a023981ff808e6147e02398122808e60d8e02398001808e60de6023982d08124a01db025d0076c096c01db01970076c0654140d001f860c8007e0826001f80008007e1342001f805a8007e0506001f82068007e04ba001f812d8007e181e001f81758007e003e00ed81d8803b601da0239833a808e610de023980a9808e604be0239849e808e6040a023980b6808e6179e023981d4808e60352023981cc808e6072a023981c8808e613ca02398092808e6074e02398394808e61522023984d3808e603ce08c080d4c0974035306b100d4c18fc11f1) (ReplayFast.packedGroup 3 0x11183938044607360111800f8044607a6011181d78044613420111808a8044601620111805280446072e0111812e8044604b6011185fa80446059a011186078044607a2011185a4804460036011185ad804460b160111849380446079e0111853780446048a0111840b804460222011f85568047e02be011f82bd8047e079a011f83ce8047e000606f88015c28cc005700a70015c2fd4005702e70015c0b34005709ed0015c02a4005707490015c007c00570c190015c0294005709a10015c0004005700eb0015c048c00570af90015c1c9c0057039b0015c0bac0057011f0015c0e44005703950015c0f4c00570c230015c0e64005705bb0015c18cc0057055b0015c003c005704d70015c143c0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15b80578056e072e015b82068056e04b6015b81738056e05d6015b80f18056e16de015b80fc8056e0866015b80ac8056e02b601e781288079e079e01e783748079e079a01e780398079e0daa01e7843f81052023f0139008fc048c023f07b3008fc1dc40a2d01118000804461116011181c880446072a011181cc8044615f201118519804461832) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15b800f8056e0722015b81e98056e05b2015b80548056e17ea015b83a48056e181e015b80e18056e014a015b84d08056e0002015b80758056e0246015b805a8056e0166) (ReplayFast.packedGroup 0 0x15b80c18056e15f2015b85198056e1832015b83938056e0736))))))
def a3 : List (Nat × Nat) := [(15,0x14105b827c10004101f00ec06001d), (21,0x358050418009f04001e408203e01d80c003a011), (64,0x1ac0cba5f82e8050418009f040012008203e01d80c003a011), (118,0x5550e28354098048), (133,0x6b02fc850416c079039016808203b00e804400c004), (136,0x6b10a0830015c09f040012008203e01d80c003a011), (141,0x5d00e284d816c09803f81e408203e01d80dc014004), (143,0xd6214104001fc0f205602780ec06e019), (173,0x5d10a083fc1e20cf057827c100079039010407c03b0180074024011), (212,0xd6065d0e284001f20f107083781a80a0), (290,0x5550e28394098048), (305,0xbf45d10e284401e20cf05b82bc13e0300100074032011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758054801d617ea00758023801d60e920075860c801d6014a007584d0801d601d60075805a801d6081a0075812d801d6059a00758173801d605d60075810d801d61466007584f2801d604aa0075824e801d600ea008181cc80206072a008182788020616ce0081802e8020604420904803ac2aac00eb088b003ac029c00eb0c19003ac2fd400eb02cd003ac0b9c00eb02eb003ac28cc00eb0abf003ac1c2c00eb038f003ac19f400eb02cf003ac0b4c00eb0301003ac0c0c00eb03d7003ac254400eb024f003ac01d40103055b0040c03a40a6100758607801d602a600758437801d60152007585fa801d6059a00758519801d60f2e007582f2801d6021a0075811e801d6074e007580c2821c2008f00b50023c02cc008f00a90023c2be4008f0a330023c3064008f07270023c0e6c008f03970023c0e4c008f040d0023c2fd4008f02cd0023c0b9c008f02eb0023c1a2c008f04110023c0e44008f03950023c0e64008f0abf0023c1e54008f067b0023c16ec008f06d30023c28dc008f049d0023c00a40f8d002b8141800ae0056004781d88011e1832004781d78011e003e004780008011e1342004780528011e15f2004785198011e0e4e004781cd8011e072e004785fa8011e05ce004786078011e05d600478023801d61116007581c8801d6072a007581e9801d6073200758039801d600ea008181e8802060b2201108039c0b6400e705850039c0ff400e701150039c02d400e700b30039c103400e7025b0039c162c00e707c90039c1e8400e703ed0039c121c00e704850039c284400e705890039c0c3400e7030f0039401d60a8a00758028801d6079a007581e7801d60006007580068143a008f02830023c00ac008f03b10023c303c008f0c190023c0ebc008f01c30023c007c008f00010023c2684008f01150023c02d4008f00a70023c0294008f00a90023c2be4008f0a330023c1c9c008f039b0023c0e5c008f025d0023c096c008f0bf50023c0b34008f02e70023c0bac008f0047003ac0e4400eb0395003ac0f4c00eb0399003ac1ac400eb061f003ac18fc00eb0647003ac30bc00eb0895003ac04a400eb0071003ac14c400eb0005003ac14ac00eb04a9003ac03a400eb07db003ac034c00eb0487003ac0f3c00eb0051003ac1b3400eb07c7003ac127400eb00370272401c6074200718166801c60ab6007181da801c60f2e007182f2801c603760071811e801c6074e007180fe8117a008f00a90023c2fd4008f07490023c0a0c008f002b0023c0ec4008f0c190023c0ebc008f001f0023c0294008f09a10023c0004008f00eb0023c02d4008f00a70023c1034008f025d0023c096c008f02cd0023c0b9c008f0c0f0023c0bac008f0a330023c2aac008f08ff0023c2794008f049d0023c0204008f03990023c0e54008f04f10023c2d9c008f04f90023c011c00e300b70038c164400e305310038c268c00e3052b0038c038400e304ef0038c03a400e300d30038c014400e3099f04184011e0506004780158011e07620047810d8011e17ea0047860c8011e014a004784d08011e0002004780758011e0152004783a48011e0732004781ca8011e003e004782788011e00ba0047819d8011e1466004781758011e05ce0047812d8011e16ce0047827c8011e05b2004781668011e081a0047805a8011e13ca0047824e8011e1556004780598011e042e00478023801c600e200758165801d6005200758391801d6059e0075817f801d607ae0075817b801d60bda007582f28159a00e302e70038c17ac00e300750038c083400e3021f04fe40176015a005d80538017605ce005d810b8017615f2005d85198017613fe005d84c48017605a207228028c1ce400a301b50028c078c00a301590028c131400a304df0028c075c1055004781cc8011e072a004785198011e05d60047800f8011e1832004784d08011e17ea004781738011e04b6004782788011e16ce0047827c8011e05b2004780008011e1556004780548011e0e92004781418011e0056004781d88011e075e004780528011e01d60047808a8011e016a004780598011e0162004780538011e081a004786078011e0482004781668011e042e004782778011e158a0047800d8011e0cfa004783918011e124e004781c78011e12ea004784688011e00ea004780388011e08ea004785268011e0ab2004783858011e0676004780238014605f200518431801460a46005185aa801460932005180288017600ba015b83668056e0c2203de8040c28cc01030bf50040c0b34010300a90040c0bac010300010040c30640103040d0040c02d4010309e50040c1274010302550040c2aac010303af0040c007c010309a10040c029401030af90040c1c9c0103039b0040c0b9c01030c0f0040c0e7401030abf0040c187c010306330040c0e7c0103070b0040c0efc0103038f0040c19f4010302d10040c0c04010303030040c16ec010306bd0040c2544010303c30040c0864010304c90040c26dc0103008100adc0f4c02b7002903e7400ae003e002b8000800ae016a002b8054800ae15f2002b8519800ae1832002b8393800ae0736002b81cb800ae0726002b8206800ae17ea002b8166800ae05ce002b8175800ae0056015b83458056e10d2015b82088056e0722015b83bf8056e072a015b81cc8056e157e015b83ca8056e182e015b833d8056e0602015b81818056e0da6015b824e8254200570c190015c0ebc0057001f0015c0294005709a10015c0004005700eb0015c0454005700b50015c029c005700a90015c0a0c00570af90015c28cc005707270015c0e6c0057040d0015c096c00570bf50015c0b34005702e70015c0bac005707490015c27b40057002b00adc0ff402b7058100adc160c02b7058500adc19b402b7088b00adc0e4402b7039500adc0f4c02b7039900adc0b6402b704a100adc1dfc02b703db00adc044402b7011f00adc0ea402b7015b00f3c162c03cf07c900f3c1e8403cf049f00f3c0fb403cf085f00f3c121403cf0a2b00f3c28440935) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11181cd8044607a6011180408044600e60111816c80446181e011180a98044610de0111833a804460246011180598044601620111812d80446059a011183bf80446023e011181d48044602ea011180868044614de011181228044615ba0111858b8044607a2011185c4804460f16011182c782d7a010302830040c00040103001f0040c011c0103002b0040c01d4010303910040c0e54010303990040c3064010309a10040c096c0103025d0040c097c01030c0f0040c054c0103086f0040c029c01030af90040c28cc010307270040c0e6c0103040d0040c2fd4010302cd0040c0b9c0103021b0040c1ac40103063f0040c30bc010303d10040c05c401030bf10040c043401030be70040c27b40ab5) (ReplayFast.packedGroup 2 0x2f6015200bd860c802f604ba00bd812d802f617ea00bd8166802f605d600bd8519802f6017a0185852d8135a02b7025d00adc29bc02b70245047c4044605d6011185fa8044605ce0111860c8044613420111800f80446000201118023804460506011180158044600ea011181c880446072a011181cc8044615f201118519804460e4e))))
def a4 : List (Nat × Nat) := [(21,0x2820c004f820008203e01d80c003a011), (35,0x2aa850416c04101f00ec03a010), (40,0x3e41e20e106782bc15a011), (46,0x2fc17402820a804e010406e03000c8044014004), (56,0x1dacd6065d0e284701f20e106f034009003b0100074032011), (57,0x1ac4cba1c50a083c016c08002780f807803b01c00dc060011), (58,0x3b59740aaa14106082d813e04101f00ec06001d), (64,0x6b00a0827c10004101f00ec06001d), (94,0xa082d80e404d02080f80760370110074014004), (136,0x28209f04001e409004101f00ec06001d), (173,0x155438a10007c83c41c20de06a0280098048)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5630041c11cc010700c70041c1a04010700810041c02d4010700ad0041c2be401070c190041c1c9c0107039b0041c0e5c0107040d0041c096c010702eb0041c1274010700370041c1ee4010705ad0041c020c021302c10084c2424021302db02fe403a6072a00e981cc803a6073a00e98052803a615f200e98519803a6183200e98393803a6073600e9812e803a617ea00e98166803a6181e00e98175803a6161600e9830f803a60d6200e9831f803a6132e00e981e2803a6103200e9844a803a6108e03d08063c00c4018f002103ae4020600020081808a80206014e008180528020605060081860c8020604b6008185fa80206059a0081817380206042e008186078020604360081857c802061466008181d680206075e0081821a80206003e008180408031e06d200c782f48031e13da00c782958031e01c200c782548031e141600c781d88031e01a600c782438031e106600c7810181d0201030a330040c30640103025b0040c2be4010307270040c0e6c010303970040c0e4c010303ad0040c0004010300a90040c02ac010302830040c007c01030b310040c0294010300eb0040c086c01030bf50040c085c010304350040c0ebc010301150040c02bc010300a70040c0974010302cd0040c0b9c01030c0f0040c0bac010300810063c0e44018f03950063c0e64018f0abf0063c156c018f06470063c30bc018f061f0063c1ac4018f063f0063c1c2c018f09270063c1b9c018f000f0063c135c018f07970063c1794018f03d10063c2064018f08950063c0e3c018f099b0063c034c018f07750063c00dc018f00c70074c2a4401d306790074c1cfc01d3036f0074c12f401d303050074c09f401d3027b0074c055c01d30b810085402061832008181d68020617ea008181668020605ce0081810d80206146600818471802060d02008182ad82ed2003f021b000fc2be4003f0bf5000fc085c003f0435000fc3064003f03af000fc0eb4003f00a9000fc1d24003f012f000fc0294003f025b000fc303c003f02eb000fc28cc003f0551000fc1594003f09c1000fc2fdc003f0b1b000fc28b4003f023b000fc08d4003f00e5000fc2064003f043f000fc140c003f043d000fc157c003f023d000fc1ce4003f01f9000fc1cac0751000181418000615f20001851980006183200018393800060736000181cb80006072600018607800060002001f800f80206011a00818049802060752008180e280206010200e98345803a610d200e98208803a6005603908040c303c010302830040c007c010300930040c0ea4010301c50040c02340103022f0040c000401030c190040c2684010300a70040c02940103040d0040c2fd4010302cd0040c0b9c01030a330040c020401d303af0074c19d401d301530074c30e401d3010d0074c02dc01d304a70074c14ac01d302150074c084c085d00b78117802de15f200b78519802de0e4e00b782ad802de14de00b78122802de111600b78601802de14da03908040c0a0c0103001f0040c024c010303a90040c02340103022f0040c0004010300a70040c02a401030af90040c28cc01030c190040c1c9c0103039b0040c103401030bf50040c0b34010302e70040c303c01030081005bc29cc016f03d3005bc0e44016f088b005bc187c016f06b1005bc01d4016f0839005bc27b40761008186078020605060081800f802060126008181d480206038a0081804780206045e00818000802061832008184d080206022a008180528020601520081857c80206146600818393802060736008181cb80206081a0081812d8020617ea008181668020605ce00818040802de07fa00b782c2802de111600b781c8802de072a00b78536802de073200b780a1802de04c600b780f2802de0b1600b783e4802de020600b783d0802de07da00b781d3802de133e00b78242802de0bca00b78306802de020a00b78537802de048a08568040c303c010302830040c007c010300930040c0ea4010301c50040c0234010300010040c0874010300a70040c02a401030c190040c09740103025b0040c2fd4010302cd0040c0b9c01030a330040c00ac010303910040c2aac010308ff0040c0204016f00b70074c14c401d309ed0074c268c01d304a70074c08ec01d300e90084c0ec402130ad30084c142c021304cd01d34020605060081800f80206181e00818049802060752008180e2802060056008181c8802060152008185fa802060e920081811780206183200818052802061342008180008020601d60081820680206059a008181738020605d6008185198020600ea0081853580206056a008180f28020616d20081808180206074e008182f28020601da008181228020601020109841c80ec2020701f505994020611fe0081855580206025e0081808a8020604b600818076802060ab20081812280206150e0081855380206074e008183d080206062a0081826a8020600fe0081841780206059e0081816980f5a00ff0103003fc0424090d0075830f801d60d62007582ad801d6150e007582f280e9a005700930015c0ea400570c190015c103400570af90015c28cc005707270015c303c00570bf50015c0bac005703950015c29b40057007f01cc4007e1832001f80528007e1342001f80008007e01d6001f805a8007e014e001f80548007e0506001f857c8007e1466001f83938007e0736001f812e8007e04b6001f85fa8007e059a001f81758007e003e002b8023800ae0e92002b8015801d600ea008181c88020607a600818040804460b0601118336804460222015b805b8056e0fda015b852d8056e093a04e48088c3064022300a50088c2684022300010088c03ac0223001f0088c02a402230bf50088c011c022307490088c2be402230a330088c1c9c0223039b0088c0a0c0223002b0088c01d4022303910088c0f4c022300810088c160c0223066d0088c02f402230c0f0088c0bac022302e70088c0e54022303990088c01cc022302070088c054c0223086f0088c19d40223011100adc056c0761) (ReplayFast.packedGroup 4 0x84c020c021300810084c0004021300b50084c02bc021300ab0084c029c021300a50084c02a402130af90084c28cc02130c190084c1c9c0213039b0084c0e5c021303930084c09740213025b0084c2fd4021302cd0084c0b9c02130c0f0084c0bac021301090085c0e44021703950085c0e6402170abf0085c1c2c0217038f0085c0314021700ed0085c29bc021702450085c156c021705830085c2cc4021706790085c2cf4021700310085c133c021708190085c2254021705ad0085c08f40217036b0085c24240217023b0085c000c08ed00c5857c80316146600c5860c803160e4e00c581cd80316072e00c581c98031604b600c585fa80316059a00c58175803160dce00c58007803160f2e00c5833c80316018a010b83fa8042e0ea609088084c306402130bf50084c0b340213021b0084c28cc0213088b0084c238c021306810084c156c02130bff0084c0e640729008380548020e17ea008383a48020e0002008380538020e014a0083857c8020e14660083860c8020e0e4e008381cd8020e072e008381c98020e04b6008381668020e05ce008384748020e0ac6008382398020e08ee0083817d8020e05e6008380638020e0d020083833c8020e0722008381c78020e072a008381cc8020e01060109828b804261616010984d5803a2010700010041c2fd4010700a90041c0b9c010700a70041c0b3401070a330041c1d240107))
def a5 : List (Nat × Nat) := [(0,0x50413e08002080ec06001d), (15,0x1dacaa8141060027808203e01d80c003a011), (21,0x1dacd605f90a0837816e08002080fc07601d), (58,0xed66b032e87142380ff070833c17c0480100074028011), (63,0xb802000f2071033814009e030), (64,0x141060020008203e01d80c003a011), (65,0x5540a0820008203e01d80c003a011), (91,0x32e955438a0ff06a030417409f026012008203f), (98,0x5d12d384b0238110060827809a04101d80c003a011), (99,0x2aa047007601f00e806402e011), (116,0x1ac0bf257e2aa050409004101d80c003a011), (129,0xe283fc1fa0ee070837817c0b7), (132,0x141040012008203e01d80c003a011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b806f8042e0a7a010b81d88042e006e010b831581bea016f00b7058e404160b020105857c80416146601058393804160736010581cb804160726010582c1804160cf2010581c7804160e16010584b0804160b0a010581fe804160d02010582e48041604ba01058121804160702010581bf804161722010584bd80416050201058502804160b16010581e7804160a7a010581f6825b2016f025d005bc096c016f0199005bc28b4016f0821005bc1794016f0b3301d34012e05d6004b86078012e17ea004b81738012e1832004b82068012e0506004b85198012e0002004b80518012e0126004b81d48012e0102004b86138012e0b02004b857c8012e0e4e004b81cd8012e072e004b81c98012e0122004b82c18012e0cf2004b81c78012e0e16004b82e48012e0e92004b82b18012e013a004b84ae8012e065e004b83f38012e12c2004b83408012e114e004b80478012e045e004b81668012e0dd6004b84658012e0762004b81d38012e171a004b82f28012e099a004b82c58012e161e004b83158012e171e004b80f28012e0e12004b823b8012e044a004b80068012e020a004b83a58012e005a004b8025802de00ae00b784d7802de15fa076a8040c0a0c01030bf50040c0b9c010302eb0040c28cc010300010040c028c010300930040c0ea40103008d0040c027401030c190040c103401030c0f0040c2be401030081005bc0e44016f068b005bc303c016f0c19005bc1034016f0bf5005bc0b9c016f02eb005bc28cc016f0001005bc028c016f009d005bc0234016f0283005bc024c016f03a9005bc0204016f0391005bc19d4016f086f005bc054c016f0c39005bc096c016f025d005bc2684016f025f005bc07ec016f008f005bc08bc016f0af9005bc1c9c016f039b005bc0b34016f010b005bc222c016f06b1005bc191c016f0c25005bc2e5c016f0ad7005bc2c74016f024b005bc1c64016f0be7005bc0444016f00b70086c04340227000f0089c25bc0227003b0089c1d4c1209011184f680446022607e48086c303c021b0c190086c1034021b008d0086c0204021b03910086c222c021b03a10086c19d4021b086f0086c054c021b0c390086c07ec021b025d0086c2fd4021b0a330086c02dc021b03b50086c1e5c021b023d03264042e181e010b860c8042e081a010b80468042e0126010b81d48042e0102010b80a98042e10de010b84d08042e03f6010b81178042e04b6010b85fa8042e05ce010b810d8042e1466010b8085804360076010d801e80436161a010d860e80436046a010d811d810f202170c0f0085c30640217040d0085c0234021700930085c0ea4021700810085c0e44021706750085c21bc021701530085c30e4021709a10085c08bc0217025b0085c2fd4021702e70085c085c0217021b0085c28cc021707490085c158c0217010b0086c18f4021b09610086c2b74021b07150086c1f24021b09930086c00b41619010b85fa8042e0e92010b82b18042e045e010b86078042e10de010b80a98042e1832010b82068042e0cea010b80468042e1872010b80158042e0126010b81d48042e0102010b812d8042e04ba010b84d08042e04be010b81668042e05ce010b81758042e0436010b857c8042e1466010b849e8042e0762010b80748042e08ee010b80168042e17ee010b82878042e046a010b83e48042e001a010b856b8042e09f2010b85c88042e02c2086c8074c0b3401d3023b0074c18ac01d3041f0074c00dc01d3023d02384020602a600818437802060cea008180fd8020615f200818519802060e4e008181cd8020604ba008185368020607a6008184b08020616960081858e80206127a0081856e802060e2a09728015c3064005709a10015c190c0057053d061b4000605060001857c8000614660001860c800060e4e000181cd80006072e000181c980006081a000185fa8000605ce000186078000605d600018000800ae0102002b8048800ae114e002b84ae800ae0126002b8340800ae157e002b81d4800ae0722002b8074800ae0e16002b81c7800ae0cf2002b82c1800ae0056010b830f8209a01d30af90074c28cc01d30c190074c1c9c01d3039b0074c0e5c01d303930074c172401d300a50074c03a40217056504d5403a617ea00e98173803a6014e00e98166803a6146600e98054803a615f200e9860c803a60e4e00e981cd803a6072e00e981c9803a60b9200e983a4803a60ac600e98239803a608ee00e9817d803a604b600e98179803a6047600e98474803a60cf200e981c7803a60d0200e981c8803a6014a00e98607803a605d600e980748042e0a2e010b801b8042e099a010b82d48042e08e2010b82698042e074e010b85168042e047a010b83688042e03ea010b84138042e046a045e8040c0004010301230040c02d4010300b10040c029c010300a90040c0a0c01030af90040c28cc01030c190040c1c9c0103039b0040c0e5c010303930040c10340103025b0040c2fd4010302cd0040c0b9c010302170040c303c010302eb0040c02040217068b0085c1724021703910085c00c4021706bb0085c1b9c021703950085c0e1c021706bd0085c0e640217067b0085c0e7402170abf0085c0e7c021707950085c042c021b06490086c156c021b0c050086c28d4021b0abb0086c21ac021b0a990086c2fac021b00210086c0fd4021b0a530086c30d4021b03830086c0c4c021b02dd0086c0954021b08150086c1e3c021b0b4f0086c0ec4021b03d10086c05fc1035010b80548042e0062010b81c38042e0836010b81668042e099e010b835d8042e0156010b80538042e1632010b80848042e058e010b84cd8042e081e03ee8084c120c021304890084c008c021302fd028b4020e04ba0083812d8020e032e008380ca809ba010300010040c029c010300a50040c0a0c01030c190040c09740103025b0040c2fd4010302cd0040c0b9c01030c0f0040c28cc010300810041c020c021301090085c0da4021709ab0085c17a4021709ed0085c097c02170a0b0085c252c0761) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b80488012e0b06004b833c8012e071e004b83858012e0b92004b81668012e009600b7805b804360aca010d8016827b20217032f0085c24f4021701e90406402de009600b78175802de181e00b785fa802de05ce00b7860c802de081a00b78141802de146600b78000802de014600b78049802de075200b78040802de184e00b782c0802de15f200b78393802de073600b781cb802de072600b78048802de0b0600b7833c802de071e00b78385802de0b9200b783a4802de0ac600b784ae802de114e00b783f3802de013a00b780fd802de045e00b7812e802de04b600b78166802de043600b78082802de016e010b84138042e032e010b80ca8042e069e010b85168042e140a010b85758042e09ae) (ReplayFast.packedGroup 2 0x12e0506004b86078012e05d6004b85198012e17ea004b81738012e0002004b804e8012e0146004b80468012e0126004b81d48012e15f2004b860c8012e0e4e004b82068012e0102004b84ae8012e0216004b81d88012e184e004b82c08012e0736004b81cb8012e0726))))
def a6 : List (Nat × Nat) := [(0,0x28208002080ec06001d), (21,0x3581974aa80de05f028013e04101d80c003a011), (37,0x23808002080ec06001d), (64,0x13e08002080ec06001d), (65,0x38a0d50480130090010), (116,0x6b108e03fc1c20c104f81e40b203c01d808003a019), (130,0x358997438a0e506082bc13c09c04001f809e04802080fc06001e), (132,0xd6211e02e815007c02000f806803200e), (133,0x1fe0f9070830416e036), (136,0x4001e40e206e02781240700300100064028011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718040801c6014e00718607801c6038600718036801c600d200718033801c604520071857c801c60e4e007181cd801c6072e0071812e801c6059a007181ce801c6073e0071805b801c6013a0071830f801c60d620071831f801c600e20113844a8044e0462011384f68044e0ca6011381d88044e0252011384038044e021a011385538044e16ee0113850c8044e109603ce8086c080c1049009d805a802760166009d80368027600ce009d8450802760452009d857c802761466009d8393802760736009d82068027604b6009d8445802760b16009d81c880276160e009d81e88027607a6009d85b88027603c60b6e8038c0e7400e3039f0038c0bac00e30bf50038c0b9c00e30a330038c027c00e300a90038c306400e303af0038c000400e3006d0038c2be400e307270038c0e6c00e3025d0038c303c00e302410038c0b3400e3061f0038c1ac400e3063f0038c18cc00e3055b0038c225400e3009d0038c179400e300710086c0e9c021b03b10086c2c9c021b07930086c2a9c021b03d301c8402de183200b781d7802de010200b78053802de015200b78036802de00d200b78033802de045200b7857c802de146600b78393802de073600b785fa802de059a00b78173802de020a00b78358802de0c7e00b7805b8043614c6010d84f680436025203b08082c0e5c020b088b0082c162c020b03910082c0f3c020b0b6301e8402de00da00b78033802de045200b7857c802de146600b7860c802de0e4e00b781cd802de17ea00b78166802de181e00b78358802de0c7e00b782ad802de14c600b782f2802de0e3200b7858380e9a009700010025c3064009703af0025c0bac00970bf50025c0b9c00970a330025c027c009700810025c04e4009700a70025c02a40097006d0025c2284009702290025c097400970c0f0025c2be4009700b70025c0e64009703950025c1cc40097004b0082c1ccc020b07ab0082c050c020b06cd0082c299c020b0b430082c2c1c020b00510082c0ea4020b04f10082c0e9c020b03b10082c04940db500b78000802de015200b7860c802de04b600b78519802de014e00b785fa802de059a00b78173802de0e9200b782b1802de08ee00b78179802de08e600b7817d802de020a00b78607802de038600b78114802de15f200b78393802de073600b7812e802de013a00b78118802de06d200b7805d802de017200b784f6802de07ea00b781d8802de004a00b7830f802de0d6200b7831f802de0ca600b7805b80436112a010d838980436076e010d81e9804360e66010d842781eaa020b006d0082c3064020b0bf50082c0b34020b0c0f0082c28cc020b058b0082c145c020b0b070082c1334074d00b781ce802de073e00b785fa802de05ce00b78053802de059a00b78519802de015200b783a4802de0ac600b78239802de042a00b7860c802de04b600b7823b802de05e600b7811d802de181e00b780e1802de000200b78036802de114200b78114802de15f200b78393802de073600b7812e802de0c3e00b78358802de0c7e00b781df802de112a00b78389802de14c600b781db802de095e00b783dd802de138e00b785ae82d5a013b006d004ec3064013b0bf5004ec0b34013b0c0f004ec28cc013b0c3f004ec1b34013b0b07004ec0e9c013b05e5004ec1334013b051702ad4020617ea00818054802060e920081805a802060166008180538020600da008180358020600d2008180338020618320081820680206059a008181738020605d60081857c80206146600818040802761652009d804e802de073200b781ca802de0e6200b781c8802de0e6600b78444802de15fe00b78555802de11fe00b784f2802de16c600b78325802de14aa00b78409802de093a00b78278802de0e1600b782a6802de071e00b78014802de146e067c804ec147c013b03fd004ec0ac4013b0af9004ec28cc013b0c19004ec1c9c013b039b004ec0e5c013b039d004ec190c013b063f004ec0e7c013b0713004ec149c013b0889004ec24fc013b0391004ec0f3c013b03cd004ec0f44013b0b63004ec2d94013b03d3004ec08c4013b00bd02ad402060a3e008181fe8020617ea008183a480206181e008180e18020600da0081860c8020604ba008181668020605ce00818175802061466008182b18020608ee008182398020604760081817d802060096008181cc80206073a0081830f802060d620081831f802060f3200818610802060f8e008181cf80206112a008181d280206006e00818266802060f5e008183ff8020608e20081858380206047a008181d9802060406045e8025c28cc00970bf50025c0b34009702e70025c1d24009705630025c11dc009704730025c0bec00970c190025c096c009702f30025c23a4009702290025c0974009702170025c0bac00970af90025c0e54009707310025c0e44009707ab0025c2d0c009704f10025c1284009707230025c1ee4009704e903104000615f20001851980006183200018393800060736000181cb800060726000182068000617ea000181668000605ce000186078000605d60001810d800060506000180008012e0146004b804e8012e0122004b80468012e0126004b81d48012e03f6004b80408012e184e004b83f38012e114e004b84ae8012e0b92004b82c08012e0b06004b833c8012e071e004b83858012e0216004b81d88012e009600b7801d802de007a00b784f6802de016e010582a880416020a010d851680436104e0b1c805bc012c016f012d005bc0484016f0283005bc303c016f02eb005bc28cc016f0bf5005bc0b9c016f0001005bc0274016f00a3005bc0234016f0093005bc0ea4016f0af9005bc3064016f0727005bc1034016f0081005bc2574016f010b005bc0ec4016f032f005bc0e6c016f07e7005bc2584016f0091005bc1a04016f0397005bc0e4c016f05c9005bc229c016f0c27005bc023c016f022f005bc0b34016f08cb005bc2e2c016f03a7005bc162c016f0315005bc2e3c016f04d5005bc1694016f0a93005bc22340fdd) (ReplayFast.packedGroup 3 0x89d0040c222c01030c010553401c615f200718449801c6072a007181cc801c6073a007181cf801c6113a0071828f801c60f5e007181fe83002009700010025c08a400970c190025c10340097025d0025c2fd4009702e70025c085c00970c0f0025c0bac00970af90025c28cc009703af0025c027c009700a90025c02cc009700b50025c1d24009700810025c012c00e30071004ec0e64013b0395004ec1cc4013b0391004ec1ccc013b07ab004ec050c013b0aff004ec2794013b0b43004ec299c013b0255004ec13c4013b03a9004ec0494013b011b004ec0e9c013b03b1004ec07f4013b07dd04eb401c6009600718000801c61832007181d7801c605d6007185fa801c605ce00718519801c6013e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d850d802761696009d81e9802760faa009d80b88027605ce009d810b802760c86009d8358802760c7e009d8323802760c66009d8600802760a7a009d81fa802760e46009d8601802760d9a009d848a802760f7a009d825080276113e009d82898027601b6009d81628035201030af90040c224c010303950040c0e640103039d0040c0e7c0103) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d81cd80276072e009d85a6802760102009d82b18027611d2009d844980276072a009d81cc80276073a009d81cf80276113a009d84508027604b6009d812e8027604be) (ReplayFast.packedGroup 0 0x9d80368027615f2009d8519802760e4e))))))
def a7 : List (Nat × Nat) := [(0,0x8002080ec06001d), (37,0x60027c10004101f00ec03a011), (56,0xed40c104f81c0082031), (64,0x1740aaa0c104f81c0082031), (78,0x1ac038a0d406082e813e09c02080f806403100c805002200a), (130,0xd626362aa871419e0b704f81c005c02c), (134,0x7c83c41dc0e4070834019a0b0)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a5006dc283401b707cd006dc0f0c01b703b9006dc069c035900c7857c8031e146600c783938031e073600c784e38031e0f7600c780338031e045200c7812e8031e05ce00c780da8031e018e00db81fe8036e0a3e00db81d48036e0fc200db80fc8036e098e00db831b81c42018f01b50063c0cac018f025d0063c0e84018f061f0063c1ac4018f063f0063c2b84018f0aad0063c272c018f08170063c1ce4018f029d0063c1944018f09ed0063c0744076900b7804b802de075e00b78114802de04ba00b78539802de14d600b78592802de160a00b785a180a2a00eb0c0f003ac306400eb0097003ac0ebc00eb01c3003ac024c00eb008d003ac08bc00eb006d003ac01ac00eb0069003ac2be400eb0a33003ac1c9c00eb039b003ac103400eb039d003ac0e7c00eb03e9003ac152c00eb0075005bc050c016f0977005bc0204016f04f1005bc0f4c016f0733005bc1eac016f0a65005bc24cc0e19008180368020604520081857c80206146600818393802060736008181cb8020604ba008185a1802060d5a008185b1802060b160b7c803ac306400eb0097003ac0ebc00eb0093003ac08bc00eb006d003ac08a400eb040d003ac097400eb0c0f003ac18f400eb00750040c0ff40103058b0040c147c010301b50040c0ea4010307e10040c07e4010304c70040c18dc12bd0075857c801d614660075860c801d60e4e007581cd801d6138e00758198801d60f7600758195801d6073a007581cf801d607d2007582a5801d617ea007583a4801d600da00758114801d6059a0075810b801d6181e00758321801d60c3e00758358801d60c7e007581fa801d6076e00758105801d60102007583d7801d60b9a0075803a802de107200b78118802de086e06728040c30640103063f0040c1ac401030af90040c28cc010307270040c0e6c010309c70040c1eec010300670040c08a40103025d0040c2fd4010302cd0040c303c01030b070040c2ab401030b5d0040c1794053d004b80008012e00da004b857c8012e1466004b860c8012e0e4e004b81cd8012e072e004b86078012e009600818040802de169a00b78449802de072a00b781cc802de073a00b781cf802de016e00c784458031e154e00c7831f82e4a016f0c19005bc1034016f0af9005bc28cc016f0727005bc0e6c016f0397005bc2504016f08a1005bc2fd4016f0217005bc224c016f02e7005bc0e54016f0399005bc2a64016f0019005bc00c4016f089d005bc2d34016f006d005bc08a4016f025d005bc303c016f009d005bc010c016f07f3005bc1224016f05ab005bc2b04016f07c7005bc08fc016f0aaf005bc1b34016f01fb005bc2bbc016f0b93005bc2c74016f02370544402760062009d810b802760436009d83a480276018e009d824180276008209f88040c012c010300010040c01b40103006b0040c01a401030c190040c2284010302290040c2be401030a330040c1c9c0103039b0040c0e5c010303930040c10340103025d0040c096c01030bf50040c0b9c01030c0f0040c0bac010303af0040c027c010300a90040c02ac010300b50040c1d2401030081004ec2cc4013b009d005bc0354016f0391005bc0f3c016f03cd005bc0e54016f0399005bc0e74016f061f005bc1ac4016f063f005bc18cc016f00b7006dc2df401b7039f006dc225401b70b6d006dc2ad408c900d58054803560d0200d5857f80356155600d5847f803560d7600d5800c82ce2016f025b005bc0e4c016f08a1005bc2cc4016f0229005bc0974016f039d005bc18cc016f039f005bc2db4016f0bab005bc0f3c016f0b8101e64027600da009d8033802761832009d84508027615f2009d8519802760e4e009d81cd8027604b6009d8175802760f8a009d82778027607a2009d838c802760d76009d81cc8027607220baa8040c2fd4010300a90040c1d24010300a70040c01b40103006b0040c01a4010302290040c2be401030a330040c3064010307270040c0e6c010303970040c0e4c0103025b0040c0b34010302e70040c085c010302eb0040c086c010308e90040c158c010304730040c031c010306810040c1f14010303910040c0f3c010303cd0040c0e54010303990040c0204013b03d3004ec1f64013b0a4f01c34020604ba008185c0802061862008182c58020606320081818e802060c8603b68025c00040097006d0025c3064009708a10025c2be400970a330025c1c9c0097039b0025c09740097025b0025c2fd4009702cd0025c0b9c00970c0f0025c0bac0097004b0040c224c0103089d0040c097c010301530040c0e54010301710040c286c010303990040c2d2c010303370040c0f4c010302d90040c01c4010300b70040c00ec0103003d0040c01e4010301210040c04b4010304a10040c0204013b03fd004ec162c013b0b87004ec248c013b0345004ec0e9c013b066f004ec0c54013b078b004ec1694013b03d5004ec145c013b030b004ec1fa40949008180368020615f20081851980206183200818393802060736008181cb80206169a00818040802761126009d844e802761142009d812d8027604ba009d812f802761436009d85a58027607a6009d816c80276072a009d81cc80276181e009d833a80276081a009d85fa80276059a009d810d802760c86009d8358802760c7e009d832380276013a00d5829e80356071600d5838a803560b3a00d5810682202016f0001005bc01b4016f004b005bc2be4016f0a33005bc3064016f0727005bc0e6c016f0397005bc2d34016f0081005bc01c4016f0893005bc2274016f08a1005bc096c016f025d005bc097c016f0a1b005bc2d2c016f03d3005bc0b64016f0337005bc0e54016f0399005bc05c4016f0c0f005bc054c016f086f005bc19d4016f040d005bc2fd4016f02cd005bc0b9c016f02eb005bc086c016f0749005bc158c016f009d005bc162c016f0b87005bc248c016f0253005bc0d14016f03a7005bc1334016f066f005bc18ac016f0517005bc11dc016f07a7005bc03d4016f012b005bc21dc15e1) (ReplayFast.packedGroup 3 0xdb81e98036e0e6600db83d58036e14ca00db849981c32018f012d0063c00f4018f0c190063c1034018f00010063c01a4018f006b0063c01b4018f004b0063c024c018f00b70063c0e74018f039f0063c0fa4018f054b0063c303c018f00970063c0ebc018f01c30063c08bc018f00670063c08a4018f0af90063c28cc018f07270063c0e6c018f025d0063c2fd4018f02cd0063c0b9c018f07bb0063c271c018f063d0063c0cc4018f00c7006dc1ebc01b7058b006dc1b3401b705bd006dc1f0401b705cd006dc0e8401b706b1006dc18fc01b70799006dc18cc01b703bf006dc225401b707e1006dc2a1c01b70839006dc1c4c01b705c3006dc0ec401b709ed006dc0c5401b7055b006dc0ed401b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39d003ac0e7c00eb00db003ac271c00eb0a6d003ac031c00eb0391003ac01d40227088b0089c2a9c022705c50089c18fc022701b5055a4036e00d200db80358036e00da00db805b8036e073a00db81cf8036e07d200db82a58036e012e00db81d78036e045e00db857c8036e146600db83938036e073600db80a18036e010200db84bb8036e09e2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3af003ac024c00eb008d003ac01b400eb006b003ac01a400eb0067003ac08a400eb0af9003ac28cc00eb0727003ac0e6c00eb040d003ac097400eb0c0f003ac02dc00eb) (ReplayFast.packedGroup 0 0xeb0c19003ac000400eb004b003ac025c00eb))))))
def a8 : List (Nat × Nat) := [(37,0x10004101f00ec03a011), (58,0x13e08002080ec03a011), (64,0xcba1c506782f816e0af04f8104062011), (78,0x2e8155023803e01d80e004001f00e806402200e), (106,0xba05550a082e813c04f02280f807803b010007402200a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358029800d6006a00b78434802de00e200b78049802de008e00b7804f802de123200b7860082c0200e30c190038c2be400e3004b0038c1a2c00e303910038c0e5400e303990038c28cc00e307270038c0e6c00e303970038c0e4c00e308690038c18fc00e306b10038c187c00e306490038c239c00e3039d0038c0e7c00e300010038c228400e302290038c097400e30bf50038c0b9c00e30c0f0038c0bac00e307bb0038c1c0400e307bf0038c219c00e306e10038c2c0400e303af0038c027c00e3032b0038c06d400e30ab50038c2b8400e301390038c011c00e303a90038c2ae400e301ff0038c080c00e309cb0038c0e9c00e303b10038c091c14510053857c8014e0d16005381c88014e072a005381cc8014e1142005385198014e0e4e005381cd8014e072e005382068014e04ba0053812d8014e00f2005380548014e0242005380968014e02660053804f8014e1232005384338014e04be0053833a8014e10de005380a98014e00e2005380b88014e01260053850d8014e0822005383e98014e04420053819b8014e121200538029802de0b1600b785c3802de124600b781a2802de074e00b7818a802de0f1600b782cb802de07aa00b7816b8162200a70af90029c28cc00a707270029c0e6c00a7068b0029c219c00a701710029c0e5c00a709190029c0e4400a703950029c0e6400a7039d0029c0e7c00a705790029c0e3c00a70c130029c228400a702290029c103400a70c010029c192400a706b10029c18fc00a706330029c172c00a706cd0029c228c00a70c030029c092c00a7007502e6400d615f200358025800d60d16003581c8800d6072a003581cc800d6183200358000800d6114200358519800d60e4e003581cd800d6072e00358206800d604ba0035812d800d617ea00358166800d605ce00358607800d605d60035801a8014e0126005382088014e0fa60053804b8014e013e0053848c8014e04be005384378014e02a6005380388014e02e20053850d8014e04420053819b8014e12120053805b8014e0b16005385c38014e1246005381a28014e074e005382668014e0cde0053828b8014e0f4e0053807a8014e10ee005382378014e00a6075e805bc28cc016f0bf5005bc2be4016f004b005bc1a2c016f02eb005bc0b9c016f0c19005bc0004016f0035005bc024c016f0097005bc027c016f0727005bc0e6c016f0397005bc2284016f025b005bc0974016f025f005bc286c016f0221005bc2424016f058d005bc05c4016f0c0f005bc054c016f086f005bc19d4016f0919005bc1034016f07d3005bc0e44016f0395005bc0e64016f039d005bc0e7c016f0579005bc0e3c016f0c13005bc085c016f0c01005bc190c016f0649005bc1ac4016f063f005bc18cc016f05cb005bc1b34016f03f5005bc2644016f0715005bc300c016f020b005bc092c016f042f005bc1734016f04b3005bc01d4016f04e7005bc04dc09550097860c8025e081a0097857c8025e1466009783938025e0fa6009782088025e0aaa009783458025e0722009781ca8025e07320097812e8025e04b6009786078025e0482009785fa8025e059a009781738025e05d6009780538025e016a0097808e8025e186a009781fa8025e0c86009781c38025e15160097815c8025e01820097805d8025e0512009783368025e006e009780148025e0a8e04768049c2be401270093004bc0ebc012f0b4b050d4024e02fa0093857c8024e0d16009381c88024e072a009381cc8024e1142009381148024e1466009383938024e0736009381cb8024e04ba0093812d8024e04be009385a18024e111e009383fd8024e16fa009385b18162a006b0af9001ac012c006b068b001ac0e44006b0395001ac0e64006b0c19001ac0004006b08a1001ac08a4006b0a33001ac1c9c006b039b001ac1034006b025d001ac096c006b0bf5001ac0b9c006b0c0f001ac0bac006b07bf001ac0f44006b0867001ac1b84006b037b001ac0ebc006b00b3001ac02d4006b01c3001ac00d4012704110049c1f4c012709990049c30d4012703f50049c0fcc012706430049c01b40b1500358607800d618320035857c800d6146600358393800d6073600358025800d60d1600358000800d610ce003581d7800d6038600358175800d617ea00358173800d60722003581e8800d606f60035809c800d6024600358053800d60f7e003581ca800d60732003581ce800d6073e003582bc800d6071e00358609800d6114200358166800d6006a009383d78024e0b160093851e8024e0b96009383668024e0f82009383248024e0d62009383198024e00ea009381d48024e0302009385438024e1072009382e18024e0e86009382668024e062a009383e38024e0a1200938251811d200eb05130309400d615f200358519800d6183200358393800d6073600358000800d60f7600358025800d60d1600358370800d6065600358433800d6075e00358175800d617ea00358173800d60722003581e8800d606f6003581ca800d6073200358450800d6045200358206800d604ba0035812d800d6181e0035801a801d607fa0075828f801d600da0075826d801d6063e00758462801d60bba007581a3801d6156603b08036c06d400db0ab50036c2dc400db01ff0036c100c15c10035860c800d615f200358519800d60e4e003581cd800d6009600358345800d6000200358433800d6075e00358607800d6036a003583dd800d60dc200358195800d60722003581ca800d6073200358114800d617ea00358175800d60c8600358358800d60c7e003584e5800d6102e00358328800d603ae003580e8800d60ca6003582ec800d6034a003581db800d6006a09868025c0004009702290025c2be400970a330025c3064009707270025c0e6c009703970025c10340097025d0025c2fd4009702170025c086c009700690025c01ac0097006d0025c012c00eb0097003ac024400eb03af003ac01d4012707e70049c2574012704350049c1a0401270bfd0049c0f3c012703cd0049c2e040b15) (ReplayFast.packedGroup 3 0x7181cf801c604520071812e801c604b600718166801c6181e00718175801c6075e0071804f801c6036a007180f1801c601560071855d801c60c6e007185608298200a70af90029c28cc00a70c190029c1c9c00a7039b0029c0e5c00a703930029c012c00a700350029c172400a700310029c1a2c00a703910029c0e5400a703990029c0e7400a7039f0029c000400a708a10029c08a400a70bf50029c0b9c00a702eb0029c1eec00a707bf0029c0f4400a708670029c01c400a7001d0029c027c00a700ab0029c2d6400a706cd05ba400d615f200358025800d60d1600358000800d614660035860c800d60e4e003581cd800d6072e003581c9800d617ea00358166800d605ce00358607800d605d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x727005bc0e6c016f0397005bc0974016f061f005bc1ac4016f063f005bc2264016f09170447401c6183200718206801c615f200718025801c60d16007181c8801c6072a007181cc801c6000200718450801c617ea0071810b801c605ce00718519801c60e4e007181cd801c6072e007181c9801c6006a007182e4801c6153200718018801c6073a) (ReplayFast.packedGroup 0 0x5bc081c016f0391005bc0e54016f0399005bc08a4016f0af9005bc28cc016f))))
def a9 : List (Nat × Nat) := [(26,0x13e08002080f807601d), (37,0x8002080ec03a011), (41,0x2b810005402080f807601d), (54,0x35885041e20e106f033c18a0b0054821010004f02280f807803b), (56,0x554078830015e08002080f807601d), (58,0x3a01c08d5e17e04001fc0dc06402a013c07c03b), (73,0x71416e0af04f8104062010), (75,0x5540a0847016c04101f00ec03a010), (91,0x6b02e887141e20e106082bc082031)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b0015c0974005700230015c097c005702590015c2be400570a330015c1c9c0057039b0015c0b34005702e70015c303c005702eb0015c1abc005706430015c187c005706b10015c191c0057002d0015c017c0057053d0015c0fd40057078d0015c15fc005704770015c0094005702c10015c08ec005700350015c0e44005706810015c22fc0057086f0015c00ac009704450025c304411ed003581e8800d607a6003582c9800d6124200358125800d602de003584138257a00570c190015c187c0057039d0015c0e7c005703e90015c152c005700010015c230c0057025b0015c09740057025f0015c096400570c0f0015c21bc005701530015c2ef40057002b001ac06a4006b0175045b4008e0aaa0023860c8008e0002002384618008e04b6002385fa8008e05ce0023810b8008e05d60023810d8008e15f2002385198008e075e002380508008e014a002380538008e016200238011800d60732003581ca800d609de003581c8800d60d16003583a4800d60be2003585fb800d60f96003584fc800d60f3a0035816081afa00470bf50011c0b9c00470a330011c0bac004700a10011c02c400470c190011c0ebc004700010011c230c004709e10011c096400470af90011c1c9c0047039b0011c0e5c004703930011c303c0047001f0011c1a2c004700970011c0e44004703d10011c2ac4004705c90011c008c006b00350025c0ff40097058b0025c2e740097051f0025c04fc009703a90025c0ec4009701810025c206c009707df03b6400d6183200358000800d611860035857c800d6181e0035812c800d613c2003581d7800d617ea00358173800d6146600358175800d6014200358058800d6003e0035804b800d60e4e003581cd800d6072e003581c9800d61562003582e4800d600460035851e800d611d20035833d800d60aaa00358321800d60c920035843a800d617c20035824a800d60b6600358240800d60b460035851f800d614a608868011c070c0047025d0011c06d4004704030011c008c006b03fd001ac147c006b03a9001ac0604006b01df001ac23240e21002383218008e0c92002383588008e17b20023840b8008e172e03a8800fc2fd4003f02e7000fc28cc003f02eb000fc0284003f00a5000fc3064003f0001000fc230c003f0b0b000fc0ff4003f051f000fc0544003d0001857c8000614660001860c800060e4e000181cd80006072e000181c980006081a000180008008e0096002383458008e072200238011800d6012200358046800d614da003582e4800d6012604108011c2be40047004b0011c1a2c004703910011c0e54004703990011c0e740047039f0011c3064004700010011c228400470a330011c1c9c0047039b0011c0e5c004703930011c103400470bf50011c0b9c004702eb0011c00d4004705c90011c00c4004700530011c010c004700870011c02a4004706bd0011c027c004708f30011c19ec004709190011c1e54004700230038c162c00e306cd0038c190c00e306330038c21ac16e9002385198008e18320023857c8008e0e4e002381cd8008e072e002381c98008e00960023801a8008e0b92002380008008e1142002380298008e0086002383458008e0722002381ca8008e0732002385fa8008e05ce002381758008e0152002384798008e081a002380188008e010e0023835e8008e0cf6002383ca8008e15820023804f8008e10ce002381bc8008e00460071810b801c6153200718607801c6016e00718103801c600e200bb8109802ee0b4e00bb834d802ee047e00bb8557802ee046e00bb83d382c7200e30af90038c269400e30a1d05684014e15f2005385198014e1832005383938014e0736005381cb8014e0726005380258014e006a005382e48014e0062005383458014e0002005384508014e081a0053812d8014e17ea005381738014e181e005381758014e0d7600538029801c600e200bb8434802ee011200bb848c802ee016e0b008044c2be401130a330044c027c0113069d0044c02d4011307950044c1af40cf500718519801c618320071812d801c615f200718393801c60736007181cb801c6072600718025801c6006a007182e4801c60d7600718029801c6006200718175801c6070e00718206801c60d16007181c8801c6072a007181cc801c6000200718450801c617ea0071810b801c605ce0071854c801c6073a007181cf801c6181e00718435801c600e200898044802ee123200bb83d7802ee0b1600bb82e5802ee0d9a00bb8324802ee0c3e00bb8358802ee16ea00bb832e802ee026a00bb8591802ee075200bb80fd802ee104e0b1c8044c30640113040d0044c2be40113004b0044c1a2c011303910044c0e54011303990044c0004011308a10044c2fd4011302170044c0b9c01130a330044c1c9c0113039b0044c0e5c011303930044c00d4011305c90044c2a64011300310044c0e740113039f0044c08a40113025b0044c0b34011302eb0044c0ebc0113009f0044c02ac01130b190044c2aec01130ac10044c1ac414c10071857c801c614660071860c801c60e4e007181cd801c6072e007181c9801c600960071801a801c60b9200718000801c6114200718018801c605d60071812d801c6070e00718435801c60d7600718029801c617ea00718166801c60dce0071820d801c6099e00718206801c60d16007181c8801c6072a007181cc801c6042e00718173801c615320071812e801c6181e007180388022604be0089810380226016e0089830e8022602120089802080226011200bb806e802ee017600c784478031e079a00c7850e8031e148200c7840f8031e14a600c781648031e112e00c781c18031e09fa00c7824e8031e0a2e00c780118031e128e00c782538031e01ae00c781da8031e046a08ba805dc05ac0177032f005dc2be40177004b005dc1a2c01770001005dc08a401770a33005dc306401770727005dc0e6c01770397005dc097401770bf5005dc0884017709a5005dc226c0177083f005dc242401770327005dc1634076d) (ReplayFast.packedGroup 3 0x153001ac19d4006b0001001ac2784006b03fd001ac147c006b03a9001ac2fd4006b0749001ac0964006b0c19001ac0974006b025b001ac085c006b024d001ac3024006b0381001ac0dfc006b019d001ac2814006b03b7001ac0c74006b00350025c0ce400970a790025c0e14009706950025c2024009704b30025c052c123d00358000800d613c2003581fe800d60a3e003581d4800d602ea00358607800d602a600358437800d6183200358461800d604b200358206800d60482003585fa800d605ce00358175800d614660035845a800d607620035858a800d601d2003580168307200570bf50015c1d24005705630015c0e740057039f0015c0fa40057054b0015c3064005700010015c230c0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53812e8014e04b6005380df8014e104e005384058014e032a005381a78014e0f5a005384418014e11ba0053812a8014e079e0053834f8014e001a07848025c1a0400970019004e400d607fa0035828f800d6183200358000800d611860035812d800d604ba0035812f800d6181e003580a9800d6006a004b82c58012e027e0be6801ac303c006b) (ReplayFast.packedGroup 0 0x14e068a0053800d8014e081a))))
def a10 : List (Nat × Nat) := [(0,0x40010407601d), (15,0x65d2aa030008203e01d80c003a011), (17,0x55408e030015c04101f00ec06001d), (21,0x1ac0cba55408e02b808203e01d80c003a011), (26,0x1ac4cba55408e030413e04101d80c003a011), (37,0x2e8155023809e02780f80760380100074032011), (41,0x7563819974bf45d10e284001fe0fd07883841be0cc060813c07c03b01800bc03a011), (68,0xba455506002e810004f02080f807803b01c007c034010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6582c28019615f2006585198019618320065839380196073600658015801960d16006581c88019607a200658011801961186006581cb801960726006582068019604ba0065812d8019617ea006581668019605ce0065810b80196181e006581758019600f6006582e48019600620065854c801960d7600658267801960dce0065800e80196070e006580b7801960212006580328022e169e008b81218022e0172008b84088022e0106008b8413802ea00f70001003dc278400f70035003dc0ff400f7051f003dc0ea400f70585003dc2be400f70a33003dc306400f70727003dc0e6c00f7002b003dc1a2c00f70391003dc0f4400f70023003dc230c00f70259003dc097400f7025b003dc2fd400f702cd003dc303c00f702eb003dc19d400f70c09003dc090c00f70381003dc0dfc00f707a7003dc067400f70359003dc0d6c00f70a05003dc0f0400f70885003dc018400f70071003dc22d400f70339003dc29e400f70385003dc1a5400f70411003dc08ec00f705df0275401c6068a007183a7801c608b20071827a801c6047a0071801b811c2006b0af9001ac28cc006b0c19001ac1c9c006b039b001ac00ac006b068b001ac0e44006b03d1001ac15e4006b038f001ac0e74006b039f001ac0004006b08c3001ac096c006b025d001ac008c006b025f001ac0e5c006b0393001ac23a4006b067b001ac1554006b0bf5001ac0b34006b0c0f001ac190c006b0649001ac18cc006b0875001ac00d400e30a3d0038c01c400f705c9003dc1b9c00f703bd003dc253400f70be5003dc019400f70511003dc16ac00f70b75003dc1a1400f706cd003dc04fc07610071860c801c6000200718461801c615f200718519801c60e4e007181cd801c6005600718345801c60722007181e8801c600460071801a801c6147a007181ce801c6073e007181f4801c60a960071847b801c60c3e00718324801c60c860071812d801c604ba0071812f801c6072e007181c9801c6081a00718607801c617ea007180a9801c6179e00718456801c617ca00718030801c600f600718045801c600e200c782088031e0fa600c784cc8031e186a03f48038c05d400e30c190038c18fc00e306430038c2be400e3068b0038c000400e302590038c28cc00e307270038c0e6c00e303970038c2fd400e302cd0038c0b9c00e30c0f0038c104c00e3032f0038c010400e3023b0038c18b400e304750038c0fd400e302150038c163400e30c350038c219400e303cf0038c08ac00e3074704bf4010602a6004184378010604ba0041820f801060b360041821e80106101600418329801060342004180a38010603d60462801ac2be4006b0c19001ac0004006b08c3001ac1554006b0a33001ac1c9c006b039b001ac0e5c006b0393001ac23a4006b067b001ac190c006b0875001ac1ac4006b068b001ac0e74006b0259001ac2fd4006b02cd001ac0b9c006b0c0f001ac00d4008305c90020c00c40083041b0020c1b9c008302110020c156c008303bd0020c06dc008308230020c0f3c0083058d0020c0fd4008300210020c120c008300410253400d6183200358358800d60c3e00358324800d60c86003581ce800d6073e003581f4800d60a9600358000800d611860035812d800d604ba0035812f800d604b200358206800d615f200358519800d60e4e00358607800d617ea00358437800d602a6003585de800d603520035845b800d6116a00358408800d617b2003585cb800d600f600358045800d60822003583e9800d613320035861a80fd20057039d0015c0e7c005703e90015c152c005700230015c3064005700010015c230c005709e10015c2be400570a330015c1c9c0057039b0015c0e5c0057025d0015c096c00570bf50015c0b9c00570c0f0015c1d240057002b001ac0ff4006b051f001ac0ea4006b00350038c012c00e303910038c0f4400e3001b0038c01c4018f0a3d0063c2f1c018f07c90063c2a0c018f0bd70063c23dc018f08490063c2fdc018f07810063c2114018f005f0063c2424018f05f301e9401c6183200718000801c611860071857c801c6146600718393801c60736007185fa801c605ce00718011801c600560071801a801c60096007181c8801c607a20071800d801c60b0a007181fe801c60e92007182b1801c611d2007181cb801c6072600718206801c6042e0071810d801c600a60071854c801c607a6007180388031e048600c781c08031e06fe00c7834f8031e140a00c7835b8031e00c207d88038c000400e309e10038c00ac00e303fd0038c147c00e303a90038c303c00e30bf50038c306400e308c30038c1d2400e305850038c2be400e30a330038c1c9c00e3039b0038c0b9c00e300230038c00d400e3004b0038c0e4400e303d10038c014c00e303d30038c01c4018f08270063c1034018f02170063c2a64018f001b0063c19b4018f05630063c096c018f025d0063c097c018f08e90063c0964018f03970063c0e4c018f02cd0063c086c018f08110063c02ec018f01890063c062c018f01870063c031c01b708b5006dc0e9c01b7094b006dc175c01b708f9006dc179401b704cd006dc281401b70963006dc181c01b703f3006dc0a0401b703f7006dc1f6401b7057b02be4031e04b600c7812e8031e04be00c784558031e117200c785028031e11ba00c781fa8031e169e00c7803d82662017709e1005dc0ea401770259005dc1c3c01770763045a401c604ba0071812d801c60336007180cb801c6032a00718502801c611ba007181fa801c6110a0071803d8266200a700010029c278400a703fd0029c147c00a703a90029c161400a70c190029c230c00a7025b0029c097400a7025f0029c096400a70af90029c28cc00a707270029c0e6c00a703970029c2fd400a702cd0029c303c00a702eb0029c104c00a7016f0029c042c00a708b50029c0d1400a708ab0029c014c00e30b330038c204400e307a70038c066400e303590038c0d6c00e306cf0038c0f0400e3074f0038c08f400e304f50038c00dc08e1) (ReplayFast.packedGroup 3 0x25b0032c097400cb025f0032c2be400cb0a330032c22ac00cb09d10032c25ac00cb03490032c24fc00cb06230032c27c400cb005f0354400d604360035815d800d6070e003584ad800d604320035810a80db200570c190015c0004005708c30015c096c0057025d0015c008c0057025f0015c278400570af90015c28cc005707270015c0e6c005703970015c0e4c0057040d0015c2fd4005702e70015c085c00570c0f0015c086c0057002b001ac1a2c006b0391001ac00d400cb03fd0032c147c00cb03a90032c019400f70bd7003dc162c00f70827003dc04fc00f703b1003dc2f9c00f70971003dc054c00f70845003dc2a640b91006580008019613c20065801a8019607fa0065828f801960752))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc0f002fc0b9c00bf004b002fc054c00bf086f002fc19d400bf001b002fc096400bf025d002fc0b3400bf0217002fc086c00bf0065002fc22dc00bf05cf002fc218400bf08f9002fc179400bf0501002fc136c00bf0623002fc27c400bf02ad002fc017c0d51007b800d801ee0a96007b85e9801ee07d2007b802f81b0200cb02b10032c19d400cb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1002fc278400bf03a9002fc28cc00bf0bf5002fc306400bf08c3002fc00ac00bf0399002fc13bc00bf0af9002fc0e5400bf0391002fc1a2c00bf007b002fc008c00bf) (ReplayFast.packedGroup 0 0xbf))))))
def a11 : List (Nat × Nat) := [(21,0x65d2aa047015c04101f00ec06001d), (26,0x5d008e037817c0a004f826009e04501e00e006002000e8044010005), (32,0x1ac0cba1c508003fc1fa0e106c030416e09f), (41,0xd6265d2e884701e20c105b810407c03b01800bc03a011), (47,0x6b02aa04701fc0f107202b808203e01d80c003a004), (56,0x6db08e04001fe0fd07a03b018203c01d808003a014), (61,0x1cf8aa81c502780f80760300178080032011), (93,0x76b07703901bc0d406082f8102041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b84e8825a2005300230014c3064005300010014c230c005309e10014c096400530af90014c28cc005307270014c0e6c005303970014c09740053025b0014c2fd4005302cd0014c0b9c00530c0f0014c0bac005303af0014c0284005300a50014c02c40053002b0014c070c005300290022c011400c303fd0030c222c00c3058b0030c28ec00c30b9d0030c147c00c303910030c04fc00c303cd0030c0ea400c303b10030c0f4400c307df0030c2d6c00c3001b0030c164400c3080f0030c0f3c00c309270030c03b400c3077d0030c210c00c301ef04014011617ea00458173801161466004581758011601420045860c801160002004584618011615f20045839380116073600458022801860722006181ca8018607a20061861780e62008b0bf50022c0b9c008b0a330022c0bac008b00a10022c3064008b03af0022c0004008b00610022c0114011704ef0045c0e640117039d0045c0e7c011708890045c04a417950045860780116038600458052801161832004580008011611860045812d8011617ea004581668011614660045800d801160b2200458493801160ab20045807680116048a004585e58011610720045840780116030200448030c029400c30c190030c000400c308c30030c278400c3025b0030c2fd400c302cd0030c28cc00c305c50030c0ea400c3001b0030c164400c308890030c249c0ab1002b85fa800ae05ce002b8519800ae05d6002b8050800ae0156002b860c800ae075e002b83a4800ae0046002b8000800ae1186002b857c800ae0e4e002b81cd800ae072e002b81c9800ae081a002b812d800ae15b2002b806a800ae1662002b8617800ae07a203908014c3064005303af0014c303c005301b50014c008c005300010014c230c00530bf50014c0b9c00530a330014c0bac005300a10014c0294005300eb0014c02c4005307490014c096400530af90014c1c9c0053039b0014c0e5c0053025d0014c070c005304030014c00ac005301df0014c232400530b970014c00a400c305830030c19b400c3088b0030c0e4400c303d10030c0f4c00c30b5b0030c006c00c305910030c02f400c303cf0030c29bc00c309b90030c057c00c3057b0030c1b1c00c3079d0030c000c0df10029860c800a6075e00298011800a60056002980ef800a6000200298461800a604b200298014801860722006185cd80186073203948014c008c0053002b0014c3064005303af0014c077c00530c0f0014c070c005300010014c0964005301b50014c0974005304030014c232400530b970014c2fd4005302e70014c28cc005302eb0014c0284005300b50014c02cc00530af90014c1c9c0053039b0014c1034005302cd0014c2794005302550014c12740053044f0014c0944005300450014c13bc005304ff0014c0e64005305e30014c2cac0053002903e340116016a004580598011601620045860c801160002004584618011604b20045817580116158a00458617801160cfa004581c782eca00570bf50015c0b9c00570a330015c0bac005700a10015c029400570c150015c3064005700010015c230c005709e10015c2e54005705c50015c0ea400570591060d4008e1832002380008008e1186002384f08008e04b2002382068008e04b6002385fa8008e059a002381738008e042e002386078008e05d60023857c8008e146600238011800ae0056004581cc80116072a0045827780116072200458345801160096004583a48011600360045833a8011610de004580a9801160ac60045804580116008a006181fe801860b0a0061828f801860752006186048018602ea0061812180186006a0061834f8018607ea006185a78018600be00618030802e6046a00b9860e802e60476043c8045c28cc01170bf50045c3064011700010045c230c01170af90045c0e54011703910045c1a2c0117007b0045c1d24011705630045c303c011702e70045c012c011701530045c21bc011706750045c006c0117025b0045c09740117025f0045c23a4011702590045c0b34011702170045c0bac011708f70045c2f3c011708ad0045c05d4011700350045c0fd4011700650045c15fc0117005f0045c1c8c0117024b0045c2ccc09e1006580a98019610de0065811a8019601be006580708019601ca006584ed801960e5e0065821e801960546006580dc8202a00bf057f002fc0b040b250045857c801160056004581cc80116072a004581c8801160d16004585fa801160e92004582b1801160046004586078011614660045817380116183200458000801161186004580258011602a6004584378011611d20045833e80116071e004582778011604b60045810b8011605d60045810d8011600ca004582788011605b20045802f8011602ea0045801a801160e3a004581fa80116008a089e802fc00ac00bf0399002fc019400bf04f1002fc2be400bf0395002fc0e4400bf068b002fc2fd400bf0749002fc158c00bf0c19002fc000400bf08c3002fc278400bf025d002fc096c00bf02cd002fc0b9c00bf0217002fc0bac00bf021b002fc28cc00bf03a9002fc017c0117051f0045c0acc011706210045c0aec011700c10045c1ee40117095b0045c00a409d10065857c801960056006581cc80196072a006581c8801960d16006585fa801960e92006582b1801960046006586078019614660065817380196183200658000801961186006580258019602a600658437801960cea006582778019600360065812e8019604b60065816680196042e006581758019602da0065801a8019600be0065856b801960702006581bf80196033a0065850f80196076e006585fb801960afe0065801680196042a006584c980196064a036c802fc00ac00bf0399002fc13bc00bf0c19002fc000400bf08c3002fc2be400bf0395002fc0e4400bf068b002fc006c00bf0023002fc278400bf0259002fc097400bf0a33002fc0ea400bf005f0032c090c00cb06450032c0e0400cb037f0032c24bc00cb06a70032c287c00cb01610032c1e0409f1) (ReplayFast.packedGroup 3 0x829005ec13c4017b00b9005ec1004017b0979005ec092c017b068d027b402e6031a00b980c881ea2011700010045c303c011706750045c302401170c190045c230c0117001b0045c05d4011701530045c21bc011702590045c097401170a330045c0cbc01170a790045c22d401170b330045c189c0117024b0045c058401170781027c40186003600618206801861112006184e2801861022006182188018604aa006184f280186010a006182c8801860cd605588022c0e74008b06b10022c0e7c008b0c090444400ae02a6002b8437800ae0cea002b8461800ae04b6002b812e800ae04be002b860a800ae13c2002b812c800ae0752002b8444800ae138a002b8280800ae11f2002b845b800ae1156))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x450030c0e6400c304ef0030c306400c300010030c303c00c306750030c00ac00c300450030c0e6400c303950030c05d400c3086f0030c230c00c302590030c103400c3025d0030c096c00c30bf50030c085c00c302eb0030c086c00c30af90030c28cc00c300610045c3024011703810045c0dfc0117019d0045c287c011704b10045c022c017b) (ReplayFast.packedGroup 0 0x22c303c008b06750022c0004008b0c190022c00ac008b))))
def a12 : List (Nat × Nat) := [(17,0x2aa047015c04101f00ec06001d), (20,0x11c06002b808203e01d80c003a011), (21,0x1ac0ba05550e283f81e20e1060827c102041), (34,0x6b02e815541e20c1057027c08203e01d80c003a011), (47,0x6e02800f807003001780800320140088038010007), (50,0x2000ff07e83c01c20c104f814409e011), (92,0x39418a0c105902c4128041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29833a800a60052006581d480196181200658032823da017305f1005cc1da417ed0053812e8014e04b6005381218014e0702005381bf8014e033a005381528014e052a005382768014e102a005384428014e07fa03bc8014c2fd4005302e70014c28cc005302eb0014c008c005300a90014c028400530c0f0014c054c0053086f0014c00ec00530c190014c0004005308c30014c1b04005300630014c01640053003d0014c09640053025b0014c0b34005302170014c086c00530af90014c147c00530bc30014c0ff400530b0d0014c2c2c005302350014c2f040053043d0014c1f540053023b0014c27bc08ed0023860c8008e0002002384618008e13c20023857c8008e1466002383938008e0736002381cb8008e0726002382068008e17ea002381668008e05ce0023810b8008e181e00238011800a60052005383458014e11ce005384348014e0e02005381c88014e0752005381ca8014e0732005383588014e00a600b9805c802f60b9200bd8267802f60dce00bd854c802f6047a00bd8209802f6021600bd805e80306076200c1809f82c02017308c3005cc096c0173025d005cc097c01730af9005cc28cc01730727005cc0e6c01730397005cc0e4c01730869005cc1a2c01730391005cc0e5401730399005cc1ac40173061f005cc2784017308e7005cc0ea401730153005cc302401730be7005cc04fc1601005380008014e13c20053857c8014e11ce005381d48014e181e0053860c8014e1466005383938014e0736005381cb8014e0726005384348014e0d16005381c88014e072a005381cc8014e0c3e005384138014e0d62005384618014e04b2005385fa8014e05ce005381758014e075e005380508014e1562005384078014e008e005385cb81722005300230014c305400530c190014c0004005308c30014c2784005302590014c2be400530a330014c1c9c0053039b0014c0e5c0053025d0014c303c00530bf50014c00a400a70053005cc23dc017300b90060c0304018f03910063c0e54018f03d10063c2f0c018f0bc70063c0e64018f001b0063c28f4018f03a90063c2a34018f08490063c269c018f08450063c1f24018f07810063c0f4c018f0783048440306183200c1800080306118600c1812d8030604ba00c1812f8030617ea00c181668030605d600c1810d80306146600c18445803060d0200c184718030616d200c1801880306003200c183fb80306018200c781cc8031e072a00c780428031e120a00c78001811fa018300010060c306401830c0f0060c0e7401830bc90060c2534077900b98000802e6004600b9860a802e6005200b98029802e611ee00b9860c802e6118600b9812d802e604ba00b9812f802e617ea00b983a4802e604b200b9857c802e6146600b98393802e6073600b981cb802e6081a00b98166802e605ce00b98607802e605d600b9810d802e60cea00b980a9802e6179e00b98456802e600ca00b98030802e6072200b981ca802e607a200b985e1802e6073200b9800d802e617ce00b9851e802e60f0200b9809f802e6121200b982c5802e60d9a00b98001802e6121e00b980168308200c302590030c230c00c30c150030c23dc00c306750030c096c00c3025d0030c097c00c301530030c2f3c00c308ad0030c019400c3021d0030c0b9c00c302170030c2be400c30a330030c2bfc00c308ff0030c2f2c00c3039f0030c191400c3039d0030c1edc00c303990030c092c00c303950030c13bc00c306c30030c006c00c302250030c1f5400c309050030c27bc00c3068d0030c15fc00c306fb0030c164c00c302cb0030c0bec00c302d10030c0f64096d005380148014e00460053860c8014e0002005384618014e15f2005385198014e0e4e005381cd8014e072e005381c98014e081a005385fa8014e05ce0053810b8014e00c20053805c8014e0b02005382c18014e1116005383858014e0722005381c78014e072a005381e88014e0cf2005381cc8014e00a60a98805cc306401730001005cc230c0173025b005cc097401730029005cc097c017309e1005cc096401730c0f005cc02e4018303910060c0e5401830bc30060c0e64018303a90060c1ac40183061f0060c2044018308270060c02ec0183018b0060c06a4018308b50060c22ac018308b90329402e600c200b98014802e6004600b9860c802e6000200b98461802e613c200b9812c802e6081a00b985fa802e6059a00b9810b802e6181e00b98175802e6043600b98519802e60d0200b98471802e60dda00b98018802e6083600b9811e802e60fee00b98108802e6011600b9805c80306018200c783588031e070200c781228031e073200c781ca8031e010a00c782c881702010b002d0042c021417fd00c1812c8030604ba00c1817380306042e00c1851980306102200c1805e80306073200c181ca80306120a00c1827c80306044200c1800180306068600c180b080306112e00c1847a80306118a00c1820980306021600c1845a80306121600c180ed818c2017b0811005ec0e74017b061f005ec0ef4017b0827005ec101c017b018b005d402e60d0200b98014802e6004600b9860c802e6000200b98461802e617ea00b98166802e6043600b98519802e6188600b985e1802e6005a00b9804282ffa011703a90045c1a0c0117071b0045c2714011701b704114018600520061801180186183200618000801861186006184f08018604b20061857c80186146600618393801860736006181cb80186081a0061812e8018604b6006185fa80186042e006186078018604360061833a80186008a006181fe801860b0a00618445801860a3e006181c88018607520061860480186072a006181e8801860486006181bf80186033a006181cc8018600360061834f80186096200618029801861052006181e9801860172006183278018612f20061811a801860f0603cc8022c303c008b06750022c3064008b00010022c230c008b09e10022c011400c303910030c0e5400c30bc30030c0e6400c303a90030c1ac41811) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbd8201802f6017600bd8554802f602de04fe8032c00a400cb0a330032c2fd400cb0c190032c096c00cb00010032c230c00cb00230032c00ec00cb00b90032c17c400cb08fb0032c0b9c00cb02eb0032c02a400cb00a10032c018c00cb00430032c2be400cb07270032c0e6c00cb051f0032c2f0c00cb03fd0032c0e4400cb0b0b0032c1a0400cb03990032c00c400cb03790032c169c00cb04ef0032c008400cb00cb0554400a61466002985fa800a618320029812d800a6000200298461800a600460029801d800a6017200298031800a60aca002982a8800a60be20029847d800a600a600298360800a607d2002982a5800a605ce00298175800a6015200298050800a613c20029812c800a6181e) (ReplayFast.packedGroup 2 0x2f6000200bd84f0802f6075200bd811a802f617ea00bd8173802f6146600bd8175802f6004600bd8054802f6014200bd8031802f6008600bd860c802f6118600bd812c802f615f200bd8393802f6073600bd812e802f6042e00bd8607802f6043600bd8340802f615ee00bd8018802f606f200bd82d3802f6004200bd811f802f60196))))
def a13 : List (Nat × Nat) := [(17,0x47015c04101f00ec06001d), (20,0x554057027c08203e01d80c003a011), (34,0x35815541e20c1057027c08203e01d80c003a011), (41,0x2aa071425c0e5057013c09804801f00ec060004), (48,0xba05550e283c01c20c105d02b813e09c040810407c03000c805002200a), (50,0x76a2aa02b808203e01d80c003a011), (66,0xbf011c088830408203e01d807c03a011), (69,0x358155438a10007f03c41c20c104601f809802c), (92,0x155022005002781140760300100074032011), (94,0x1dacba0554077039015c09e028810407c03b018007401c004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c3000ec0964003b040d000ec0974003b025b000ec303c003b0241000ec2fd4003b02cd000ec0b9c003b0af9000ec28cc003b001d0011c097c004706750011c21bc004701530011c05c4004700350011c1d24004705630011c008c00c70bcf0031c018c00cb0065005ec0e04017b037f005ec0674017b0429005ec1c54017b043d005ec21ec10f1006580b8801960cea0065812c801961042006583db801961806006583eb801960a02006582a580fa200c701710031c230c00c709e10031c0b9c00c70a330031c22b400c703a90031c152c00c7051f0031c0fa400c709cd0031c140400c706570031c1c5400c7057f0031c0854085d002380b88008e181e002380a98008e10de0023833a8008e00020023812c8008e18320023812e8008e17ea0023810b8008e0436002380ae8008e0046006385778018e17a2006384a18018e15ba006380f08018e09b6006382108018e0866006382188018e1252006382368018e089604448011c28cc00470bf50011c303c004702e70011c30640047025b0011c1034004700010011c0964004708c30011c21bc004701530011c05c4004700350011c2784004702eb0011c0ea4004700230031c147c00c703910031c30ec00c7039901ca400d600760035801e800d601720035860e800d6046a0035811d810f2004702410011c0ea40047051f0011c27340047015d0011c05c4004701530011c21bc004706750011c10340047025d0011c096c004702cd0011c085c0047021b0011c1d24004705630011c00d4004700230031c1c5400c703b70031c264c00c708a30031c10b400c7002d0031c207c00c702190031c0ca400c705650031c0dfc00c703590031c0d7400c707f70031c1b5c05210023818d8008e09b6002382108008e12ce002382bf8008e0df60023810a8008e0476002381b68008e13620444800ec000c003b0c19000ec0004003b08c3000ec2784003b0259000ec1034003b025d000ec096c003b0bf5000ec0b9c003b0c0f000ec0bac003b0a33000ec0ebc003b00a1000ec2774003b001f000ec070c003b00a5000ec0fa4003b0399000ec17c4003b0565000ec1544003b00b9000ec152c003b0395000ec23ec003b0235000ec0394003b00c9000ec100c003b0a5f000ec0ad4003b017d000ec1aac003b071102e64000e1832000380008000e11860003857c8000e1466000383938000e0736000381cb8000e0726000380118000e00c600038001800760d16001d81c880076072a001d81e8800760732001d800e801960d620065843480182003b0001000ec2784003b0af9000ec3064003b08c3000ec008c003b0063000ec000c003b0a33000ec1c9c003b039b000ec1a2c003b0391000ec0f44003b0029000ec0ea4003b0395000ec0e64003b0bf5000ec0b9c003b02eb000ec02a4003b00a1000ec010c003b0259000ec0e5c003b0393000ec1034003b0217000ec303c003b0065000ec1724003b001d005ec292c017b05a7005ec1444017b05ab005ec2a64017b023f005ec1f1c017b016f005ec042c017b0417005ec22d4017b03b1005ec2ccc017b013f005ec20440b95006584f08019615f200658461801960052006581d4801960d16006581c880196072a006581cc8019604b60065812e8019604be00658519801960e4e006581cd80196072e006581c9801960cea006580a9801961812006585f380196147a0065809f801960b1600658321801960c920be08030c090c00c303810030c0dfc00c306b10030c281400c303fd0030c161400c3061905a7400a60d16002981c8800a6072a002981cc800a60a3e002981fe800a60c860029832482f6200070bf50001c0b9c00070a330001c0bac000700230001c02a4000700a10001c018c000700430001c00ec00070c190001c0004000708c30001c2784000702590001c2be4000707270001c0e6c000703970001c0e4c0007040d0001c085c00070c0f0001c000c005300290030c011400c303910030c0e5400c303d10030c2f0c00c303990030c006c00c305910030c2b1400c303a90030c2e0c00c3066b0030c03b400c305810030c091400c308270030c1c2c00c3038f0030c19e400c300310030c137400c30a990030c05bc00c3010b0030c257c00c3081105e3401160152004580438011600860045860c80116081a004585fa8011605ce004581758011614660045834080116006200458479801160d7a00458385801160cfa038e8014c000c00530c190014c0004005308c30014c096c0053025d0014c2fd4005302e70014c28cc005302eb0014c008c005300a90014c02840053025f0014c00ec00530af90014c1c9c0053039b0014c1034005302cd0014c303c0053021b0014c19d4005301530014c00a4008b0bcf0022c011400c303910030c0e5400c303d10030c2f0c00c303990030c006c00c303b10030c2e0c00c3013f02c54011615f600608014c303c00530bf50014c0b9c00530a330014c0bac005300230014c02a4005300a10014c19d4005300030014c00ec00530c190014c0004005308c30014c278400530af90014c1c9c0053039b0014c0114005303fd0014c222c0053051f0014c0e44005303a90014c0f4400530c090014c006c005305910014c19ac0489000380118000e00c6000380218000e00760003860c8000e0002000384618000e13c20003857c8000e1466000383938000e07360003812d8000e17ea000382f88000e0aca000382a88000e11f6000380298000e0172000380148000e00ca000381d48000e000600bd8340802f6017a00c180188030606f200c1812580306102200c18010803060f9200c1855480306073204ee8001c008c0007003b0001c28cc00070c190001c096c000700010001c230c000705f10001c23ec00070bf50001c0b9c000702eb0001c02a4000700a10001c018c000700590001c013400070af90001c1c9c0007039b0001c0e5c000703910001c0f44000709fb0001c0ff4000705850001c2d3c000703070001c0c240007030b0001c179c000709090001c000c0925) (ReplayFast.packedGroup 3 0x3583f8800d60d0200358153800d60062003581bc800d6148a0035845d800d6004200358004800d60ed602928011c303c004702410011c007c00470bf50011c0b9c00470a330011c3064004700010011c230c004709cd0011c0ff4004700030011c05740047001d0011c096400470af90011c1c9c0047039b0011c0e5c0047025d0011c0b34004707490011c012c004703910011c0e54004703990011c2e0c0047063f0011c1ac40047061f0011c190c0047002d0011c0124004709170011c2264148d001f800e8007e1832001f80008007e1186001f85fa8007e05ce001f81758007e1466001f80508007e003e002380548008e0732002380258008e072a0390800ec000c003b0c19000ec0004003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35812e800d604b600358607800d60482003585fa800d605ce00358519800d607520035828f800d607fa003584e6800d600460035801d800d6007a00358021800d600b2003582b2800d60aa200358360800d6017200358585800d611f6003581f4800d6046a003581cc800d60a96003584e9800d60c9e003581ca800d604920035840f800d60722) (ReplayFast.packedGroup 1 0x358001800d6003e003580ae800d6049a0035800e800d6183200358000800d61186003584f0800d604b2))))
def a14 : List (Nat × Nat) := [(1,0x15c04101f00ec06001d), (14,0x2aa027c08203e01d80c003a011), (15,0x2aa030008203e01d80c003a011), (17,0xe0455408e03c408203e01d80c003a011), (20,0xed41c5097024009e03e01d80c005e010), (26,0x55407f03c408203e01d80c003a011), (34,0x2e8155423a09e02080f807601d), (48,0xcba5540e284b81ca04f01f00ec06002f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d002dc230c00b70af9002dc28cc00b70727002dc0e6c00b70397002dc0e4c00b7025b002dc065c00b70195002dc018c00b70391002dc0e5400b70399002dc187c00b70581002dc160c00b70b31002dc1c2c00b7003f002dc016c00cb038f0032c031400cb06790032c17a4140d0063860c8018e04b60063812e8018e032a006380cb8018e0436006386078018e17ea0063810b8018e00020063812c8018e0006006380118018e02ba006380138018e03c2006385778018e006a0063800e8018e1186006381668018e1466006384458018e0d02006384718018e0ca6006385038018e0732006382f48018e072a0084801ac05cc006b0bd5001ac1edc006b01c5001ac19d4006b0153001ac24ac006b0433001ac10c4006b04db001ac1084006b0929001ac107c006b046d02254009e00460027800e8009e00060027860c8009e0002002784618009e13c20027812c8009e181e002785fa8009e05d6002785198009e07520027828f8009e07fa00278013800d60d120035800c800d6006a0063801d8018e008a006381c88018e1706006381cc80e52006b0031001ac0ea4006b051f001ac0ff4006b02cd001ac106c006b06e7001ac1fdc006b021100454009e13c2002781d48009e0a3e002781fe8009e138a0027840f8009e0e4a002780ae8009e103a002780158009e02a6002781c88009e1146002781ca8009e0c7e03988011c0074004700030011c3064004700010011c230c004702590011c2be400470a330011c1c9c0047039b0011c10340047025d0011c096c00470bf50011c0b34004702e70011c085c00470c0f0011c0bac0047021b0011c0ebc004700a10011c06d4004701e30011c02a4004708c90011c1d24004700230013c1024004f01c10013c2c74004f00250013c10d4004f00d50013c302c004f04610013c0e44004f03990013c08f4004f03d30013c2a64004f0a4f0238400960382002580a180096030600258543800960ff2002583cf80096035a002581ab8009606c604b48011c2fd4004702e70011c28cc004702eb0011c0284004700a70011c3064004703af0011c007400470c150011c0004004709e10011c096400470af90011c1c9c0047039b0011c0e5c004703930011c0b3400470c0f0011c2e54004703a90011c007c00470c1b0011c307c1889001f81d48007e0e4a001f840c8007e0462001f82988007e12d2001f811d81382003b0003000ec3064003b0001000ec230c003b0259000ec096c003b0c0f000ec2fd4003b0a33000ec007c003b0023000ec0094003b001d0013c00ec004f05650013c1544004f06c10013c02e4004f03e90013c0394004f054b0013c1aac004f09ad0013c2f4411ed001d8012800760046001d800f80076003a002780018009e1832002780008009e11860027812c8009e04ba0027812d8009e17ea002781668009e05ce002786078009e05d6002785198009e0e92002780258009e0722002781ca8009e0732002781ce8009e0f92002785eb8009e073e002785fb8009e07d2002784a48009e0a960027847b8009e17a2002781ac8009e06b6002783588009e00e203c08012c008c004b0c190012c0004004b08c30012c2784004b025b0012c2fd4004b0a330012c0ea4004b00250013c00ec004f06c10013c02e4004f00e503d740096181e0025812080096003e002585fa8009605ce0025851980096183200258000800961186002584f08009607520025828f80096139a002581fe8009600460025812d8009604ba0025812f80096003a002581668009605d60025857c800960e9200258025800960ac6002581c880096072a002581cc800960f92002583588009617ae00258321800960f32002582bf800960df6002583c68009607ea002581d280096004a0027811d8009e11ee002784568009e04fe002784248009e13b204ae8011c007c004700030011c3064004700010011c230c0047025d0011c303c00470bf50011c28cc0047015d0011c00d4004701730011c078400470aef0011c008c004f003b0013c1594004f05510013c009c00c703910031c0e5400c703990031c2c2c00c703fd0031c147c00c700490031c209c01750049812e8012604b6004980cb80126032a0049827e80ed2004f0a330013c2fd4004f0c190013c096c004f00010013c230c004f00230013c00ec004f00b90013c08d4004f05f10013c021c004f00430013c0974004f001f0013c000c004f015d0013c00d4004f0aef0013c0784004f01730013c0074004f02590013c1034004f0c0f0013c0bac004f06810013c00c4004f05a70013c08fc004f04030013c10c4004f0b1d0013c02ec004f02550013c2e8414450023860c8008e04ba0023800f8008e0006002380ae8008e006a002385778008e03c2002380b98008e003a002380008008e1186002385fa8008e05ce002386078008e1466002380258008e0046002781c88009e0a3e0027801380126104e00ba8013c0e54004f03990013c2fd4004f07490013c158c004f0c190013c0004004f08c30013c096c004f025d0013c097c004f09e10013c0964004f02cd0013c0b9c004f0c0f0013c28cc004f02370013c066c004f061f0013c0d34004f034b0013c065c004f01950013c0d3c004f03510013c2814004f053d0013c0fd4004f03b70013c0124004f023f0013c0164004f0a770013c08d4004f0bf70013c15fc004f00d90013c009c00c702c30031c035c00c70945028b4016602ba005985778016603c2005980b98016604b2005980c78016603260059845280166038e00598193801660872005982238016606be005984aa80166116a00598349801660ce206e28024c0974009303510024c0d3c0093025b0024c06540093034b0024c0d340093019b0024c0e54009303990024c057400930aef0024c0784009301730024c2be400930a330024c1c9c0093039b0024c0b9c009304450024c100c009304330024c10c4009308a50024c08d4009303270024c15fc009304470024c0094009303610024c0f4c009308010024c2bac1239) (ReplayFast.packedGroup 3 0x581002dc160c00b7070b002dc0e3c00b70679002dc006400b7061d02d3400fe0436003f8607800fe17ea003f810b800fe1832003f8000800fe04b2003f8001800fe0046003f80ae800fe004e003f80f0800fe04ba003f8577800fe006a003f80b9800fe003a003f8461800fe15f2003f8519800fe0e4e003f81cd800fe072e003f81c9800fe081a003f8166800fe00b6003f8413800fe0e1e003f85e8800fe12be003f805d800fe1816003f8448800fe0a3e003f81cc800fe0426003f81fe800fe1742003f85c1800fe007e0c40802dc086c00b70c0f002dc2fd400b70217002dc306400b70001002dc096400b70003002dc008c00b7015d002dc009c00b701e1002dc097400b70aef002dc00d400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2381cb8008e0726002382068008e04ba002385fa8008e05ce0023810b8008e181e0023810d8008e0046002780ae8009e004e003f80b9800fe03c2003f8577800fe006a003f801f801160086004580228016e0722005b81ca8016e0732005b81ce8016e073e005b802d8018e104e006384af8018e01760063854c82cfa00b70237002dc187c00b7) (ReplayFast.packedGroup 1 0x23800e8008e00060023860c8008e0002002384618008e04b20023857c8008e1466002383938008e0736))))
def a15 : List (Nat × Nat) := [(14,0x155008203e01d80c003a011), (15,0x155438a11808003f81fa0e106781f80920380100064028011), (17,0x3c408203e01d80c003a011), (18,0x4001fe0ee07203841a80d006782e815e09f), (26,0xe284001fe0ee07203841820b0057827c138098), (36,0x65d0e28354098048), (44,0x76b07f83d01e20e106f83701b00c506082bc1420940458210102041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbaf0011c10cc004701e903eb40086003a002185fa8008605ce002185198008605d6002180508008601520021804b800861832002181d78008600160021857c800860d16002181c880086072a002181cc800860af2002181c780086182600218001800860002002184f08008604b2002186078008607520021813b80086115a0021841b800860a3e0021809f8008606ce002185758008607fa0021862280086103200218358800860c7e002185cf8008602fa002185318008608860021822b8008604e2002180de811aa00170af90005c00740017068b0005c0e44001703950005c0e64001700030005c0004001709e10005c28cc00170c190005c1c9c0017039b0005c0e5c001703930005c303c001700230005c002c004308e70010c21a4004303a90010c187c004306b10010c05cc004301e10010c209c0175000b80018002e0046000b80ae8002e15f2000b800e8002e0d16000b81c88002e072a000b81cc8002e1832000b80008002e1186000b812c8002e1466000b83938002e0736000b81cb8002e0726000b82068002e04ba000b85fa8002e05ce000b810b8002e181e000b810d8002e0042000b80b98002e03c2000b85778002e006a000b82e48002e1532000b8005800c6104e095e8005c303c001700230005c30640017040d0005c2be40017001d0005c1a2c001703910005c0e54001703990005c0004001708c30005c2fd4001702170005c0b9c00170a330005c1c9c0017039b0005c0e5c001703930005c086c001702590005c000c001700210005c07840017015d0005c097400170aef0005c00d4001705c90005c2a64001704130005c042c0017032f0005c05cc0017025b0005c0b34001702370005c066c0017034d0005c0d2c001701970005c06540017034f0005c0d440017061f0005c281400170a030005c0ff40017061d0005c147c001705a70005c22d4001700430005c2ebc001706270005c10140017041b0005c1b9c001700590005c09a40017000b01db400860006002180118008602ba0021857c80086003a00218345800860722002181ca8008607320021860c800860002002184618008613c20021812c80086146600218393800860736002181cb8008607260021812e8008617ea002181668008605ce002186078008607520021828f8008607fa0021830f800860d6200218321800860c7e0021840f80086122e0021844c8008604ce00218135800860dd2002185248008607ea002182c380086004e002182e48008607ca0021855780086004206668013c21bc004f01530013c05c40edd0023857c8008e003a002383458008e0722002381ca8008e0732002380018008e0002002384f08008e04b2002385198008e1832002383938008e0736002381cb8008e07260023812e8008e17ea002381738008e181e002381758008e075e002380508008e036a002380f18008e1192002380118009e11ce002784348009e008e002781d48009e0c3e002780bf81c4200470c190011c0974004700010011c096400470c0f0011c0ebc004701b50011c000c004701e30011c232400470bf50011c0b9c00470a330011c0bac004700a10011c02a40047001d0011c2784004700970011c008c004f051f0013c0ea4004f04c70013c05fc0e210023857c8008e14660023860c8008e0e4e002381cd8008e072e002381c98008e11d20023833d8008e003a002385fa8008e05ce002381758008e0142002380548008e012e002381d78008e0d16002381c88008e072a002381cc8008e0006002380008008e11860023812d8008e07fa002383218008e0c66002386148008e0b920023801882faa003b0003000ec3064003b0001000ec230c003b0259000ec2be4003b0a33000ec1c9c003b039b000ec0e5c003b0393000ec0974003b025b000ec2fd4003b02cd000ec303c003b02eb000ec086c003b001d0011c3054004700230013c009c007f025f001fc23dc007f0345001fc00fc00c7005b0031c018c00cb0bd10032c191400cb03810032c2a0c00cb06cf0032c275400cb0bcb0032c08f400cb03cf0032c0e4400cb000d0032c0e5400cb046f0032c0e6400cb00430032c1ac400cb07a70032c2ea400cb058b0032c04fc12e1006383928018e13ce006385468018e027e03b0802dc05cc00b70345002dc097400b7025b002dc071400b70675002dc054c00b70bd1002dc0e0400b7037f002dc067400b706cf002dc10a400b70715002dc21ec0879003f860c800fe0002003f8461800fe04b6003f812e800fe04be003f860a800fe13c2003f85fa800fe059a003f8607800fe05d6003f8519800fe0752003f82e6800fe115a003f8392800fe01ca003f84a6800fe179e003f8341800fe02a6003f8364800fe001e003f8344800fe1746003f8018816c2004f00230013c0074004f0c150013c000c004f0c190013c0004004f08c30013c0964004f0af90013c28cc004f07270013c0e6c004f03970013c0e4c004f040d0013c0974004f025b0013c2fd4004f02e70013c085c004f0c0f0013c0bac004f021b0013c0ebc004f00a10013c02a4004f00a70013c02ac004f00b50013c1d24004f0027001fc00fc00b701c1002dc10d400b70b31002dc035400b7065f002dc0e4400b70395002dc0e6400b7039d002dc18fc00b706b1002dc225400b70a13002dc304408c1003f80f2800fe182a003f812c800fe081a003f80e1800fe0306003f8218800fe04aa003f84f2800fe0722003f81ca800fe0732003f801f8016e008a005b83588016e07fa005b82c58016e173a005b828f8016e027e005b83ef80ec2008b02590022c1d8c008b083903eb400fe04ba003f812d800fe0332003f8392800fe13ce003f830f800fe027e003f85ce800fe0eda03b08013c3064004f03af0013c3054004f00010013c230c004f09e10013c0964004f0bf50013c0b34004f02e70013c303c004f02eb0013c28cc004f0b950013c1734004f08ad0013c007c004f00e50013c1a94004f073d0013c0ddc004f06fd0013c1a0c004f05bf0013c003c0ee9) (ReplayFast.packedGroup 3 0x51f0011c21240047094d0011c276400470bcf0011c0ff4004706530011c054c004701bb0011c1724004704af054c4008615f20021800e800860d16002181c880086072a002181cc800860006002180008008613c20021812c8008614660021860c800860e4e002181cd80086072e002181c98008617ea002181738008605d6002181d7800860142002180108008e11ce002384348008e008e002381d48008e0c3e002383588008e02fe07108010c2fd4004302e70010c28cc004302eb0010c0284004300a90010c3064004303af0010c002c00430af90010c0074004305790010c0e3c00430c130010c000c004300010010c096400430c0f0010c025c004300210011c0794004701c10011c05fc0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc190011c2be40047001d0011c1a2c004703910011c0e54004703990011c00040047000b0011c008400470bd70011c15e40047038f0011c304c004708f70011c230c0047025b0011c09740047025f0011c278400470a330011c1c9c0047039b0011c0e5c004703930011c103400470bf50011c0b9c004702170011c303c004703a90011c22b40047) (ReplayFast.packedGroup 0 0x47))))
def a16 : List (Nat × Nat) := [(5,0x1e204101f00ec06001d), (14,0x8203e01d80c003a011), (16,0x18004101f00ec06001d), (17,0x1fc04101f00ec06001d), (19,0x3b81c20c105802bc13e084), (34,0x39f83fc1e00ee07203841bc0d406782f8102041), (45,0x7142000ff07e83c01c20ce06082bc13e090)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378022800de030200378208800de0436003785fa800de042e00378206800de0062003783a6800de146600378393800de0736003783dd800de065600378136800de04ba0037831f800de112a00378321800de072e003781c9800de1602003781ce800de04520037812c800de17ba003781a3800de04e600378021800de077a0037801b8011e00f2004784cc8011e07ea004781078011e07f206f68021c0d1c008701c10021c0974008703770021c138400870adb0021c18e40087035304f4400de007e0037857c800de000200378001800de00de00378002800de043600378607800de17ea0037810b800de183200378206800de0d16003781c8800de072a003781cc800de13c20037813b800de006200378136800de0b1600378321800de0d9a00378519800de0e4e003781cd800de072e003781c9800de1602003781ce800de073e00378166800de05d6003782f0800de09ae003781fa800de006e004384cc8010e0f8e004382848010e00ee05de801fc2be4007f0005001fc1a2c007f0391001fc0e54007f0399001fc15e4007f038f001fc304c007f0c19001fc0004007f0003001fc026c007f03af001fc01bc007f0229001fc230c007f0259001fc28cc007f0727001fc0e6c007f0397001fc0e4c007f040d001fc0974007f0bf5001fc0b9c007f0217001fc303c007f04cb001fc06d4007f0817001fc10e4007f043b001fc0084007f01c1001fc131c007f0023001fc2c74007f0025001fc2a640b910023857c8008e0f76002383708008e03ae002380e782002004302590010c0974004304cb0010c205c004304390010c2784004303a90010c1fc40043051f0010c0ff40043061f0010c18fc004306530010c1bc4004308b1045b400161832000580008001600060005804d80016075e000581148001611860005812c80016081a0005812e8001617ea0005810b80016181e0005810d8001615f2000580348001600d600058010800160046000583f080016038200058002800fe0062003f81cc800fe072a003f83d5800fe006a003f821a800fe0dfe003f832f800fe14120b1c801ac050c14c90031804d800c6075e003180e0800c600de003182c5800c604520031812c800c604ba0031857c800c60c3e00318358800c60c7e003183cc800c6163a0031844a800c6074a003185f7800c6086a00318230800c614260031842882a3a000b00230002c0004000b00030002c01bc000b021b0002c303c000b0bf50002c085c000b0c190002c0084000b058b0002c1b34000b00670002c230c000b0af90002c28cc000b07270002c0e6c000b02e70002c1cc4000b07190002c0f44000b03990002c0e44000b039d0002c190c000b06330002c0e7c000b053d0002c0014006307c50018c012c0063004305ba400161832000580008001600de000582c58001615f20005839880016073200058358800160f32000581d280016181e00058519800160e4e000581cd800160f820005812e800160136000581d7800160c7e0005844a80016118600058033800160e3200058321800160a7a000583e480016073a000584e3800160f7600058195800160382000583f0800160742000581148001604b20005812d8001617ea00058166800160e26000585cb800160f8600058018800160fae0005814c8001606760005801a8001600760005801e8001609420005835f8001607160005824880016098200058002800fe03a603b4801ac0b34006b0749001ac1794006b03b7001ac213c07790031857c800c614660031860c800c60e4e003181cd800c6000200318037800c60b1600318398800c6073200318358800c60f820031804d800c6075e00318607800c603820031812c800c60fc2003185cb800c60f86003183cc800c6074a00318022800c604ba0031831f800c6112a00318321800c6073a003184e3800c60f7600318195800c600ce0031838c800c6074200318114800c6081a003185fa800c6059a00318173800c60436003181a3800c617ba003183a1800c600620035801e800d60942003584f6800d607ea003581da800d6041e003581bb800d607f206f68018c0d1c0063025d0018c085c006307490018c3044006303b70018c117c006307d10018c27a4006301a30018c0d4c0899002380008008e0006002380378008e0436002386078008e17ea0023810b8008e1832002380108008e0b16002380358008e00ce0023804d8008e075e002381148008e1186002384f08008e081a0023812e8008e05ce002381758008e15f2002385198008e0752002383de8008e0536002382e68008e0516002385948008e0f62002383d78008e074a002383108008e0c8a002382808008e0f32002381cc8008e072a002381c88008e0046003185a1800c6050e00318025800c600860a5c8011c1c24004703a90011c2ca400470c070150400860136002181d7800860452002184618008613c20021812c8008615f200218519800860e4e002181cd80086081a0021812e800860996002180da80086160e0021840b8008608720021821d800860016002180e080086098e0021800e80086163a00218012800860dfe0021821a800860a0e002181cc8008608c2002185dd800860356002181fe8008608960021828f8008606aa0021845a8008603da0424800ec2be4003b07bb000ec271c003b01d7000ec073c1001000b804d8002e075e000b812c8002e04ba000b857c8002e1772000b85ca8002e0732000b82a58002e072a000b83988002e07d2000b83d58002e0caa000b828082e9200070c190001c0004000708c30001c096400070af90001c28cc000707270001c0e6c000703970001c0e4c0007025d0001c096c00070bf50001c0b3400070c0f0001c000c0017001d0005c15e40017068b0005c0e3c001703910005c304c001703950005c0e640017000b0010c00840047025f0011c23dc00470bd70011c0d14004700230018c016c00630bd10018c1724006303810018c0dfc006306cf0018c1ac4006307a70018c280c0063023d0018c18740cc9) (ReplayFast.packedGroup 3 0x25d001bc0ebc006f06b1001bc18fc006f0895001bc15e4006f038f001bc304c006f01c1001bc1f84006f0045001bc190c006f06cd001bc0e5c006f0393001bc2c04006f0229001bc0964006f0713001bc0604006f00370025c1f5c009702750025c284c0097014f0025c010c009703490025c15b40097084f0025c2004009703b70025c011c0097004f0025c1d840785004780f9813220087033b0021c06ec008701d30021c18140c110037857c800de000a00378607800de0002003782bc800de071e00378609800de007e0037860c800de00060037804d800de075e00378345800de0722003781ca800de073200378037800de0b1600378358800de0c3e003784f0800de04ee003780e0800de0fc2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3001bc026c006f0af9001bc00fc006f021b001bc303c006f0bf5001bc085c006f0c19001bc1034006f0005001bc1a2c006f0391001bc0e54006f0399001bc01bc006f09e1001bc09dc006f0031001bc1d34006f0a33001bc1c9c006f039b001bc1eec006f032b001bc09b4006f039d001bc0e7c006f058b001bc187c006f0633001bc0efc006f) (ReplayFast.packedGroup 0 0x1bc0004006f))))
def a17 : List (Nat × Nat) := [(1,0x4101f00ec06001d), (2,0x4101f00ec03a011), (5,0x1c507f03f01e20d00408104062011), (14,0x63607883b41d20e40570104062011), (16,0x1cfccba1c507f03c41a00cf05802040e0041), (17,0x6362e883c41da0e907202b8082031), (24,0x32e87141fe0f007082e815e09c04c0204082031), (26,0x5f80e283fc19e0af04f80c4058028), (27,0x9f02080f807601d), (31,0xf102080f807601d), (33,0x2000ff07c83841920b605802b81520a4), (35,0x3fc1d60e106d833c19a09a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5860c80016075e0005812c80016081a0005812e8001604b60005860780016006e0005853980016007600058322800160332000580ce8001607d2000580028012e152e004b82a58012e0396004b84568012e066a0384801dc00dc00770399001dc0e5400770391001dc30640077040d001dc000c00770a73001dc000400770099001dc00fc0077002d001dc2784007703a9001dc147c007703fd001dc0e8c007703af001dc0254007708c3001dc09640077025d001dc096c00770bf5001dc0b34007702e7001dc303c007702eb001dc28cc0077004b001dc001400770235001dc06c400770895001dc06bc007708df001dc140400770931001dc234c0077053d001dc0fa4007705ff001dc02e40077013f001dc15fc0077054b001dc1bec00770949001dc1d14007702fb001dc08ec007709df01e3400b613c2002d85db800b6027e002d809e80aba000b00370002c0e64000b03950002c0e44000b0c190002c1034000b00030002c29cc000b0c0f0002c0004000b00990002c0ebc000b01c30002c00fc000b00950002c230c000b09e10002c0964000b0bf50002c0014005b0c150016c24c4005b0b690016c22b4005b0a970016c1a94005b04af0016c08ec005b01c90016c06ec005b09690016c1cf4005b046b0016c1dec09f10005860c80016000200058001800160132000581d780016000a002d80a1800b6181e002d80e1800b6012a002d8117800b61186002d812c800b617ea002d8166800b605ce002d8519800b6005a003b82a5800ee07d2003b8310800ee0d82003b832b800ee0a7a003b801d8013e0bfe004f837d8013e0afe004f811d8013e042a004f817d8013e09c2004f82248013e0cc6004f827d8013e043205a88016c3064005b040d0016c000c005b00370016c29cc005b0c0f0016c0004005b00990016c0ebc005b01c30016c2784005b03a90016c00fc005b00950016c230c005b025b0016c2fd4005b02cd0016c0b9c005b0a330016c244c005b08ad0016c0394005b04af0016c17fc005b00b90016c08ec005b002d023b4012e000a004b860c8012e0002004b80018012e0132004b81d78012e100e004b82068012e006e004b85398012e0286004b86078012e0386004b84f08012e0752004b828f8012e07fa004b801f8012e012a004b81178012e1186004b812c8012e04ba004b812d8012e17ea004b81668012e05ce004b85198012e0336004b832a8012e0696004b80cb8012e032a004b81a78012e0e4a004b81f48012e12ce004b846f8012e0a7a004b82ff8012e0a96004b83b48012e0afe004b84568012e076e004b810a8012e066a004b82b78012e0892004b8194812e2006f0c0f001bc3064006f0001001bc000c006f0099001bc0ebc006f01c3001bc0014006f09e1001bc0ea4006f051f001bc0ff4006f003f001bc0234006f022f001bc0964006f0af9001bc28cc006f0727001bc0e6c006f025d001bc0e74006f061f001bc1ac4006f063f001bc1e64006f039f001bc201c006f0895001bc2174006f03a5001bc2e54006f08ad001bc00dc009706a50025c2224009703910025c0f4c00970bed0025c2e7c009704af0025c115c009701c90025c06ec0097046b04b4400160002000584f08001607520005828f8001607fa0005860c8001600060005804c80016075e000582068001615f200058519800160e4e0005812e80016181e0005853580016131e000580028012e0c3e004b835882252007f0c19001fc0004007f0003001fc0264007f03af001fc08bc007f0259001fc1034007f0af9001fc28cc007f0727001fc0974007f0c0f001fc06d4007f003f0025c0704009704c70025c077c009708c90025c257c0097095d0025c00940c79003f860c800fe0002003f8001800fe0132003f81d7800fe181e003f80da800fe012a003f84f0800fe081a003f81d4800fe0a3e003f81fe800fe000a003f801f8012e114e004b85d382eb2007f0c19001fc0004007f0003001fc0264007f03af001fc303c007f01b5001fc0014007f0095001fc1034007f025d001fc2fd4007f02eb001fc28cc007f01c3001fc00fc009703990025c29cc009703950025c0ad400970b630025c2d84009704f70025c13e40097003b0025c0154009707f70025c01f40d71003f860c800fe0002003f8001800fe0132003f81d7800fe181e003f80da800fe04b2003f812e800fe0806003f8002800fe03c6003f8464800fe13c2003f81d4800fe0a3e003f81fe800fe049a003f804a800fe1186003f812d800fe17ea003f8519800fe0c7e003f83cc800fe174a003f81d2800fe172a003f8010800fe02b2003f801b800fe0b7e003f838d800fe0f12003f849b8156a006f0c19001bc0004006f08c3001bc191c006f0643001bc0e74006f0003001bc0254006f0259001bc2fd4006f02cd001bc0b9c006f0c0f001bc28cc006f0b0b001bc14f4006f05ff001bc00ec006f06fb001bc3044006f023b022f400160002000584f08001607520005828f8001607fa0005860c8001600060005804c80016075e0005804780016012a000584618001604b20005857c80016146600058393800160736000582068001617ea000581668001605ce00058607800160fce00058535800160b8a000580e180016073a00058358800160c8600058323800160f3200058585800160a7a000582ff80016074a0005801d800160df6000585ca8001618220005811d8117a00070c190001c0004000708c30001c2784000702590001c2be400070a330001c1c9c0007039b0001c0e5c000703930001c10340007025d0001c2fd4000702cd0001c085c00070c0f0001c086c000700030002c01bc000b009b0002c0ebc000b0005001bc1a2c006f0391001bc0e54006f0399001bc0e74006f039f001bc00fc006f0261001bc0994006f06cd001bc162c006f0277001bc19ec006f061f001bc1ac4006f0643001bc18fc006f0633001bc0704006f0031001bc2254006f026d001bc21d4006f00370025c1724009704350025c1974009704610025c08f40cc9) (ReplayFast.packedGroup 3 0x4b80e08012e045e004b812c8012e101e004b801b8012e0076004b84af8012e008a004b85398012e074a0798801dc09640077022f001dc10cc00770655001dc0fa40077054b001dc187c00770a73001dc2ccc007701e903eb400de03820037812c800de101e00378218800de07fa003782c5800de173a0037828f800de027e003783b680ec2000b003f0002c3064000b00010002c000c000b00990002c0ebc000b09e10002c0964000b040d0002c0974000b0bf50002c085c000b0c0f0002c086c000b0af90002c0ea4000b051f0002c0ff4000b0005001bc229c006f0435001bc29c4006f061f001bc18fc006f0799001bc26ec006f08ad01d2400160002000580018001601320005801f80016005a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x580008001600060005804c80016075e0005812c80016081a0005812e80016181e0005801f80016000a005580e0801560096005583228015607d2005582a580156009e005583588015614e6005585358015614f2005580f280156175e07d68027c0964009f03fd0027c162c009f0b9d0027c147c009f013f0027c1f7c0761004b804c8012e075e) (ReplayFast.packedGroup 0 0x161832))))
def a18 : List (Nat × Nat) := [(1,0x2080f807601d), (2,0x2080ec03a011), (22,0x3f81f80f00600204082011), (27,0x6b107f83c01c80e106782f8102041), (29,0x1ac038a0ff07803b81bc0d505d020408203f), (37,0x1c507f83c01c80e105d020408203f), (39,0x35887141fe0f00728384102041)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3002bc034400af0a7f0392401560002005581d58015604b60055812e80156032e005580ca80156143e0055832a80156146600558335801560dea0055823c80156077a005580048015609da0055829f801560186005584b4801560b3e09c28003c0014000f03990003c0e54000f00010003c0eac000f025d0003c2be4000f04130003c001c00ab0229002ac1cc400ab0a3903994001e0002000780028001e09e6000781968001e02f2000783818001e0732000781ca8001e07560007812d8001e04ba000784d08001e04be000781758001e04360007857c8001e1466000781be8001e0152000780528001e015e0007800380156100a0055840180156028e005580018015604120055826d8015608420055850f80156009a00558113801560286005585b18015616c2005582248015609f20055827b8015604320055816a80156127600558292801560b5e005582908015610fe05368026c13bc009b001b00264000e102e000381d58000e04ba000381fd8000a009b00010026c0eac009b04130026c0974009b021b0026c2be4009b0a330026c1084009b03210026c0c7c009b09f10026c0ccc009b090d02204001e0002000781d58001e04b60007812e8001e04be000785198001e06fa0007809c8001e014a000782798001e0e72000781a68001e032e000780ca8001e069e0007850b8001e04aa00078003801360be2004d80698013601a2004d8246825a2000f00010003c0eac000f025b0003c0974000f01970003c0654000f0a1f0003c28cc000f037d0003c0294000f03990003c0e54000f04f30003c1bd4000f066b0003c1d64000f03bd0003c13e4000f04ed0003c20f4000f0007027b400160e72000580008001607560005812d8001604ba000584d08001604be00058175800161466000581ce80016120e000581cf80016000a004d81fe8013617be004d82bb801360a3e004d85908013602020b1e8002c0004000b03ab0002c096c000b025d0002c2684000b025f0002c2be4000b0a330002c1c9c000b021b0002c18fc000b00050026c013400ab003f002ac08a400ab0859002ac0f2c00ab0395002ac1ccc00ab0b4503d5401360002004d81d5801360c3e004d812e801360c7e004d81fd80136073a004d81cf8013604b6004d84d08013604be004d840b8013615f2004d8519801360e4e004d810d8013602fa004d8001801360102004d81e58013606fa004d85f480136072a004d8052801360202004d828f801360722004d858f82fea000b00010002c0eac000b061f0002c0974000b063f0002c0fec000b01dd0002c096c000b09a10002c097c000b08170002c2be4000b0a330002c1c9c000b039b0002c086c000b00050026c0f2c009b00030026c00fc009b02290026c1eec009b09c70026c0cac009b03e303fe400fe0002003f81d5800fe0c66003f8324800fe073a003f81cf800fe0e72003f857c800fe1466003f8393800fe0736003f81be800fe17d2003f8052800fe0202003f809c800fe082e003f828f800fe163e003f8472800fe1402003f85fd800fe0ae6003f81c8800fe159e03d28002c0e74000b039f0002c0004000b03ab0002c2be4000b0a330002c0e54000b07310002c0e44000b037d0002c2fa4000b00a50002c0404000b051f0002c2c7c17f5000381d58000e0826000383898000e100a000381968000e0eaa000380bc8000e06820003822e8000e0e06000380a28000e0666000382a98000e1006000383da8000e0cee000380cf8000e1002000380d68000e03e2000381b28059a00030af90000c28cc00030c0f0000c30640003025d0000c1c9c0003040d0000c0e6c000303970000c0e4c000300010001c0964000700030002c08bc000b00910002c0234000b00990002c0ebc000b0005001fc15e4007f068b001fc1724007f0411001fc0e3c007f0391001fc070c007f0c13001fc29b4007f003f0026c0794009b04330026c2ccc009b01e90026c1f5c009b01b50026c131c009b08c90012400fe15f2003f8002800fe0d16003f81c8800fe072a003f81cc800fe1466003f860c800fe0e4e003f8206800fe0006003f8536800fe0af2003f81c7800fe1826003f8607800fe0002003f804c800fe075e003f81cd800fe072e003f81c9800fe0122003f82e4800fe0386003f8046800fe0822003f8117800fe13c2003f812c800fe04ba003f81d4800fe1266003f853a800fe0a3e003f8531800fe07fa003f830f800fe112a003f841a800fe007e004d845680136106e004d81b380136173e004d82578013608ae004d80e4801360376004d823580d22007f0c0f001fc2be4007f0a33001fc3064007f0727001fc0014007f068b001fc0e44007f0395001fc000c007f040d001fc24cc007f025d001fc0004007f0099001fc0ebc007f0a75001fc0e64007f09e1001fc0ea4007f051f001fc0ff4007f061f001fc2254007f0633001fc190c007f0a6d001fc201c007f08e7001fc0e74007f039f001fc0e6c007f0397001fc0e4c007f0091001fc1724007f0143001fc15e4007f038f001fc304c007f01c3001fc0234007f0411001fc0254007f022f001fc0964007f0bf5001fc0b34007f02e7001fc085c007f021b001fc2d8c007f0b61001fc09ac007f06e9001fc2924007f03b7001fc00f4007f003f0026c0ddc009b0b470026c22dc009b02790026c216c009b04cd0026c139c11ad003f8519800fe17ea003f8173800fe059a003f857c800fe1832003f8393800fe0736003f81cb800fe0002003f8001800fe012a003f8002800fe0d16003f84f0800fe0752003f8473800fe0722003f81ca800fe0732003f828f800fe07fa003f8321800fe0132003f81d7800fe0726003f8048800fe0b92003f8206800fe14da003f8046800fe0822003f85b1800fe04ba003f85b0800fe04d6003f8374800fe1492003f801e800fe04ce003f82c3800fe0286003f8117800fe181e003f8175800fe04e2003f826b800fe0432003f803e800fe08ce003f857a800fe042a003f802b811ca007b003d001fc0134148d) (ReplayFast.packedGroup 3 0x6382788018e05c6006382798018e04b60063812e8018e04be0063810d8018e15f2006385198018e10aa0063822e8018e0292006382248018e029a0063833b8018e1006006380cf8018e00b6006383858018e0a660063810f8018e0c16006380a0810aa00b7020b002dc02c400b700a5002dc1afc00b7053b002dc143c00b7079d002dc083400b7021f02154016605d6005980008016607560059812d8016604ba0059812f8016614660059817180166013e005980528016600360059847d801660152005983ac80166127600598067801660e160ac6802bc0bac00af0001002bc0eac00af025b002bc097400af025f002bc28cc00af02e3002bc027c00af0101002bc029400af0055002bc17c400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f8171801be0002006f81d5801be04ba006f812d801be05d6006f81fd801be00ca006f8390801be09ee006f8067801be021e006f85a982d0200cb015f0032c0cac00cb03e303fe4018e0e26006381cc8018e072a006381c88018e0162006380008018e0756006384d08018e09de0063800d8018e0dbe0063833e8018e071e006384028018e0166) (ReplayFast.packedGroup 1 0x6f81ca801be0722006f8058801be09de006f800d801be0dbe006f833e801be071e006f8052801be1466006f8335801be0166006f8056801be09e2))))
def a19 : List (Nat × Nat) := [(0,0x10407601d), (1,0x1fa0f107203801a80cf06002ec16e09f04e024010803a), (2,0xcba10107f03f41e20e4070033c13e08002080f803a011), (3,0x1ac02020fe07e83c41c80e006782dc13e08002080f803a011), (30,0x5fa2e8955023a0ac05400e006002000c8050014004), (31,0x35819742020fe07e83c41c00c005b020009e04101f00c003a011), (38,0xd60634088035c17c0b705902b812c085027810403a011), (42,0x35817402c011007f03801aa0c0040013c08203e018007402200e), (43,0x1ac0ba00fe07c03801aa0cf040013c08203e01b80c003a011), (44,0x2bf033c10004f02080f806e03001780b403a011), (45,0x15502820cf063025811c087027811407c030017808003a011), (49,0x19702820e006a033c17c0b6057027c10804101f00c003a011), (50,0xfd07883b01c80d006782ec15a0a9), (55,0x18d02820fd07883b01c80d406782ec16c0ae056821009e04101f00c003a011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66b003ec201400fb0391003ec096c00fb025d003ec097c00fb02eb003ec086c00fb0af9003ec1c4c00fb0835003ec117400fb0149003ec0ccc00fb0553003ec059400fb07b5003ec19dc00fb0323003ec200400fb075b003ec016c00fb0247003ec2d4c09ed00798519801e606fa00798080801e6014a00798000801e607560079812d801e60caa0079802a801e616d605f08003c28cc000f037d0003c04e4000f01010003c0294000f00010003c0eac000f025b0003c0e74000f06490003c18cc000f0be90003c2c2c000f039f0003c147c000f0b790003c2b94000f04d101d3400160002000581d58001604b60005812e8001613420005812f80016049a00058175800161466000580028001e000e007981fe801e60aee0079828f801e601c6007981d4801e601ee00798037801e604520079802b801e61642007981cc801e602020079834b801e606e20079830d801e601e20077802482c4200df05770037c0ff400df051f0037c0ea400df00f70037c038c00df00010037c0eac00df025b0037c097400df025f0037c28cc00df037d0037c2f7c00df0b350037c1a8c00df04ad0037c029400df01010037c04e400df06a50037c08f400df00ef0037c2a1400df04050037c145c00df02f90037c123c00df03890037c034c00df02550037c1d6400df04690037c109c00df01d901464001e000a0007840b8001e0002000781d58001e000e006f8114801be00ae006f823d801be0732006f8329801be0c3e08b08003c0014000f00010003c0eac000f025b0003c0974000f09a10003c097c000f08170003c0bac000f021b0003c2be4000f0a330003c0df4000f00a90003c0294000f00af0003c0404000f01390003c001c00df03990037c13cc00df03950037c0e4400df006f003bc089c00ef0143003bc05ec00ef0535003bc13e400ef000d003bc14a400ef07f5003bc24ec00ef050f003bc19f400ef038f003bc1c2c00ef053d003bc23f400ef053b003bc015400ef03e9003bc038c00ef00cd003bc033c00ef03c9003bc105c00ef051f003bc239400ef048f003bc094400ef0071003bc000c00ef082d003bc13c400ef09ef003bc29fc00ef033d003bc22cc09850071826d801c608420a1e8037c001c00df03990037c0e5400df03910037c000400df04f30037c0eac00df025b0037c097400df09a10037c097c00df0a330037c0df400df01010037c02c400df00a50037c13bc00df001b0037c1b7c00df00550037c19f400df038f0037c013400df04f10037c01bc00e300590038c076c09f1004d8000801360756004d84d08013609de004d800d8013604b6004d812e8013604be004d810d8013615f2004d851980136065a004d80bc801360006004d8381801360842004d84f8801361006004d80a280132000f00010003c0eac000f025b0003c0974000f09a10003c097c000f0a330003c0df4000f01390003c0404000f00af0003c0294000f00050003c2be4000f07270003c0bac000f039d0003c241c000f061f0003c18fc000f06490003c18cc000f0be90003c2c2c000f039f0003c2014000f07130003c0fec000f051f0003c0ea4000f05730003c146c000f08150003c0f9c000f048f0003c001c00e30ba50038c01c400ef03cb003bc0e5400ef0391003bc13dc00ef0bfb003bc0b9400ef0b35003bc2b2c00ef0ac9003bc2f6c076100718000801c6075600718324801c613420071828f801c60752007181f3801c60c66007181ce801c6073e007182b9801c60c7e00718389801c60c3e00718402801c604b60071812e801c604be0071840b801c615f200718519801c60e4e007181cd801c605d60071810d801c60006007180bd801c610b200718606801c602b20071822e801c617b6007181d8801c614fe0071808b801c607a6007181f8801c609ee0071827c801c605aa087e8003c0e74000f039f0003c0004000f03ab0003c2684000f09070003c096c000f025d0003c097c000f0a330003c0df4000f01010003c0294000f0af90003c1c9c000f00070038c0f2c00e303950038c13bc00e303910038c006c00e30bfb0038c19ac00e306f50038c1e8c00e300c302ad4001e0002000781d58001e0c66000781ce8001e073e000784d08001e04b60007812e8001e04be000785f48001e0a3e000781d48001e0ae6000785198001e06fa0007809c8001e0c920007828d8001e102a000781f38001e091a0007812a8001e0c7e000783898001e0c3e000784028001e120e000780808001e014a000780028001e04360007857c8001e000600078003801c60722007185fd801c6166a00718564801c6077a0071825d80ec2000f00010003c0eac000f06330003c0e74000f039f0003c0ea4000f05730003c0294000f0b0b0003c241c000f025b0003c0974000f025f0003c2be4000f0a330003c1c9c000f039b0003c0bac000f03d10003c0f4c000f001b0003c0b8c000f0a7f0003c2cb4000f0bdb0565400160002000581d58001613420005812d800160e72000580028001e07320007802b8001e000e007185ef801c601c60576802bc0e5400af0001002bc0eac00af021b002bc2be400af0229002bc1cc400af0733002bc2d140f55000781758001e0002000781d58001e04b60007812e8001e13420007812f8001e1466000780028001e0732000780038015e09e2005781718015e013e005780578015e014a005780548015e072a005781c88015e09e6005780ee8015e0e720057840b8015e00ae00718037801c6044e007180a1801c602f60071829a801c609f200718006801c60fea0071849d801c60cfa007181c7801c60e1600718584801c60a76007181f4801c601c600718066801c6019e007181e4801c614fe051e8037c0bac00df00010037c0eac00df025b0037c097400df025f0037c28cc00df04f10037c0b8c00df009f0037c02c400df03950037c0e4400df03410037c13bc00df001b0037c1b7c00df067d0037c0e3c00df00590037c13e400df006f0038c146400e305010038c188c00e302230038c2ae40b6d) (ReplayFast.packedGroup 4 0x980008002607560009812d8002604ba000984d08002604be00098002800260cfe0009840b8002605d6000985198002606fa0009805480026014a000980578002602020009809c80026000e000981cc8002609e6000981ca800260722000980048006e044e001b80a18006e02f6001b829a8006e09f2001b80068006e0a52001b83fa8006e1276001b833e8006e071e001b83858006e0a7a001b84e78006e11fa001b829d8006e010a001b81f48006e01c6001b80668006e019e001b84168006e0e76001b81e48006e09ee001b840a8006e082e001b828f8006e0c2a001b84728006e1402001b81d38006e0832001b808b8123a001300010004c0eac001309a10004c096c0013025d0004c097c001300050004c001c001303990004c0e54001303910004c01e4001304f30004c28cc0013037d0004c0404001300b30004c02c4001300ad0004c02940013067f0004c116c001308170004c0bac001304ef0004c006c00130bb10004c1b7c0013066b0004c19f40013038f0004c0214001303fb0004c01f4001304f10004c0b8c001300590004c13e4001300870004c11e4001306f50004c0024011b008b0046c1c84011b04f70046c043c011b0b5302ba4022e02be08408043c038c010f00cd0043c033c010f03c90043c1ad40a3d008582808021609b6008582108021616d6008581de802160aca04ec803ec05e400fb032d003ec000400fb03ab003ec104c00fb00a5003ec268400fb0a33003ec006c00fb))
def a20 : List (Nat × Nat) := [(2,0x7f03f41e20e4070033c13e08002080f803a011), (3,0xd6065d07f03f01c80e0060020009e04101f00c003a011), (4,0x6b007f03c41c80e0067827c10004101f00c003a011), (38,0x35818d02200fd07883901c00d406782ec16e0ae04f810403a011), (43,0x18d01fa0f1067810406201d), (55,0xd6210007f03f41e20e0067820009e04101f00c003a011), (56,0xd601c5042814409e011), (59,0x197438a10007e83c41c80cf05801c0098048), (60,0xd605d007f03f01c00d5060020009e04101f00c003a011), (62,0x2fc05041c80e006a033c1760b704f821008203e01800bc03a011), (66,0x1ac0ba01c50b004401fc0fc070021409e04c018008003a011), (67,0x6ed07f03f01c00cf060014409e04101f00dc060011), (69,0x10007883b81a80d006282b4152084)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f1002ac073400ab035f002ac049c00ab03b5002ac14b400ab0a0f056a40026000a0009840b800260002000981d58002604ba0009812d8002605d6000985198002600120055812f801560402005584d58015600aa008f81cc8023e09e6008f81ca8023e0722008f83408023e011e009780518025e045a009781718025e05d2009781728025e09e2009784828025e09ee009780b48025e044a009780b18025e1352009785bf8025e08f6009782778025e002e009780488025e046a009780d98025e0eb2009784b58025e09da009781548025e01fa00978496823820123043b0048c26fc012301d504004023e072a008f81c88023e0d02008f80008023e0756008f812d8023e04ba008f812f8023e1356008f840b8023e05d6008f85198023e0152008f80528023e0156008f80578023e011e009180488025e012e0099810980266002e009982778026602ba0099856f802660412000e804bc28cc012f02eb004bc0004012f03ab004bc096c012f025d004bc097c012f0395004bc0e44012f0681004bc02a4012f00a5004bc02bc012f008f004bc0244012f00b1004bc02b4012f00ab004bc26ac012f0201004bc205c012f08fb004bc003c012f0bbf004bc214c012f04f9004bc13dc012f0759004bc18d4012f0097004cc270c0ab1009781ca8025e0402009780008025e07560097812e8025e10a60097827b8025e05ca0097840b8025e177e0097827c8025e07f6009781758025e012e009982778026602ba0abc8007c096c001f05010007c136c001f04210007c0254001f09350007c0aac001f000f001f4025e1466009780008025e07560097812d8025e11f60097812e8025e04be009784d58025e04020097840b8025e05d6009785df8025e10a60097827c8025e09ee009780068025e0eb2009783018025e05ca0097816a8025e0c2a0097831a8025e15ce0097830b8025e06120097837281562012303950048c0e44012309ab0048c0804012308170048c0974012309950048c0254012303fb0048c2efc012308530048c13e4012304f70048c0034012307f50048c18540123067d0048c09240123038f0048c1cb4012304ef0048c24ec0123070b0048c005c01210095826d802560842009581de813b2012302010048c205c0123025d0048c2efc012308530048c13e4012304f70048c0034012302d50048c17ec01230ae302ba4023e0156008f80528023e0722008f84d58023e04ba008f812d8023e046e008f832a8023e069a008f80cb8023e032a008f81a78023e1106008f846f8023e09da008f827c8023e077a008f80068023e132a008f801f80aaa00ab0001002ac0eac00ab025b002ac097400ab0009002ac097c00ab09ab002ac080400ab03a1002ac001400ab0817002ac2be400ab0a33002ac1c9c00ab039b002ac0e5c00ab02eb002ac0e7400ab061f002ac190c00ab063f002ac192400ab0633002ac156c00ab0b85002ac0ed400ab039f002ac24e400ab0bbf002ac214c00ab0233002ac003c00ab09f3002ac0fa400ab073b002ac262c00ab03c9002ac028c00ab0417002ac029400ab00ab002ac02b400ab00af002ac239400ab0a01002ac00fc00ab0391002ac0f3400ab03cf002ac1ba400ab03d1002ac21fc00ab07570362400fe0d02003f84e1800fe083a003f82ed800fe08fa003f8244800fe0916003f801782402001300050004c0004001303ab0004c096c0013021b0004c28cc001303ad0004c0df4001300a50004c02ac001301010004c0024007f0395001fc0e44007f0681001fc0064007f0659001fc0154007f06ef001fc2a6c007f0489001fc1474007f002f001fc00fc011f04f30047c0d04011f008d0047c1d64011f04790047c1bd4011f04f90047c00e4011f09010047c0dc4011f09c30047c27ac011f0bcd0047c076c0aad008d8519802360032008d8055802360912008d8017802360432008d828e80236014a008d8000802360756008d812d8023611f6008d832c80236072a008d81c8802360162008d810d802360cae008d807180236019e008d8038802361386008d854e802361222008d81db8023609e2008d82778023602aa008d80bb82a8a007f0001001fc0eac007f03ad001fc1a04007f0019001fc28cc007f037d001fc0294007f0af9001fc086c007f09b3001fc0404007f025b001fc0bac007f039d001fc241c007f0633001fc2a84007f055b001fc0e7c007f06f5001fc030c0f45000985198002606fa0009809c80026014a00098000800260756000981d68002605d6000981cc80026120e00098321800260c92000983198002617d200098585800260b760009828f8002607520009828d80026102a000981f3800260012003f801f80236165e008d85968023600320686801fc04e4007f051b001fc0e74007f039f001fc241c007f0101001fc02ac007f025b001fc086c007f0aa1001fc1a04007f0afb001fc23fc007f07a3001fc27dc007f0019001fc1964007f0791001fc03bc07b900098000800260756000981cc8002617d20009828f80026073a000981cf800261466000981be80026014a000981d68002616160009831980026120e0009857c800260e4e000981e5800260202000981cd80026072e0009812d8002605d60009810d80026007e0009858f800261542000985e2800260e2e0009834380026107a0009800c80026173203cc8002c0004000b03ab0002c0974000b025b0002c0bac000b0a330002c2684000b025f0002c00140013067f0004c0024011b03fd0046c15dc011b051f0046c038c011b03b10046c2dcc011b01010330400260002000981d58002604b60009812e8002613420009812f80026000a0009833f8002608b60009840b8002615f200098004802360452008d800d80236072a008d8398802360e66008d83d5802360286008d82b58023609e6008d830f802360c7e008d81fd8210200370229000dc2be400370a33000dc0eac00370727000dc0e6c0037025d000dc0e64003703cb000dc187c0037063f000dc0fec00370859000dc2b84138d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f81e58023e073a008f84838023e0c3e008f83218023e0c7e008f83248023e0c66008f83cc8023e073e008f81fd8023e109a008f81d28023e07d2008f83658023e00aa008f804f8023e05be008f81748023e0762008f83a28023e0a3e008f859d8023e0f36008f82b98023e16f6008f81e48023e0a7a008f82978023e01fe008f809d8023e17f2008f82468023e0ab6008f81de8023e093a008f80ec8023e0f8e008f82ae8023e01ce008f855281a0200ab039d002ac0e7c00ab0633002ac192400ab03a1002ac093400ab0101002ac04e400ab0b7b002ac147c00ab03a9002ac0ec400ab051b002ac15cc00ab0815002ac0f9c00ab048d002ac123c00ab0251002ac046400ab0117002ac180400ab) (ReplayFast.packedGroup 2 0x33c15dc00cf00010033c0eac00cf025b0033c01bc00cf00e30033c1ce417bd0009800280026102e0009857c80026146600098000800260756000983938002607360009812e8002604b600098175800260012006781148019e114200678033801a600d2006b80358023e00ae008f812f8023e0732))))
def a21 : List (Nat × Nat) := [(2,0x3f81e20e4070033c13e08002080f803a011), (4,0x35803f81fa0f1072038019e08002080f803a011), (7,0x6b02e8071423c11007f038013c085030012007c0300100074022004), (13,0x1ac0c6a100078839019e09f02080e8062011), (31,0x6af2e804782200e004f01fc0c005402280f806002000e8044018004), (42,0x6b032e87142820fe07c03c41d20e4070033c10004f01f008003a011), (51,0x6b107f03f41e20e0067820009e04101f00c003a011), (70,0x35818d02820e006782f017605e028813c08203e018007c03a011), (72,0x2000fd07883b81c80d006602c01580a9), (74,0x6b00e28214098048)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1581cc8005609e6001581ca800560722001583408005600f2001584d98005600320015837780056010a0015832c8005611f60015854d8005609120015800980056002a0039832b800e613d6003985e6800e609f6003983ac815a2002b0681000ac04bc002b0123000ac0404002b0001000ac0eac002b025b000ac0bac002b021b000ac28cc002b03e9000ac2dac002b0a9d000ac0f24002b0a9f000ac105c002b051f000ac0bcc002b02f5000ac2804002b08e5000ac0e9c002b0af3000ac254c15e1001385198004e06fa001380528004e0002001381d58004e075a001380718004e095a0013801c811e20013024d0004c0004001303ab0004c09740013025b0004c0bac00130a330004c0024002703fd0009c15dc0027051f0009c004c002b0229000ac2284002b0057000ac097c002b00e3000ac0e64002b0b21000ac0e74002b0101000ac0e7c002b09f7000ac2fcc002b0b1f000ac03c4002b061b003b4004e0012001381fe8004e0a3e001381d48004e0aee001380028004e0002001381d58004e04ba001381758004e1466001380338004e075a001384d58004e11da001384ca8004e002a001381cc8004e072a001380098023e0146008f83488023e05ca008f81d88023e135204f68009c205c002700150009c0e64002700010009c13cc002703950009c0e44002706810009c222c002700110009c0eac0027025b0009c28cc0027008f004b4004604260011800b800460022001380098026609de009981f98026602ba0ade804bc0294012f08fb00344023e0272008f80578023e01f2008f81008023e07fa008f828f8023e04ae008f80008023e0756008f812e8023e04b6008f80cd8023e069a008f80cb8023e032a008f81a78023e097e008f84418023e051e008f846c8023e0c62008f812a8023e0492008f83f58023e091a008f82f38023e129e008f816b81892002b0001000ac0eac002b0559000ac0804002b03fd000ac147c002b0257000ac0934002b0af9000ac28cc002b0727000ac0e6c002b0397000ac0bac002b0049000ac01dc002b0163000ac0054011f00a30047c2cdc011f0b1304be4005602c6001580b08005602ba001582c1800560b02001581268005615f200158519800560002001581d5800560e4e001581cd80056072e0015812d8005605d60015805680056015e001580358005600de001581c880056079a001581e7800560dd2001581e88005605ca001582f38005610fe0015857180056002a008f81848023e092e008f857480f6a00df01610037c057400df0af90037c28cc00df00010037c0eac00df07270037c0e6c00df025b0037c1a0400df088b0037c005c00df041d0037c1e9400df03d10037c0af400df02e50037c13e400df087f0574401ae0162006b8057801ae014a006b81cb801ae11f6006b8034801ae0722006b81e6801ae079e006b8374801ae07a2006b82f3801ae0612006b8312821f200d301010034c02ac00d306810034c222c00d300f90034c183c0b71) (ReplayFast.packedGroup 4 0x2f810c800be005e00328006c02c4001b00ab0006c0294001b00010006c0eac001b025b0006c0974001b025f0006c26ac001b0a330006c2654001b0b030006c156c001b00950006c0e64001b04f30006c0054001b03fb0006c00e4001b04ef0006c005c001b08fb0006c003400f300f9003cc141400f3048b003cc086400f3002f0019400e6102e00398384800e602ba0ade8019c0854006703950019c0e44006706df0019c1b740067067d0019c0e3c1429000d8000800360756000d812d8003604ba000d812f800361356000d84ca800360ab2000d81f4800360a96000d83ff80036025e000d80808003605d6000d857c800361466000d81d480036071a000d828f800360f36000d8079800360cb6000d8467800360032000d847780036131a000d84d48003613ea000d81bb800361152000d814880036001a00338019800e6130202968019c0e64006703950019c13dc006702d50019c0b94006700ad0019c0004006703ab0019c0bac00670a330019c089c00670aed0019c14e40067061702b04006607d2001982a5800660ffe001981c68006601e6001981d4800660a3e00198097800660246001980558006605d600198519800660e8a001981748006614420019807d800660a1a0019801981222002b025d000ac096c002b0197000ac0654002b03bd02764001e0002000781d58001e04b60007810d8001e15f2000785198001e075a000781be8001e0cfe0007800380056014a00158055800560202))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1781e48005e102a0017820b8005e0a3e001784728005e074e0017801f8005e0bca001783bb8005e0ef2001780838005e0722001781e78005e1212001781708005e0a860017823c8005e07a20017845d8005e0eae0017800b80dd20067012f0019c02c4006700a50019c02a4006703ab0019c09740067025b0019c156c006700950019c1564006703990019c13cc006703e90019c1cec006703950019c0cfc006700390019c0f24006708150019c0e44006704ef0019c105c0067051f0019c1a04006709c30019c005c006708e50019c0e9c006708fb0019c00bc006705db0019c1744006700bf0019c1294006702190019c0954006701310019c23c4144d002f8058800be0156002f8244800be0916) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1780528005e0152001781d08005e102e001781268005e15f2001783938005e0736001781cb8005e073a001785c28005e076a001785188005e073e001781f48005e0e76) (ReplayFast.packedGroup 0 0x5e025e001780568005e0156))))))
def a22 : List (Nat × Nat) := [(3,0x6b007f03f01c80e0060027810004101f00c003a011), (4,0x3f81fa0f1072038019e08002080f803a011), (6,0x1ac02820fe07e03c41c80cf06082000c204101f00c003a011), (8,0xc6855407883b81c80c105d807c02200f), (9,0x30010006102f010407c03000e806c02200e), (10,0x6b00e28354098048), (11,0x358197438a14107f03f01e20e4070033c18a0c104f02000c0054027013409004502080f806002000e8044018004), (12,0xd5e14107f03f01f007e03201840a204101f007c03a00e), (23,0xc6814106082ec0bc03e01d00c005e02000f807401c004), (25,0x6b00a083f81f80f1072038019e0c104f02000c004c02400f807803a018008003a011), (28,0x3c41c80cf06082ec15e084), (52,0xd625d00a0835013c08003f818408a03e010007401c004), (53,0xd626360a0835015c0ac054027810007f030811407c030010007402200e), (55,0xd6265d2e804b02500f106082c413c041018007402200f), (75,0x1ac4ba014106a027810007f030811407c030010007402200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1571 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1571 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1571 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1571 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1571 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1571 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1571 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1571 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1571 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1571 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1571 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1571 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1571 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1571 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1571 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1571 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1571 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1571 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1571 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1571 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1571 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1571 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1571 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1571 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1571 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1571 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1571 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1571 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1571 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1571 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1571 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1571 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1571 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1571 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1571 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1571 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1571 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1571 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1571 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1571 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1571 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1571 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1571 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1571 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1571 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1571 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1571 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1571 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1571 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1571 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1571 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1571 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1571 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1571 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1571 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1571 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1571 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1571 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1571 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1571 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1571 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1571 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1571 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1571 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1571 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1571 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1571 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1571 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1571 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1571 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1571 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1571 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1571 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1571 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1571 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1571 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1571 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1571 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1571 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1571 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1571 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1571 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1571 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1571 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1571 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1571 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1571 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1571 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1571 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1571 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1571 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1571 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1571 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1571 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1571 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1571 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1571 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1571 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1571 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1571 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1571 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1571 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1571 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1571 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1571 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1571 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1571 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1571 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1571 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1571 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1571 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1571 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1571 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1571 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1571 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1571 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1571 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1571 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1571 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1571 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1571 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1571 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1571 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1571 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1571 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1571 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1571 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1571 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1571 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1571 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1571 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1571 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1571 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1571 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1571 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1571 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1571 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1571 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1571 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1571 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1571 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1571 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1571 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1571 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1571 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1571 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1571 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1571 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1571 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1571 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1571 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1571 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1571 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1571 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1571 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1571 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1571 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1571 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1571 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1571 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1571 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1571 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1571 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1571 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1571 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1571 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1571 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1571 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1571 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1571 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1571 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1571 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 57, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1571 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11065) : outRef i%2≠0 → outRef i/2<1571 ∧ newAt (outRef i/2)=i := by
  by_cases he0_86 : i<5504
  · by_cases he0_43 : i<2752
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
      · by_cases he21_32 : i<2048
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
          · by_cases he26_29 : i<1856
            · by_cases he26_27 : i<1728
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
        · by_cases he32_37 : i<2368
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
          · by_cases he37_40 : i<2560
            · by_cases he37_38 : i<2432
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
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · by_cases he41_42 : i<2688
                · have h := routePg41 ⟨i-2624,by omega⟩
                  rw [show 2624+(i-2624)=i by omega] at h
                  exact h
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
    · by_cases he43_64 : i<4096
      · by_cases he43_53 : i<3392
        · by_cases he43_48 : i<3072
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · by_cases he46_47 : i<3008
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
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
        · by_cases he53_58 : i<3712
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
              · by_cases he56_57 : i<3648
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
          · by_cases he58_61 : i<3904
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
      · by_cases he64_75 : i<4800
        · by_cases he64_69 : i<4416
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
          · by_cases he69_72 : i<4608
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
        · by_cases he75_80 : i<5120
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
            · by_cases he77_78 : i<4992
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
          · by_cases he80_83 : i<5312
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
  · by_cases he86_129 : i<8256
    · by_cases he86_107 : i<6848
      · by_cases he86_96 : i<6144
        · by_cases he86_91 : i<5824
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
              · by_cases he94_95 : i<6080
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
        · by_cases he96_101 : i<6464
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
          · by_cases he101_104 : i<6656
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
            · by_cases he104_105 : i<6720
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
      · by_cases he107_118 : i<7552
        · by_cases he107_112 : i<7168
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
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
          · by_cases he112_115 : i<7360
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
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
        · by_cases he118_123 : i<7872
          · by_cases he118_120 : i<7680
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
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
          · by_cases he123_126 : i<8064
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
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
    · by_cases he129_151 : i<9664
      · by_cases he129_140 : i<8960
        · by_cases he129_134 : i<8576
          · by_cases he129_131 : i<8384
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
            · by_cases he131_132 : i<8448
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
          · by_cases he134_137 : i<8768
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
        · by_cases he140_145 : i<9280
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
          · by_cases he145_148 : i<9472
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · by_cases he149_150 : i<9600
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
      · by_cases he151_162 : i<10368
        · by_cases he151_156 : i<9984
          · by_cases he151_153 : i<9792
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
          · by_cases he156_159 : i<10176
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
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
        · by_cases he162_167 : i<10688
          · by_cases he162_164 : i<10496
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
          · by_cases he167_170 : i<10880
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
            · by_cases he170_171 : i<10944
              · have h := routePg170 ⟨i-10880,by omega⟩
                rw [show 10880+(i-10880)=i by omega] at h
                exact h
              · by_cases he171_172 : i<11008
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11065 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11065 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11065 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11065 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11065 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11065 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11065 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11065 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11065 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11065 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11065 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11065 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11065 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11065 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11065 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11065 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11065 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11065 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11065 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11065 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11065 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11065 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11065 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11065 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 35, newAt (1536+i.val)<11065 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1571) : newAt i<11065 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
