import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x964e58242383370cd908a0cd508796b65929604f4107601d43cd46741b206f39682591960093d964257f31783292d403252d2c3232d24b4895f8ac225281c824f02a30fa84f113bc4f013a04e706981a50bd82f50f943e60f843e00424108041c2e70b982a00a8429c0a6c0ff03f819c else (if page < 2 then 0x5a20c8e31fd61d5bf0c8c5ce56182b9caf72b995cc5be17181f547d81f4c7da1f5e58813743fe555433f57955cd07981e35578d59358d1cf35a91d8356132197325b1965a58550c4b5a425cb5597565844d249023c749533d1094d1da47771e525ca96fe5af968e594960cf3a96ba5a2 else 0x983a60697ee5eb97965de97525c896e65ac967658d984a60d97765d3971e5b896ae59c9631441513d44e514d74198325e9978e5dc974a5c696de5aa966e58b4d613574d9936a5c7d7e347a91e844fd14244f514b4129053980a5f8979e5e1976a5d097125b596a25999624e3e35ecd7a)) else (if page < 5 then (if page < 4 then 0x918557355c9a7b836a0dc83962a17f693f7501d3fb518146651754687af92f54de537d4dd9380874e1e8896e23770a6235709223287fdb988675b088679b068659f07746dea17fd9fee7fddc117041ff3703dff07fbdedc7b3dedd6baded46ba9ed17b41d206861b946831ac09852613 else 0x3650c912d88afc256c8db14544020d042ba07a0158959a56e8ee23c48ede3c394423498d4a3488d462fd938227e8a424c28a324c0956a214887e48f83fa0fd825609f8249fbd920647b931a47e9299d0a598565259316b972c1caf9141cad9131c3070be49770b64946e864416c36463) else (if page < 6 then 0x2f30bcb2f28bc92f18bc52f10ba72e64b8c2da89f827dc9f527c09cd27089b1264085817545d4174c5d217385cd170c5b4169859616205691538534147243d551589a61cd86f614d84e60e98015fc17e45e9975e5d317425ccd705589d5ed561d4dc4a6520a454509f4178f523bece59 else 0x728145044010d04281050400106990d50e543550c542d4fd53bd4ee53ad4ea53a54e4538d4de4f293c84b312b145d517445cd17245bd16e45b516543490d143410cc432d0ca42e90a73eccfb23ec4fae3eb0fa63e1cf643a5ce9133accea33a4ce83394ce43388cd93340cc332d4ca3))) else (if page < 10 then (if page < 8 then 0x69a5a3d6871a106839a0b681dac56845a025c0d7025f1584a60f909d42717f83d397de5f70b602d7973b57a095a560c9585c6558231ed13731cd41331d91322b84ad04c78ad940e88da3be88cf52553c14ab52a83bb8144050cee939cc12d04ac8c804a88c620d882c20ac3280bc01db else (if page < 9 then 0x990664098fa63b98ea63998e263500d1cf71261c5d2c808e991f0e0726c94c157064f695b223e890a49c869a51891adee994124fe915e45693b64f067e208589d238e81d226e7e91f8e7e6a2017a2a38085ca37b8c2630569a1a6785a5ea268f1e9e68ede9b6fedbe86f99b096b11abb else 0x51a93ba8a10b223ed13cb45d84a84162218588664627e5a00543e18874058ca389c02e30a416d4c89c6d5204d6e99116948ba9bd1399801022e08b922c88af00011ab43e0fde54e966928b17bd5ef17375bd56f458317f35fc805c56ed86161b153d597e38b503a3184c618986222642)) else (if page < 12 then (if page < 11 then 0x8b6834e08c837c07fdb3779f9c46711629382c5ec984c24da08f1d3190363dc82c218b751d5776da5c8e5d0e3dd91cc26e5c91ccf73d03c66dc1b2e8b9e2eb8dc5b3374f1ccc6301ab46d25c6f85558c9632da81021d68a094142a452664d3b464384e09e7b79bc5c2023a4aa526e30c else 0x3de53cc4f34b0d5b7a3c84740b3112d81e26a0e22f51e8245049939c0d300f824c01922300b4106346d844ea28286324b84edd04687560628c5e3866a764ea5af8dc649f468e2aa037f73382835d454c652104a738116c03834e020ecc3b109893a907d94bc52f844e12784b708401f5) else (if page < 13 then 0xe017910e1c28602b46b70a155a56901cd9098466c2ade64b701079601c8287022436e5eac73b5a5c07502201207c75bd67240115219d843993862558f92a387b07355b7c34d122567c5c9c48a379c48d5110dc407bdf0f5ba0c48458d53b56f166a58350fa3f8173854f131446b56e5 else 0x2c310633c2971c2c0626f7c445d71500b7a260d17853b0ea908ac4540e441f2373c332408d3300448ebf2514e5f31b542e0c388a0059448e10d8457099903f0c34ed26459c58082d67d6948254045c31a0cbd7ac36226473a9886851ecaa2089cc015400bcd44d02703d20f474260adf)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x5f3815b6a1a4f96a14de4857439b5c219f75f3caf6612c11629d51fb7bec4d647f08be128a4f855254152ab97b11ccd1db094442a2ca83473094c2f1e840b0372cef609683a60e506e11e811161c2c77837281eb24384eb1a3c3980e5824837b01ce1b30679418820f514062650f4884 else (if page < 16 then 0x36913418ba15d538197a810f5fed35c4751118c0774bd82cb1081bfa5c240e84794809239a0f45b9a40991c097f479847f38301250c5c6065394fb528b8d212ff4bce33b080a39c0e7162ba1604fb5ae218f58457155c8f08f54d3365843e2110df71dc446e2bba2d0074a46f3c2c212 else 0xc8106d888d024878020c1d68b03239ce455119c644744c53509dcc771813f266fe27865c917727e99116a4c82a644d8a54cec15c7addb3d59cd4b64b8949e52e94b43d2c2050834c8367f9fbe88b17d53bf08fa712819f1ea1b784ce935908b8737738622a4e5970f22043a51c4d510)) else (if page < 19 then (if page < 18 then 0x248d61a3820e0a037442229c987210306801c6825721c04424c9c69d505817b47698e82c2c3900e4cd4d7d94afb224c6891d551d950cc6f604b8f094bb5c0959ed13b06ea02185643044d546997c5480b03444814d2007b20500b212d474e23a0e3147846cd05992951f392930e68f1f else 0x95519f387e99eb661a195935583c94fe4c984064fb83ee4e594f812206cce4f4abe6518d419a91bd06f01a302d65d017b042d106a87d93a019bd49918844537eed448039878d6344b7408882bd255570e0d215380cc0adc1958964677d81b8bfdc7c991599f81b806d034066603306ff) else (if page < 20 then 0x69d56606cc85c11cf442f3610a568ff8d692dfc799060c48498ccf830da445235bc06c4e8d6ef63bc91c3c8008d5f20b34693929b92a63a8533008f2c70e463be4e4366a10b8674d9b095ae4ad66907fd594d979899a1d420223ec7c59f4d7d2590466859e266f5e7a8125fc980758ff else 0x8d19d4f7e3c433020e14d088cefd51493bb4e9e0e26b2807452e0ecf534875b6a11561377e3035a582934b98d7080d570b5589c5618343c85e091de2bb54245c4c7e202893a213b828807a473e4088f951b28ea42a4445a5c49d0b5c11ac9715db0a7020d8231497cc5a04d7f07f4b61))) else (if page < 24 then (if page < 22 then 0x3a18ccc0164d8034c984212159e337d00d68c653ef69e19af2abcb070c604b803163257c5daf67a100e579e1a6074b531f7d39ae13b554114dfc0536c8c11d53656176d9c1596fb10b58b70c6b3ffe0ff1ad42c6429837709182c100fca863515d1e4a09d1d4d782bb6a015394ee58b5 else (if page < 23 then 0x880c0a6885e0b31bb9f5f2004d9752b5408660842d1aec6c0566408587615a218d463282e4d2c6934c1565a19cb31407f81b0a0cb1ea46a9737090808c07eb0db4f5d3e10f7d0b0c77c0d0db626cd170c38c21676cc5369521e099527188f86c19de673198467b4e0934e40c437a4c54 else 0x1d9e3c11759f1e7f1a6151a2c91a1c4a1ea666141d4ae9989661d4101bb00a51bbc7f73df04386ae9ab82015c760b1d56e4115c5e386c71e1c1c1241ce9f357e706701b7cdee568196d49f0dea6190b086578ab57c3472965bdf131ca0dfd7c8472d409538350484881e99a5910c4793)) else (if page < 26 then (if page < 25 then 0x7c41f142c9937218f049119e868a5999f124d3533764988ef8978c2d7d2c61509d18ad690c6194fc5303640559c66c43092638abc1a9062b358a1de8610d687f08d671a8ca970eb060a885a1066bee0d38b291c76909af961422ec0c3d43e324011c39062e329913518871fbf79e5e73 else 0x33806165c406610e407e4af07b73814ab64e7c67e03a47ad2504418376caa6639a1c24cc99e841bc05a52819c112c0d5b03046591ac06221dc96595289ce0011c050637d139296179d58fd47c2270c3900bcb33012467c31046fa66421fc59523451b556ff5c02322639d375657d4d8) else (if page < 27 then 0xec86e211102be1c286f71bc473f3e642960c4070e0c1e2cb1c2079c1e407101e3e2af0e906d406f86a605c536105e4d540a786a50891f5563b42bc0b081f168e953e7409fd080dd96e04d164d81699761d91baf59022a334f872265ac22c19b46f27cd841e267caa187c19f587f5918 else 0x995044110984371ae07f61d186c61ad189d807dd071f2c7391d10e441f1565e191c7021d8879a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x9bba6ee1b288501d06294470a6ee1c9065f1de26ee9bb90c0379c4551f300b21b447719bb870d1d7c2da113da469bb88600ef26ee8b1c75e04842382b147621ba50d81f9825c10a4b0a9bb8001387c66c14506d60de5de61d747611cdc13004940a21d8cfe90af08611c6c721048182e else (if page < 2 then 0x10184bb1e7c7f89bb806139146929bb8da31a4c7429bb9a040e9e2919bb87460e8046d607c73f6020d9f77317db0f947aa35cda54198c0990aa8d53367a6ee9bb87b5110ce7068266ee9bb90029bb8754110871866b472b1d826ee0f8c75112426ee9bba6ee02826ee9bb89b09bba6ee else 0x4287221c98728776a6ee9bb87279bba6ee9bba6ee9bba6ee8b0a6ee9bba6ee9bba6ee1cb87341e2472c1d2c63a9bba6ee1c826ee9bba6ee9bba6ee9bba6ee12c66ee383e6ee1ef40ae9bb80b51b540a9029472f1c7a6ee395dfe139c485f19cc220029c73341882d69bb86389bba6ee)) else (if page < 5 then (if page < 4 then 0x9bba6ee2fca6ee9bba6ee60a66ee9bb95021e4478e9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee112a6ee9bb84659bb87a59bb80c09bb99259bb8eac9bb89603a1871a12157bc16b09f02c420c41ae54881a50da7194d3a71cd8e935e44480213c4af09c44671204db210dc7251c8e6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee69b26ee6a287449bba6ee1b489e72a5e6ee) else (if page < 6 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee11a26ee9bba6ee9bba6ee9bba6ee9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bb8e89550e6ee9bba6ee9bba6ee9bba6ee9bba6ee9bb87a49bba6ee9bba6ee9bb9d749bba6ee9bba6ee9bba6ee9bba6ee9bba6ee02126ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee))) else (if page < 10 then (if page < 8 then 0x9bba6ee9bba6ee9bba6ee9bba6ee119a6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else (if page < 9 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee3a2e6ee9bba6ee11a66ee9bba6ee9bba6ee9bba6ee11926ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bb87a09bba6ee9bba6ee9bba6ee1e8dcf49bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee018e6ee9bb80859bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bb88179bb95479bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee)) else (if page < 12 then (if page < 11 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bb93189bba6ee9bba6ee9bba6ee9bba6ee1e426ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee772a6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bb86fc9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee) else (if page < 13 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x9bba6ee9bba6ee9bba6ee7eb26ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else (if page < 16 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bb99fe9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee)) else (if page < 19 then (if page < 18 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee) else (if page < 20 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee))) else (if page < 24 then (if page < 22 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else (if page < 23 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee)) else (if page < 26 then (if page < 25 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee) else (if page < 27 then 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee else 0x9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee9bba6ee)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9684665a111d603b01780afb01780ac017ac05a02b005eb01d80b4057d80b405600bec05e02d015ca423f2908cca42239c06e02f013ee02f013801ef014809c00fb80bc052027c202100c80470808403a011c202100f80463e11d8f84663e1118403e01b00bc742331d088e102e808403b6c07601b005db01d807c037d807c03600bb603b00e806fb00e806c0176c03e01d00df601f00e806e32111c20590108066b80dc03e017dc03e017003d701b806402f44062011004d1018804401b44062011007e202f008803e780bc02200f9e01f008803ef00f804401f7804401e007f804401e007bc02200f005fc02200f005e202d0088036680b402200d9a01d0088036d00e804401b3402200d002da0110068017a0110068016d0088034017d0088034017880a402200992029008802648064022009a4032011004d2011004801720110048016480a4012007,0xa580a420a2c09fe09d109a309750948091b090508ef08d908ab087e0851082407f607c8079a0784076e0758072b071506ff06d106a306750648061a05ed05bf0592057c054e052004f304c504970469043b040e03e003b203850358032c02ff02d302a60278024a021d01ef01c201960169013d011000e200b40087005a002e0000) else (if page < 2 then (0xfe06102f813fe81840ba01dc205d0268077e81840ba04dfa06102e8157081740b601dfa06102e816f081740b604df20590248067c81840b2019c20590248067c81840b2049f206102c8157c81840b2057c205102480470814409a011a204d02480470814409e011a204f02680469e111a701b80bc050027812808c00eba04d0228036e814409a045b604f025802f5816c09e04bf206902c8126b813c08e0079e049023801f140ca055022ff01f80bc03ffc07e03700fff01f80dc05ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80de7612d9d847e761199d8447f81ec07e03bbb03d80ec0377607b01d80aeec07602b00dcdc25f37088ff03b80fc06f3603b00f8070037019009802d3605b01d807c03801b80c804d6e07701b805edc0ee037013db80dc04e017c405a029008e202f0148047101780b40232f096cbc2532f08fcbc23b2f08ccbc223880bc05602796847e5a11d,0xabc0a8e0a600a320a0409d609a8097a094c091e08f008c2089408660838080a07dc07ae07800752073c06d806aa067c064e062005f205c4059605670539050b04dd04af048104540426041003fa03e403ce03a003710342031302fd02e702b9025501f101c2019301640137010a00dd00c700b1009b0085006f0059002c00160000) else (0xbf8586fe14fbf8526fe13bbf84defe12fbf84b6fe129bf847efe11dbf8466fe111be85e6fa161be84befa12dbe84a6fa11fbe8476fa119be8447f81ec0b603bfe07b03580efe81ec0d603bfe07d03d80eff81f40f605bbc8586f213bbc84def212fbc84b6f2129bc847ef211dbc8466f2111fe07702b80dfc81dc0ae037f207703380dff81e40ee037fe07903b815ff81e40ee067fe06f02780bf781ac09e02ffa06d02680b7e81b40ca02dda06b02680b7e81b40d602df206902480a7c81a40ca029b0853ec2149b084eec2137b084bec212db084a6c211fb08476c2119b08447081740b2021fe05f027807f0817c09e01f,0x790077a0764074e07380722070c06f606e006ca06b4069e06880672065c06460630061a060405ee05d805c2059405660538050a04dc04c604b0049a0484046e04580442042c0416040003d203a403760348031a02ec02be029002620234020601d801aa017c01660150013a0124010e00f800e200cc00b600a0008a005c002e0000))) else (if page < 5 then (if page < 4 then (0xe7067832418faa0cd0628117541920c5022e6832418a085bf05b82bc13f7e0bb057827efc1760b704fdf82ec16e0affa05f02f01760b2055026af81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afb05d826c077f60bb05580eeec15609b01dfd82f417603bf605f02e016e0b2053025bd817c0b805b829812c036f705b825c06fee0b705380dedc14e09701bfb82e416e037f105882b4153e20b105782a7c41620af056df82ec15e0abeb05d82ac117d60bb05682aebc15a0ab045dd82bc15a0abf107482c4153620a90528226fc16e0af053f382dc14e087e705b82bc14f6e0af053821f9c16e0a9053d0827c13a099a104f826c11fba0a104e8256fc17609f04dd0827c13a09bdb05d827c137b609f04d822eec13e09b045ed82ec13a09bdb04e826c117b609f04e826eec13e09d04ddf82dc13e097a104f826412fae0b704f825edc13e097043eb82dc132097d704c825c10fae09f04c825edc13e09904be782bc13e08fad04e823410b920a904c8226a4132089042d48264112087bf85f6fe179,0xc780c490c1a0beb0bbc0b8d0b5e0b2f0b000aaa0a5409fe09a80979094a091b08ec08960840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301a401750146011700e800b9008a005b002c00160000) else (0x4f807e7403b3601b9900ccb805e5402b1e00f8d006c5802e240130e00785002c041fa0f9078c041fe0fb07bff83ec1b60bbff07d83ac177fa0fb06d82eff41f60eb05dfc83dc1d20d9ff07b835c16ffe0f707382dfe41ee0d705bfc83dc1ce0b78083c41da0b1f107683a41a3e20ed06682b7f41e20ed056fe83c41da0cdf107683ac15be20ed0758337f41e20ed075f883a41920a9f1074839c153e20e90738327fc1be0cf04ff0837c19e09ffd06e833413bfa0dd06a8277741aa0cd04efc8364192099f10708344193e20d10668327c41c20d1067f8834419e0c9f1068833c19bdc0de068033c1940c60477703781a00cf065031809ddc0de068033c19408e0277703781a00cf063023809dbe0cf065813fb419a0c5046ee833418a08ded06e833418b9a0cb0628237b419a0cb062f5833c19608bdb067832c117d60db067832f3c19a0cb045f5833c19a0cbe90648314113d20c906383175c19e0c7043f3835c1920c7,0xb270b120afd0ae80ad30abe0aa90a940a7f0a6a0a550a400a2b09fb09cb099c096d093e090f08e008b108820853082407f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903c3036d031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x1fc0c004e01f808001cfc06002700f804000e7c030013807802000730013807302000733818009c0270100039980c004e013008001cc8060027009004000e6002b813804001700730015809c02000b0039800a804e010005001cc004f027008001e00e7f030013007e0200063f018009803e0100031f00c004c01e0080018cc060026009804000c6002b813004001700630015809802000b0031800a804c0100050018c004f026008001e00c67030009c040009ff030012007e0200043f018009003e0100021f00c004801e0080010c004801cc080010cc060024009804000864030012004802000430017409002000e8021800ae048010005c010c0056024008002c0086002a012004001400430012004001180430013c09002000780218009c0480100038010c004c0240080018008600240080013008714189c50227f81ffec0f7f2079f703bfa81d7c40e3da06de9034f3819f840c3be05fdd02eed816f640b3aa055cd026e5812f1c08f7e03fb1018d780beb405b5602ba9014d3809e9404b42021,0xc1d0bd40b8b0b420b060abd0a740a2b09e209990950090708be0875082c07e3079a0751070806bf0683063a05f105a8056c052304da0491044803ff03b6037a033102e8029f0263024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x9c02e0078a025002c5006801650068016a00d002c50048016a009002d8017611abff81f80c003f01f0081fc0f806001f80f0040fc07c03000f80780207f03000fc0730207e038018007c0300103f019c0c003e0138081f00ce06001e009c040fe06603000fc04c0207e033018007c0260103e01980c003c0130081fc0c806001f8090040fc06403000f804802067032018004e0240103f81800ba03f0100075f00c005d01e008003afe06002d80fc04001b6002e816c04001d00dbf81800ae03f010005df80c005701f008002ef806002b80f00400176002b80e604001767030015c04e02000bb301800ae026010005d900c0057012008002ec005d02b808003a0177f030015807e02000b3f01800ac03e0100059f00c005601e008002cce06002b009c04001666030015804c02000b3201800ac0240100059800b6056010006c02cc005702b008002e0167f030015007e02000a3f01800a803e0100051f00c005401e0080028ce06002a009c04001464030015004802000a3001740a802000e8051800ae054010005c028c005602a008002c0147f03000fc040011e7030009c040011ff030013c07e020007bf018009e03e010003df00c004f01e008001ec004f01cc08001ece060027809c04000f66030013c04c020007b2018009e024010003d800ba04f010007401ec005b027808003600f6002b813c040017007b0015809e02000b003d800a804f010005001e,0x10781058103710160ff60fd70fb60f970f860f6e0f250edc0e930e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340aeb0aa20a590a1009c7098b094208f908b00867081e07d5078c074306fa06b10668061f05d6058d054404fb04b20469042003d7039b035f031602cd0284024801ff01b6016d012400db009200490000)))) else (if page < 10 then (if page < 8 then (0x62829410b8a095042e2823410b8a089042d2822410b2a089042c6822410b160878b042c38217e81d40abe40ea055f2075032fd03c81d7b81cfd81ac057bc0d602bf606f035f7033809fb81a40cfbc0d2067f605b00ddd02d806fd81740b7740b604bee05700bf702b811ec815c02fdc0b2057b2057023fd01e8077e80f405be80b403bf407a03bf407601df407602df203900cf202900cf901c80df901b8067901b80a7a8057a8096500af501ef501cf5019f6037019e50168096d012801690128016d01480967011d500a8017a015002d500c80572015002f4032015d804ee013a804eb00d802e580340171c04e007,0x77b07590737071506f306d106af068d06780663064e062d060c05eb05ca05b60595057405530532051104f004cf04ae048d046c044b042a040903e803c703a60385036503440324030402e302c302a202820262024e023a0227021301ff01eb01cb01aa018a016a014a0137011600f700d600b70098008600740062004200210000) else (if page < 9 then (0xd5c687d1065fd0c65dc6c5fbc685f9bf45d3bf05d1b4c57faa80860420018009dc0bb05802bc14c08e9701b807c02f011803b7017209d04d02327407a01f00f007602a00d58410007903b016004001900b71419a0c9b002000c205e02e0140041720b702000a00317e04001fc0f407602f00fb8a04d024fe83d41abfa0f907af5832c157f60eb055f683ac197d20e7053fd83741b7ee0d7063ef835c12fee0df06bef83641afba0d5062ec835418bba0d906aed8357901a80cc0640314109fa0bd04efe82f415bfa0bd05dde82ec13b7a0bb056fc82e4133720a904cdc82dc133720b7054fa02f01700b20520253d4173720a5bd05cde82ceec16e0b3ad0528216a414a085ad05482975413a0959d04a8217541320959904a821674132095cb047822f2c11a08bab046822f1c14e087c7044821e3c112087,0x9c009a8099009780960094809300918090008c10878082e07f2079b0737071406bd0681062a060705e505c305a1057f055d053b051904f704d504b30491046f044d042b041603cd03ab0389036703450323030102df02bd029b0252023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x1c505d80eef008003e81e40ec06801c4001fa0f4078837015b3a05d01e807c03b015006b8a0cc06403001500400146603201800ba02000eb8a0cc064030015c0400174b807c03701800bc05402900775638183900f206a03480a6000f107703b01a00a9e2819409bc08d63c5060026010a04000c7883901a80d10678314109c507e03301900c003e0103b81d00e706b833c16e0a6ee05f02c015e0aa04766027012008d0450213801bc0c005f027c13809a04c02580415500140060024700c205501d807c03b55010a00a0037f03e81e409e04d01d80def01600ad05502901197c04001f40e806c02e00f2fc08003f81f40dc05e01d807f761abfab1c0c1c807f037819009ff20f107703b01a00b0ea06d033019608aa381c80d4066032008b901680ac05401100480140060025e40e803c01c00c8048014be81d007803801900900292903a00f007003201200523207401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a8300081ac0d0e0ce0275a82bf8260031cb0e060e403271637683900c9c08db20da02d6da35883500a9b60d5e0d402a6b03438330099d58e5a0ea03574038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338081c5060013b880bae200eb880b6e200dbb583f80fddac1f807cd60689,0xf850f620f0b0ec10e6a0e130dca0d730d0f0cb60c6c0c490c310be70b910b3a0ae40a9b0a5209d509a30959092708d20889083207ce07b6075d071406d8068e061f05c80571051a04c30491045f042d03fb03c9039703650333030102cf029d026b0239020701d5019601640125010000dd00ba00a4008e00780062003d00180000))) else (if page < 12 then (if page < 11 then (0x2000fd07883b819e0cd0584400a0030010004401c00c8c00e004001900b00500111c02e00f004001d00a003220050018008002200c0045b828013a09904b0223701780a004e8268129b80bc04e826812808cdc05002741340940467f030017e0ba05b02bbf81800bf05d02d813dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d08c016004001900b0023801800a104e02601210107f03f01f00e00604001fa0f40760370179fc0c005f82e815c09ef607703a01ce0c60536002c415c0ac05402428c06602b0138090047e8068032418c0c40447603701a00cd0650232f808003e81e80d805c8003f41f40f406e02f3e01c00d906b03501912803400c00520260045e010007903b01a00b1bc0be04f826812c08eee05802bc1540a60474b00d803001680a8019d00d8068032418c088d805c026412c0940444001e20ec07403401610007883b81d80d00584001f20f40740360171b00b80500264128088e0060028413c09c0486f028013e09a04b023b2015009804802241098c0a604b0238110087b805802a414c0a40447602f015a0aa0520233b01780b005682a81495809c0480234114084cc056024011a08a042714192085aa801f008803c009ac41aa06102f813e3006102b80dc0400190045f810007f03b01840b603e01df5638181f40da066016f40381c001f40e806b01d80c005a024e806c03401920c606271416e037d706382e014009904a6c02e014009904b0252d8120036008554017807c01e004fd07c83c41dc0e80678336000fe07d03701b00bc05b02680fb880b3,0x122611cf1178112110ca1073102a0fe10f980f4f0f060ebd0e740e2a0de00d960d4d0d030cb90c700c270bde0b940b4b0b020ab80a6e0a2509db0991094808ff08b5086c082307d9078f074506fc06b3066a062105d8058f054604fd04b4046b0448040903ca0373030f02c302ab024801ff01dc0193014a011b00dc008600160000) else (0x5fa05602a0058028c6a0c005d01000759781800ba02000ea3c06102b80f806e02000f806b811abc0b405602a7f03f41f40f807a03801b80c005e5f810007f03b017809e037017f1427407a01f00f007603700d4b80fe06b01f00c005e02a0074d816c07601f00e006e032003f1419a085cb05702b01577c04001f40d806102a80f23005801b808003e0190044b007803001680a8022005bc02000f207603a01240711002480c004001100700325a0440120050018008002dfc0ec05e02c015c08c016bf811804c016007002000f1903a01700b00550220052c207a02f01700b604a00d47c08c02600b0038010007b001fc0fa06102780740237c04001f40e806102680b6000f107703a01a00adf6078839c19e0c90537e83c41dc0e80708336f008003c81cc0d0038bc01f40f206102480a7c41ce0b705682a7c419a0ad0548277f81f00f707302dbf81f60ea06d02eb5816c09e04b821bf01f00f50720353880cf027c001e40ec07403081780b005001c0082000f107703a01a00c005702a01200308f01fc09e03e010007c034011b002000c205e02781240400198e01f40c202000e8050019fe0cf05f027c1340960475200d0058028012408c008bf02000fe07a03b01b80bd7e04001fc0f407603700faf808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0142c008003081780b805801058010006102e01600a00209601b007802d01500900192c01e00c005a02a01200325003801800a404c0240045e010007903a01a00b003888014004001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f47807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e0044400600200088038018008,0x14ab146c142d13ee138a134b12db1277121311af114b112810f910a2104b0ff40f9d0f460eef0e980e410dea0d930d3c0ce50c8e0c440bfb0bb20b680b1e0ae20aa60a6a0a2e09f209b6099309160898083407d00779072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 13 then (0xe803c01c00c806002d015009002800cd620e0030710232030016809004001d00c8032aa00a402200a004d540a7044010806e02f013c09a0450180080022004aa8110027812406002000e8046aa006402200a004eb032e8714098048d806482e0132096042ef02ec16e09f04d026411d2801c00c0052023004554088013c09a03001000640236004001f40c20550280080033cf8ddb760ad050027412808bbe04b010007d030813405e02d008f56381955025c06e03200f806002f01480380095500920110050026aa013c02200f002554088014009e045018008002200ced46af03501980c96004001f40c20580268080023d00dda07f037819009fd58e0655409701b80c803e01800bc05a00e002554017804401e004a004901e00c005a02a010004400bb60cd05d828013a099bb050027412808c045f883ac1b80cf066823220050018008002200e002f02357804f811abc0e7da8e071e02f013c07c02000f8058023dc0de068033c1940870274e817407f02e816c07c03c01d80cbe41e20ee06802dc15e0a9b002000c205c02a8124040011d6205a02b0152000c205e02e014006002000880380191e02d813c07c03b010007c01dc08d5e06102f815009fc08d5e07903081680b31e030816c07c03b010007c01d6004001f40c20550280124041c408882000fe07602f008003e00ebe02000fe07d03601700770007903b01840bc05502800e0041e00c004001d00d005002200e00600236016e09f04e826758835c0b4054d6216006a02000c2054027813404001dc6c0b605700d805d8dc180040cbe0c8024689067013b4483300997e015802cbf00a80146db06d016b2e03000818d016c036c680ae0176b106b03500ac054,0x13a0132412ff128e124f11a81142110310c4107b10250fdb0f750f110ef90eb00e3f0da50d660d270cb40c750c110bc50b2b0aec0a7d0a3409eb09a2094b0926090108e90885082f07be0768070406d2065505f105a5055904f50491042003c9035902de02a2027001f001b1018c01670142011d00f800d300ae00890064003f0000) else (0x11e03f813c05e02000f806a5807d03280c005a02a9401e40ca030014809af007f03c81a00c20578e01f40aa02000e806bfc1d60cf06682ec15b9a0bb04f82741339781800900200042e902601200180085d204f027003c01cba409c04c007003169c1800ae02000baaa833018004c020703011d5408802100a004f02280c00400110047100ec03801800bc04c02000f805801de807c03b01800b405402000e8068019c00c0052026012008002200e0060022000fa07a03a01840b805802800f00413a09601e807c03b01800b404800bbc04a016e08003c819406e030014ff03e81e80f205c02780f8078037a003c018008003a01a008803800b0007d03c819c06e0300148092c008003e81840ae02000e805ff01e00ee06f03501900ac0228003e81d00b603e01d80a803b7e04001fc0ec06e03580f80772e01f00ec06002f01300440170007d03a016c07602000e8053901a80cc02d01280480140069701b806e03001780a403e00e88013c092030014808002200e8f017807602000f805801d2803c81240600290120022f008003e81e40ce037014cb0076030016809002200b9601f40d603b01800b4049b00c805c02a014009904a0240109b80bc050027413208cdc05001f00c005e026010004401c008d6206102f815009fe80bc05c02c815a099042c600c205501c00800320088c00e004001900b004400b1c01d80b404001d00c802e5803b01800b404801d005eb103501980c9ac40fe05f02a007fab9ac758808f58804ef808003e81e80c205501e4001f40d806102a814007802000cd54088014006002f0100074022008e201f40aa038012008003e01dd600cc06002b00fa06d02065e0e2030013804000e5f00fe07d030813407602dbf45d109402b015003701800980118d015c0a801b809f1b174415c0a801b809f1a02b815803b015de00fe07d03c818406e019,0x1569151214c8147e143413ea13a11365132612e712a81269122a11eb11d3115310d510590fde0f610ef00e7f0e100da10d3e0cda0c780c150bb10b4d0aea0a880a2409c00969091208bb0864080d079d075406d80699064305ec0595053e04e704b50476045e0446042e03d7036702f40290023701eb0194012100e2009600570000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x1ac0cba1c5032eb032e871400b97c38a085cbe1c506aeb032e871410bac42c008003c81840a804f0248083341960c505e02c015a0a48e017004001d00d003358197438a0558003f41d80e4066032018a0bc04265f0e281975881e40b405900cf6b08003e81d80bb03c81d7c01c00c005a02a010006402c011002c600f205501b808003e019d0e0ce03f81bc0c802ff80700364190098d6212e03d81dc0dc06401f00c005e00ed6207f037819005f6e08003c819407803701900c00520149700f807603001780b404c00ed6065d0e283572f8314098048022c001fc0fa074037017809a03e01df02357858010007d030814009e02000cf5638183981c80660324001f40f4074030816009a03c0100047ab1c0c2fc08003f81d80c805e01d80bef011805b82000f205801b8080032008aa81100420140092030010007402200eb704001fc0d603c01d80dc06002f00d4901e00c005a02a012008002200e006702357955038812f03080bc03e01de205f023808003e818404a02000edf025808003e818409a0300168046aa04b807c03701780a80520110024001f40e806102f016c0a003b0105f01780ad05502300fa07a02e00978817808c02000f206101000640116105d82000fa06101d808003a00c96047006002d015008003a01a00644009e04901800a404001f008c4410007d030813406002d008df025808003e81ac076030016d54088014009e02d01480800232e037013c07c03701780a4023fc0fa06102f01540a003b01055408c016006e02000c8028011c404001e40e806701f00a402d55022004f02280c0040011007e102e016009e03e00f80680237901800b405402000e80680192f01800b405402000e80680192f02c00c005202601000640116003f81f40c204f02680825003701800a4048019003cb00d8030016809003a0119400dc05e02d01480640230007d03d019406002d0154400a002d010004401c008be02000fe07d03a01b00771e030813c07c01f00b0046f808003e81d00c205b01dc600b005701b8080032014,0x17651733170116dc16b71685161215bc1572154014cf14aa146b14121397134012f412b8123811f9117c111810e610a710370fb70f6b0eee0e6e0df00d700cf30c770c040b930b220aaf0a3f09ce095d08ec087b081707b3074f06e90685062305bd055904f30491042d03c90365030e02b70260020901b3015c010500ae00570000) else (if page < 16 then (0x1f40f206102f013c09a02d0104001fc0f207403701a00bc03e01bfe83c41dc0e806802c35881e40d4069024eb10b003e010006102f01680a0020e0607203501980c910028013406002d010004401d960ba04e026f8803f00fcb00d803c01680a80480118f017806e02f010007c03200eeac7032aa04b80dc06401f00dc06002f0070013d817c0b7053025806d55022203e01e00dc05e02d0150044015100308124060019008803b880fa05f02f011e08bcbe1c502af6a357955025c072032013c07c03b01800bc009da8d5e06f032013c05ffc0f907a83000231802c015407002000c805b880bf04feb107c01840b405902a7101fe0bfcbe1c50660322e8037817c0bb04f8258038018eac703037819009e02fd6211e02b015009e03e010007c03a00ecba1c50b0038010005e02a80825803c01780b4054011002c7807602f010007c02c00bba00900085550640300090040aaa0c00540100051740130018ba009e00f5d004e0072aa830013804000e555060027808001efe07e03e4180011ba05a70115d22d4808aec13e09b0430213641aa0bc05c02c8149fc0fc06d02f81780bb059026811603ad805c028013e09904a021eaa071025e0300168074032011d62073dc05e027c13a0990467e83b01b60d006783341191803c818404001900b00231a02d815c07f01fd80258080030817809a04501e00c005a0290104400c204d01800b40400110074780bc03e010007c0276004001840b80580278083e81e40c204901680a40231e030813c07c02000f806801d6004001840bc05c0280066000f107703b01920c50584a00f204901800a4048007d6065d0e283301917809402000f207603380c005202688013c09a030016804401c008,0x13b9135712e7129e125f11ec11ad1149111a10f710a0103c0fa20f590ed90e820e380e130d790d2d0cf10c9a0c770c2b0c080bd60b700b240aa40a3e09e70990096b092c08ed08c808a3087e083f080007c4079f077a073e06f50678062205bc05a4055b050504ae046f03d70373032902d2027d021901c2016b011400d500640000) else (0x2740ba01f00ec06402d00d002e740ba03f81f407c03b01900abf41f20f607882a6f012804001e40ce03701800a7880f105682a6800f806e02f01500a40400110070022aa071025812801680a404c011b082000fa07a030808003a01a8003c81a00c205e0280080032016ba009e0480184043dac2f80fc07c01fc0b803bd506282f014009d0465f810007f03c817809e037017eb10b003e010006102f014004001dcbe1c50bf02000fe04f01f00efb81b00d7068033c1940b8050026412808edb066828013e09d04675836c17c0bb04580ebb819e0be05802bc14c084fd07c83c41dc0d006482b7701760b7054828013a09904255506002b808002eaaa0c004c01000319e09f04782133415a08d04357e2aa804b3c15e08f042450218109ac42fc08003f81b80c805e02a00f806f97c38a005f606f035c19e0c904c825b6014009904b02232f87140c2051027eb10bf02000fe07d03701900bc05401f6b82f81700b205702a014e090044821006dac42fc0e406a02000fe079032015009e03ebf02000fe07a037015c07dac42fc0d404001fc0f206e03201780a803ebc02000f206702c009ec0140070030010006402801100700222005001780a40400110070022c008003081780b005000efc83c41d20d406603141090007c83d01e20c904cfd03b81d80eb067833415597c38a06a0335fa2e882b01500258003e81d00c205b01f00ec04001f00b6d82f014009d04a0232800dc05a0290088038018007e0064030015c05102000b8023800bc05682a814e0a4048023c118089bf02000fe07a03c813c07c037bc01f40f2076030816006f2801b80bc0520240088022c007d03081780b004901000477816e0a004f826811dfa0ee07603ac1940bb0555e010007903b019408a038cbe1c502d015afa0b704001e40e805801e00dc06402000c80523806102d80ec04001d0066b032e955038a11002780c0052020008d5507e03000f8040,0x161615b2154e151214ae147e1402139c133812c81289123011e71183111010aa10200fd70f8e0f380ee20e7f0e400e010dd20da30d7e0d4f0d2d0cad0c880c320bf60bb70b370aad0a2009c9093c08f20876081207bb0765071b06c50693065405d7058e052c04c9044c03e80391033a02d6028d023701e001ae011600bf003f0000))) else (if page < 19 then (if page < 18 then (0x17809b02d810007903b01a007c03700b75638185f01c808003e81980c805b026f02357858010007b03b81840bc05001070232e87142c008003e81840bc0500106342aa02d813208904200bc04e004c205e02680f807601f00e804401d0007f03c813c06e02f010007c033d58e5a0be05d82bc13407f03e81ef40140060029012007c0320110074001840bc04f02480c005e019008d5408802100a004901780b40400118003c81a00c205e02800800320088003c81d80e8058010006402c014d804d01f00ec05e02d013004401d7e04001fc0f205e02d80ec06f5502c205e01f00ec03e01d008ff03e81e40dc05e02680f807755038812e09400bc0520110037f03e81e40dc05e02e00ec05fbc0db066827c13a09904702138808003f813c05e02000f806b901800b405402000e8068019d406002d015008003a01a00671026c07902b80e004c01fff07383601ae0c604f8266f008003c81d80e806100cc700fa06101000740340148e01f40c202d00e80680232c03e813406002d0120046fc07f03e818409e03b017df010007f03e819408a03be204b80d602f014807c023800a404c02000c805800b0007903b01940600290137b02dc15e09f04380db6c19a0a004e8264117abc1fc06102f815009f7c03e81e40c204d016ca00d002f014804400faa0c505d828013e09dfd07582c015e0ad05247007601d00c80440177803e81e40c205701bf1005e02d00f8074023fa0db04f82741330107c83c4023d58e065540bf04781c808404001fc0c805702780f804001f0025d82000fa07a03081780a003e01d80c005e026010007401d7809b03c41920b605802a413208003c81d807c037eac7032aa04b80dc06401f00ec06002f0070012fc08003f81f40dc06402f015007c037011004bab1c0caa812e037019007c02f01480440092e03f813c07c03001780a801d2803c81240600290120046000f207603081780a002000c805bb587101fc0fc01071007e02fc6812c05702b0076030012007402374005a025009002800d8d015c0a804800c71a02b8150031008df805602a01200318003081780b8050010007403400cb603f81e40dc06102f00ec06e026,0x18c1184317c3174316c3165015e1157114fe148f141f13ac133c12cc125d11f91193113110cb106910060fa20f410edf0e880e320ddb0d840d2d0cd60c7f0c280bd10b7d0b270ade0a950a4909ff09b5096c092308d9088f0845080907d9070b064d05a8050e047603e90385032e02be027f025c01e9019d015e011f00e000700000) else (0x1f20f107503a6000f1074035019e0c50580212000f107703901a00cd05802a7901bc0d0067832818c0af0426a033c17c0a004f8274109d40e405b82a414fe20ef072033fab81cbfc1e20ef0727f837c1a80cfff06f835013ffa0e106e835b7c1a80cf04fed03581a9d40e60724a006e0300148098022005e201d8070026010007c034011003f0030013c098048008788033ed073ffd07c83c41da0e807202df880ff067828013e0849700f806002f011807c0231e02d813c07c03b010007c023740aa811e08c027813003e01b808003e01a008dd02bf155023009e04c02400b00370056b10e201ec0e005bd621c403d81c00cc064c6c5d10e203c405c02cbf45d109602b015004d01e00c0055c407882bc1537804001e40ec05802a80e35884600b404901b8080032011e200f7e01800bc054026010007c034016008c7807c03b010007c03a0160076d0364192099e0607d03d81980c803bd6255409701b80c804f01f00dc06002f0024b80dc04f01f00c005e02a008ef033c17c0b704f8268114084ba00d406782f814008400f00730813c07c037018007c0320110045d0097044007c0300178080032012008803801800aba009e04c00dc02fc08cba1c502d015a800f806002f01500980400110070032aa87141aa0c00204780b604f01b808003e00bbc02000fe07902a80dc033c0cba05550e201f40f206101f007c032011cbc57f050810004401c00c72033c17c0b705802bc109ac438807e03e01c38a0e706382f81700b70597602c015a0aa04676a3a09abf5019e0bb05b828013e084fd06803341940ad04ed5408f0178076037010007c01c004d6255408f02100a804f01f00dc04001f00255408802100a004f02280c005a02000c8047811abcaa811e030815006e02f010007c0090007f03701840b205702780f803e011,0x14dd14ae144a13e61383132d12f112c212aa127b124c121d11ee11bf119d117b112410b3106a1054103c0fe60f9c0f450ee10e470dc70d880d3c0cf00c7d0c4d0bf60b900b7a0aff0a9b0a6c0a200993092f08cc086607f70750071106d20656061705c0056904dc0483042d03ee0397035b033602e0029702240197010a007d0000)) else (if page < 20 then (0x3141780ba05802b815a085ff07d83901a80d006783301920c60277c03801a80c805c02801320940447b02f81760b804b024006c010d6216007c02000c205e02680800230006102f013406001d008803b5881840be05400feb10e205f82f811c04001e40e005b0100074033fe0fa07b03c41bc0bebe81f40d606102d80f807601fba01c407080780397403880e104c80bc05a011ba003b016809403a01b00371025c11e03d80c005e02000f803b589740aab7e8ba21c407880b005110030812406002901000440191e03080f803e01a00b003afc08003f81cc0c203e00fd7e0e2047805e02b010007c01c004bc02000f20760308154071ac438817c0bc01f40f206102a6f035017c0a004f827411c084ed60fe07c02d810006e02f00f8070037019005bb583f81f00b603701840bc03b01b809ad4024009e02f009003c00997438a085032f6b0e283f81f80f804001b807603700d7c836018a0a004c82175884d816c05a02c811407c03801b80cbf41f20f1072036c19e0cdfd07c83c41c80cf06682ef5887100f807001fd54027807c01e004e284e807c03c01d80c805401aba01c404801840437e03880f10328096e902781380900308087b81a80d006782f814009f04272033c17c0b0057821007403601672033c17c0b005782b4109c80cf05d82c015e09f0427101fe0fd078fe83e41e20ee075033c19ba80cf05f02ec14009f0427e83e41e20e406a033c18a0c00580210023dc0e406f03501a00cf066823809da80cf05f028013e0990427101e20af056f883901760b705682a7880f90788300023fe0fa07b03901a80cf05f71013e09d04ce002f816e0a004f8267880e104e8267b81c80be05d82c015e08e0426a033c17c0b7050027c109c80cf05f02ec1600af04272033c17c0af0550298109f20da06a02dc14009904a7101c209f04efc83681b2099e2033415e0a004f8277c41c80be05782a411c084,0x15da158415071497143413c1135e131f1285123c11d81199114010e71076105110050fa10f4a0ef30e800e290dc30d600cc60c460bed0bbb0b3b0af20a720a1c09c60987094808e408a50866081a07b7074706f1069b066b061505bf053504c5046f043f03f603b90363033302ea02ba0257020101ab015500ff00cf00a000560000) else (0x2000fd07c83601ae0b78003c41dc0ec068030015c0ac0487403841a00c906302a4133a009e04901c00c0052024010004401d8d0aa812e05702b015007f02780f801c004f1075039016e0b00548292aa047022004d01e00c005e02000e8068022008c6c5d10e204b81e204f01f00c0050026eac72d0be03c41da0ad04001f40f203beac7030bc04001fa0f1077034016008003c81d80d4038d621c40bc02000f20700340160071c407f83c419e0af04fe7832416e0a604c823810fda8d5e55409701b80c803e01800bc05a00e00273f35785f81fc0fc07c01e00dc064030815007dac438a12c033013407603001680931a02d813c07f01fd540e2058405a02901300478a0d5042e5d066032018a055022eb10b003f01f00e00660320130080028013c08a020e2837c1ac0d405f02f01760b2d6207f037819009f4e037017809e04a024811401c009e406a033c19a0cb05f02dc108036cbc0c005b01fc07e01fe283e817c0bb059027c13bac0cba1c503901a80cc05a02b6b103e81840ba056022fc83501780b7050027413208ce200b40260119601b007603001780b4019ac43880ff03e01835885f81a808003f81e40c805e02a00f805fac42c008003f81840ac05402801340337e04001fc0d605e02780f8077da8cba1c503f81ec0cc06402b65d0e283800a204f008dd00e204b823c030017809804001f0088012f008003c81a00c205501c5540e204b825002f014804401f55008a0170050026e8155400f6004001840bc0580278080023abc2f012807e03e010007c035019006e030014e362e8871016002e01471025802f016809003a011aa8023e205e023008003c818404a02000cf0235787102f811e04001f40c202000f805801dc08d5e07d03081740adc407703781a00cf063023b5887102f00e003c81d80ab9e0c9053026412c08e043ee02ec14009d04c82338a0f607382f81700b7059021f7019a0bc05d827412808bb002000c205c02c014003fa1c2c00f806602000c205e028008003b97438a0cc06401975881fc0be054027f0236183800be04f00fc4006002f010007c02200c0045d004f02700b601b,0x1856180c179b174516c9163c15e6154c14cc144c1398132512db128511eb115110de109f104610230fd70f300ecc0e8d0e1c0dac0d600d090ca30c570bf40bc40b6d0b2e0aa10a2109bd0957090b087e082707c10782075d06f9065f061305bc05a405330499044d03f6039d034702fe029a024401ed016d012e00ef00a3003f0000)))) else (if page < 24 then (if page < 22 then (0x25c04f01f00c005e023d5e1c507f02780de04f017807aaa04780bc04f01f00dc04001f00500132e87141fc05f027807f2e974038a11e04e021409e03e010007ee815540e7c08cba5540e285841c00d403701500a004f01f00bc04001f0077f839019e0bb05802bc109974ba01c50b003e01c009e04c02000c20500278083ab1c0caa812e037019007c03001780b403e004e2837c1a80be05e02ec1700b7be05d82c815e09d04580eb8a0fc07c02f01700b2042f2033c16e0b0057827c109c08cba1c50b002000c205002780800331e030813c07c02f010007c035d80c005a024010007403200bcba5540e284b80dc03e01b80c005e02d0076b12e804780ac05402780f804001f00e8012000ff072035019e0bb05bf8834019e0c505b82bc1520a004e8267681a80c9050026410fb80cd056828013a094aa813a05d027c13a09b04200f80760320168013e41920a90500264129b80c505e028013a0858003f41f20f106d031414009904a0242000fe07d03c816009e03e01d80df601aa0b7050027c133520a004f82641280879601ec0d603c01800b4049c0c2f80fc04001e40d806603200f0077e20e706783241720b701bd7e01b807c02e00a0026002e015c0ac054829814809004471023805b0100074022005e2030015c09e01ff56358197438a0f606782980e006602d015809bce0d8068033c1920a904465d0e28330190005de05b828013e09d047022f1a07101e202e0167f83c41d80e80680334161c40be01f40f20610148076000fa07403580ec06002d014f102000ff072033c13f55038812e08e01b809e030017808003a011bf05d0094046015009801c00dc0600260100044015c406001cc0e004001700b38811c010007c03a0140066b108c01840b4037010007c032008ba055408c0270130038010005802200aaa813607403601a00cf06482d810807601f00dc012004e046af08c01840be03700f806788061010807ff81c20cf050827c11fda83880c00570240080031fe07e838419e0a104f823fb585e01fc0f804001d00b0037bf00a804c0240013d00d8068032418c085ed45550600103b587102f00fd07082000f207403400e3f41a80cf05e02e013e09d04c8230110084,0x193a18f0188a180a17be173e1719164b15f5154e14b4145013fa13a3134d12cd12691208117b10ee1097101a0fd10f880eee0ea50e5c0dde0d6e0d250cdc0c850c050baf0b630af30a9c0a5f09c5096f093008da089b084507ee078b074106b4060d05b6055f04ec046c03b80352032202d90280022a01c40185013c010a008a0000) else (if page < 23 then (0x7703a01c80d406783341960b7054d5408f0178076037010007c022004e203f41f60ee07403901a80cf054f0037c1aa0ce04f4780ae04f01f00dc04001f008f0830017c0b704f8267f81f20c005d82dc148094008eb032e87142f007d03c81840bc04f01680a4041ac4cba1c50bf035410007f03e81b809e03ef107702f81760af05680ea000fd07c83c41d00e40678314132084cba554088033019004f018008003a01100765d2aa071422008502780c004001d008eb032e87142c00fe07e0380100061027808003a011cba1c5042813009174813c02f011004802200f0027e83c41d80e4068033c1760ad054e5d0e28354098048d6068708e03f41c20dd01d808003a019008eb032e847023010007083781aa0d001d80e004001d00c804758197438a0f1077033c17c0a004feb132e955038a0e406a821010007f02f015009e03e01b808003fc507c03801700a004c8217811ac0cba1c50b003f81c0080027808003e01dff06782dc13e09a04c8212000f106a034019e0c505782a41096004001f40c2058028008003bcfc1fc0fc06001f80f0011e046b032e87142c00e0040013c04001d008f8833c18a0b705782a413fac425c066032013c07c03b01800bc02355022005002781140600290100074023c407f835014c09f04c823b81871026c0f803e01c007c02600b5f809402b414a0370178044011ac0cba1c407f836813e09904301840a2011aa8110030812406002f01000440198d83880f101700b00517e03880f101600a2fd07101e20af01600a2aa047823803e01d80dc04001f00e804401555038813609704a00ec05701f00e005e029008dd02aa802e020f1076839019a0b805b82c0152088da06a032416e09904a02235887102f00e003c81d80b4056ed61c408083c41c2020c505602a014bf00e006a032016e0a004c8250111dac2f00fe07c02000e806801bf6b0be03f01f008003d0170079fa0f9078833413bac42fc0f907a03c41d80d404e82000fe06402f015009e03ecba1c507c83c41a80d0067833019008403f7c03a41c80c806382a3c41da0d4064031415a0848003c41a80d006783141600a90427141bc0cf05d82dc15a09f04d0213f81f00f107703a01c00d4068033c18a0c005802135885801f008003e81840bc0500106b132e85801980c804001e40c205e02a013c04001fcba5540e284d81fc0b603c80f807603801b8074036004d6065d0e28580100079030817809e04c0106b10b003e01c008002f014004001d,0x1c4b1bdb1b681af71abb1a571a0e19ab19111884182e17b0172316a315fc15bd155714e714a8141b135a12e7121911c2112810d210610ffd0fa40f170ec10e410dc10d6a0cf70c910c040b910b450b060aba0a2d0993096e08f0089a083407e807b9074906e3067d0641058004f304aa045403e3037202ce025b01b4010000730000) else (0x2aa071005e02d0148047f41f20f107482eeaa830012004000866832414009d04cc001f20f606a82678b1ac0cba1c58e018409a01d00d0047ab1c0cd5e0e407002d810007f032015c09e03e01c00dc064016cba5540e2844010a04f01800a4040011f106783141760b705782a78a0e406f03501a00cf05d82dc15e09d04276a35785f810007f032015009e03e01df141c80de06a034019e0be05d82dc15e09d04200e806dc507883901bc0d4067832c1740af054827c13a084e283c41c80de06a033c1600ad054827c13a084d5e5d02aa84e81fc0fc05d00f807803bd6265d2bf07141fc080030814009e03e01e00ec070037010007c0235f823c05e02780f8076037010007c022004ed465d2e8071410007f03201840a805002780f807602000f80479f83f81e20e406a033c18a0c005802100fc078008dfa07882c415e02c014554088014009a030014808002200ed804f8274132088043ec02dc132094044021fe41e20cf06282c0152011fd07882c015a0a404665d2aa071422008a027813006002d0100044015e20cf06282ec15e0a904f8116f008003c81d80c2049014ea833417809d04d0233b587101e20780106892aa07102fc12c08803f41e20e1040013c07c030016808002355025812808803c417c0af01e00ec07003701800b4052020008ca019e0c906002f81760b705782b013209001c00c0052011002d80100079030815409a020008f101dc0d4068033c19a0c90578274133ec0de06b833c1920b704cde02300b704001e40920370100064023da8d5e5d00e204b025011e077038015e05401c00c005a029010007c023ac42c00f804001fc0c205e02801340419741e20d10678130091a80cf05f027c13a0990424001e20ee068032418a0c005702641200890186b132e87142c00d504001e40c204f0260083b583c41dc0e406f035017c07e03c65d0e284781c004f01f00bc04001f00d6a033c17c0bb04f827412c084e0465d0e285801c00800278080033800be05b827c13a099d6065d2e807142200cf05f027c13a04f02600c005e020008fe835019e0c904f8274132084d6065d07e835019809f04e8267581974ba01c508803f413e09d046013c0980300178080023c08d6065d0e28580100079030813c041c407a029013a099d626892fd1744aa81c40bf05e025812808803f41e20e1040013c07c03001000475885e02500b704001e40d403701800a78185f02f00e8068033c19a0c905d82a413a09904001f40f206a033019007803b01c7033581a1c2f80ff07e03c419e0c905b82b413a08003e81e40cc06401e00ef811abc38817c0bc047810007d03c818407002000f803afc15502f012c09403fc1e20e406782f81760b704001e40c205501d80e006e02d008fe03e01c80bc05c02c815a09d04d0217811abc388178097047810007903080e006002f010007c02200eed46af2e8071025c12c01800bc05a011,0x20fe20b2207620371ffb1fbe1f8c1f421e741df41d9e1d131c931be11b3c1aa41a24194918bc17ee174716fb1688163f15f615a0155714bd145a140313ba137b12ad11df111310af10310fdb0f5d0e750df50da90d530cbb0c2e0bbb0b3b0ad80a650a1c095b08f8089207d107510714061205920483038e02da01cb014e00800000))) else (if page < 26 then (if page < 25 then (0x1b40cf06282f017609f04e82675819741fa0d4066027c13a0999d02e807803b01b80bc05a01aff07b83901760b7057823806f55038812f01800a403a019008f02357871023c06102a007c01dc40bc81e40c203001480640230006102f014009a01d00d0047c41ce0e406f033c1940c90276b032e83681a80cc04f8274133f40f206102f01700ae05001bff03e81e80f205802780f806fc506a82f01580a004e8240109ac438811e030815003e01a00b6b032e83c419e0be05782b6c0080030813c09a01f00eea033c1760af050027c1331803c812404001900a00465006501b80c005e0290047e833c13e09d04c8218109c507e03e013e09d04c8216aa07102fe01f00e8050023f40be05e02ec16408b01d6c835c17c0b7059026406ddc0bb05b82c015e08e0426b032e828013a0990260123b81c80bb05802bc13e08488014005e02d0100044017c20ce060013808001e00c7102c208003c8154040019ba05540e2026003e01d008c7007802d00e80680320119b02d80f205701d80dc03fe20ee073834019a0ad054f141ae0be05c02dc1640a6bf01fc0f407903080dc03f0007e83e41ec0eb0668266fc07f03c81b80c203700fc780fe04f01d807c03a0118003c81240600290100066000fa07a02a808003a00c8c00a40400190098047f41e20ee0708334153c407f83c41c80e104ffc83c419e0c904c821fc419e0b705782b413ffa0f107083341760b0c681c4078824006202fe2836013e09d04c82173c1920b7057826410f0807f03e81ec0f2077fd07c83c41dc0d00584b007602d01480440177c03e81e40c205b01ddf00fa07a03c818403b1c01d807c03a011002e0027013009003080872f83f41f20f106782c23806102680b403a019bc01fc0f206102a80de000f907a03c41b00a98003e41e80f106482675c1920b70500264129f20d7050027c132094,0x154514e2147c141813b5134f12e91285122211bf115910f7109510310fcb0f720f1b0ec50e6e0e170dc10d6a0d110cbb0c650c0f0bb60b600b090ab30a5c0a0309ac095508ff08a8085107fa07a3074c06f606a00656060d05c3057a053104e8049c0452040903c00377032d02e30299024f020601ba0170012600dc009200490000) else (0x55408f017809e03b01b808003e004d6265e0e284b81fa0f906603201800a404a019008003e01800bc02200e0027c03c41c80e006a034019e0cd064030015e0a90500274132084e066362e884b815c0ac039019009e03e01b80c002400e002756381955025c110037019008a03e01780b404001100776a357955010007f03701900bc05401d80c005e00e0027e83b81c80de06a034019e0bb05b827c10803a01b5d02aa071023c11c08c04401c209d01f00e0060011d625d00b0027c13a08c03c81840bc05902800835899742c00cc06402000fe06102a0140040019d621c40be05e027408003c81d00e005802a00e2aa07102f012c08c02000f206101800b4032011eac7032aa04b80c804f01f00ec06002f00274131a03901800bb05b82400800310178047811974aa81c50a701b80a004f00f806c02f550258110026811405e02d010006402200ecbe16006281fc0fa06102a014009e04501065f0b0031410007f030814009e04501000675019e0c705b028013e09d04c0238109e20d406603201780b805802b815a0a9d6217e07202000fe06402a013c07c037fd07c83c41c80d406783141760af0425f827408003f81e40b603c01d80dc055740aa811804e026006e0290100028009ac42fc0d404001fc0f206402a013c07dc507c839019e0be05d82dc15e0a60426b12aa071425c06e01f00bc05a0290076b10bf035010007f03c81900a802f00fd5408f02100c204f01f00ec03e019002702357955038811e08c018403e019008dd00b0814009e04501800b404001d008ee03001780a805202000f806802c011aa812e094019407603701800bc052011ee06f03701a00cf06682ec13e09d0276b10bf02000fe07d032015009e03ed6065d07e83e41e20de067826411d55025003701800a404801100500132e974038a05a00f806402e00a00272033c1920b705802bc13208d0426b10bc02000f206d02c013409202dd621c40bc02000fa0790100074033d00e046af0e205f02f007d03c8187b81bc0d0067832418a08f044813b5885f00fe07d03d01e40c205601e71023207d03c818407002000e8053f81f40c205002780ec05e02000ed7e0e2047804001f00c803800c004e282000fe07d037017807603700d5540a401a00b004f02480440140048003c81a00c205e02800a4032011d62160040018409e049022808003b55022006102480c005a01f008f101dc0d4068033c13e09d0424001fa0f107703901a00b0054ff83901a80d0067833411c04efd07c83c41dc0e8072034016f740aaa1c409600c005a01d008eb10e2047c0fa07903801840abac438812f03e81e40e006102aff839c1c80d4067831c1760b7de056827c13a09a04c8238109fe0f106a02ec16e09f04b80df880ff078833c19209f04b02131b17e41fc0c005d02b813c03f,0x1ff31f801e8b1dc01cff1c4b1b971af31a4c19b21918187e17e4175716ca163d15b0152314961419139c131c129f122111a1112110a310230fa30f230ea30e230da80d280cab0c380bc50b520adf0a6f09fc0989091608a6083307c2075306e0066f05fc058c051904b3044f03eb0388032502bf025901f30190012d00ca00660000)) else (if page < 27 then (0xe202000fe07902a80c005a02a0120032aa07100a004d01f00c005e02d010007c0235502200b7050027413208702801340600110075540e2014007c03001780b4040019008803001555038811f07882bc06002d0148080023da8d5e5d02aa071010006102f014006002f016807c023c08d5e16007002000f2061026808003e011b002000fe06102c013c040011c681c407880b80517e0ba01c409704b01800a901f00c005e02d00900440137e025c12c06002e01580a904400f8076030017804401774038817904e81e40c203001780a4040011a003b01800bc05a0240100044017fc0f807883b81d00e0068030016155038811907882bc07003001680a4040011e806ed2aa07102fa02f0168047a01c08d5e5d02aa07102f009d04001e40c205402800c005e02d008d54088018409a02f0148080023da8d5e6342aa07102f011107882000f206401800b0023fa0ee075833c19a0bb057f102f207b01800b404001d00671010007f03c81940b002f0168074023c409700f806002f016804400fac4aa81c403c80bc056027010007402355003a011006801b5885e01f008003f81d00c205a01be3409780ec06002f016808003a01100371010007f02f013c06002f016807ee8071025803001680a403a011004dd00e203e01c00c0040013c06002d014809c04001d008dd00e2013c06002d014808003a0110046a832416e0a904f8267880de06a032413e0990470212fc03541920b7054027c120009ba01c4094847807c030016808003e01d008802b8803e01800bc052026010007402200e0060023880f405e02a412808583fe0ea07202f816e0af055023bfc1bc0db067833417609d04d7101bc0d5067833417c09f04ef141c80d405f027c13a0990424600b004501c0080032005e203b81c80de068033c19a0c9047013bf41aa0bc05c02c814809de203e81ec0be05c02bc13a0990425540e204b825003e01800bc054029008d7029c13c090047822bb81bc0d0067832815c09e048022809dc507e83e41e80e406782ec16e0afd621c40bf047810007f02a008003fac0cba5540e2844009e0300168080023a80cf05b82bc13e09d04c8212aa04400a004f02280c00400110047023581974aa81c504001840a004f0180080032011e046af0e2058023c080030814009e02000f8047880ee06783341920af04e8267581974aa81c5088013c06002000c804401d74038809d00f0063b5197438a0e004001fc0c805402780f807602000cc001f20f1067831415e0a9d6065d0e284001fa0f10678330160084f107503901ae0cf05b82c4153fa0db06602f01580a004e8250120084,0x1dd41d561cc91c2f1b951b151a6119d419701931187d17c9173c16cd165d15d0156a148f14291375131f12bb123d11d91159111a10a710270fb60f430e8f0e0f0dc60d620cfc0c620bca0b800b790b160ab30a4f09eb0994091608c0084f07cf078607090698062505a5054204cf0428038e032a029d025e01b7016000e0007d0000) else (0x31b18d4bf20fd07883901c00d4067830013e09c04802100fe04001f80d805f74038a0fe07c03c41c00c00588270100079030817804001100765d2e807141f00e004001e40c205e02780c005202000e804401dac0cba1c504001e40c205e0278130060029010004401d97ccba5d00e283f8100079030813c0980300100074023fc0fd07883901c00c0057027c12008003f0184023ac0cba5d02d307141fa0ee072034013e0610108047f81fa0f807883901c00c0057024010007e030808003a011d6065d2aa071429c11003701780a004f01800bc04001d008f101fc0e407003001019e0cd05f02ec14009f04ef7039017c0bb05b82c015e08ee203f01800af03e00c40236004001e40c205e0248080023c4067830013e09d03080b0042011c005f02dc13e09c0480184043c4067030015c04e0188046aa833818004ee806ed2aa07100bc02f016808003e019008f023578710222080030814009e01f008f101800a804f027005e02d01400472f071018009e04e00bc05a011,0xbc20acd09ff0931087d07c90725067e05c004ff04b5045f03fc03a5034102d0026d021601e4015700d700660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1750 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9812 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x60000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002002001100108001000000009001001080000000000000018040800000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9813 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9813 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9813 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9813 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9813 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9813 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9813 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9813 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9813 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9813 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9813 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9813 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9813 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9813 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9813 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9813 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9813 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9813 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9813 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9813 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9813 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9813 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9813 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9813 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9813 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9813 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9813 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 22, refAt (1728+i.val)<9813 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1750) : refAt i<9813 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9813, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1750) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9813, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1750
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52b8303814ae091e052b851a814ae1b42052b810c814ae084a052b8248814ae12e6052b815c814ae0902052b83aa814ae0eee052b823e814ae12ce052b8272814ae1616052b8257814ae08ee052b8239814ae082e052b8083814ae0a4e052b8049814ae1112052b85f1818320a4f04730293c1d540a4f002d0293c15f40a4f05830293c09c40a4f0b970293c0a5c0a4f07850293c2e640a4f02410544410961a6a0425824781096005a042580958109601fe042583038109608f60425823f81096051e042582128149e09260527831f8149e150a052782748149e1a26052782408149e0efe052783aa8149e0efa052783b78149e05ca0527823e8149e19ea0527863e8149e0de605fa8212c34d4084b048f0212c03fc084b04910212c25cc084b02b90212c1854084b04250293c11cc0a4f04770293c12bc0a4f047d0293c1dac0a4f077b0293c1f7c0a4f07790293c0d440a4f04810293c259c0a4f04e50293c05fc0a4f08670293c333c0a4f04b70293c02f40a4f0cf302fe410961a6a0425814781096091e042580168109602560425821c8109601fe0425815c81096056e0425830381096080a042582578109608ee042582128149e13c6052782298149e02fe052780838149e02220527808d8149e10ce052783228149e0afa052782c18149e0c0a052781388149e082a05278293814ae07de052b82f5814ae0a42052b84e5814ae17de052b852c814ae199e052b8305814ae0522052b80e9814ae173e052b8306814ae09ce052b8670814ae18920bca8293c34d40a4f02b90293c10540a4f028f0293c10e40a4f048f0293c12440a4f02b70293c19dc0a4f04e50293c13740a4f043b0293c08dc0a4f02490293c1e740a4f079f0293c191c0a4f09650293c340c151104dd869a81376051e04dd824781376092204dd815b8137608c604dd85cd8137605c604dd854481376120a04dd80e981832082b0439020ac105409bb0235026ec21a409bb01ad02b84114e1a6a045382478114e01fe045382488114e0572045383038114e1b22045386b88114e1762045385d48114e0fee045385b18114e0536045380768114e053a045383dd8114e18fe045386968114e0c3a056c8212c34d4084b028f0212c00b4084b04910212c1204084b07550212c1ddc084b04170212c041c084b057d0212c160c084b02710212c2e5c084b02970212c1fcc084b0b990212c1834084b01d305444105e01fe041786c88105e1ae20417824b8105e01da041785cd81eea080b0d350202c04ac080b00ff0202c1244080b02b90202c0adc080b047d0202c1dac080b077b0202c1f7c080b07790202c2114080b04810202c278c080b03510202c05fc080b01070202c046c080b08350202c19dc080b02910202c1d4c080b0bad0202c23b40f750351823e80d4609020351815c80d46056e035186c880d4617620752810cc34d404330d99010cc123c04330da1010cc03fc04330607010cc28d404330491010cc25cc043302b9010cc0adc04330745010cc086406a3085501a8c180c06a3034701a8c0bc406a304af01a8c11f406a3076b01a8c1dec06a307df01a8c1de406a3084501a8c120406a30a5301a8c214406a3096701a8c139406a30b0b01a8c2c0406a302a701a8c05fc06a3011901a8c052c06a306f901a8c20d406a3063301a8c0a4406a300f501a8c26cc06a3056101a8c066c06a3054501a8c09ec06a3088301a8c31c406a3000f01a8c1d4c06a300e9064f408661a6a021983a2808661b3202198247808661b420219807f808660c0e0219851a8086609220219815c8086608f60219823f8086602560219810c80d4609260351817d80d460c7e0351854280d4609d2035185a380d460902035183bf80d460eaa035183bb80d460ede035180bf80d46020e0351808d80d4608fa0351827280d461b360351825780d4601260351844480d46066e0351812580d4616be035181a881016017a0be8810cc34d404330d99010cc123c043300ff010cc181c04330a35010cc1244043302b9010cc0adc043302190202c11cc080b04770202c12bc080b047d0202c1dac080b077b0202c1f7c080b07790202c1204080b0dab0202c05fc080b0d910202c2ec40ea50219869a808661b320219824780866005a0219807f808660c0e0219851a808660922021984b98086605720219815b808660f6e021986d180866012a02198049808661b4e02198305808660c1a0219812580866086e0219820b80866179a021982938086607f6021982038086610a2021984248086609ba021980fe80866044e0219861e808660ee60219810c8101612ce040584b181016044a0405822981016080a04258201810960bea04258212814aa1b4f0d3506d3c123c1b4f049106d3c11dc1b4f04af06d3c11f41b4f076b06d3c1dec1b4f07df06d3c1de41b4f048106d3c36ac1b4f017f05804368e1a6a0da383038368e091e0da3851a8368e056e0da386d38368e13ea0da386d1836b6095e0dad823b836b60c160dad86d6836be16020daf8083836be19860daf82be836be0c1a0daf8138836be082e0bcc86d6c27d41b5b02b706d6c2c0c1b5b067106d6c041c1b5b0cc306d6c177c1b5b060d06d6c09c41b5b041705e641d161a6a074586cc81d16091e074586d081d1601fe0745830a81d160e8a0dad842a836b6096a0dad8301836b6068e0dad8239836b6095e0dad86d4836b6108a065a83a2c34d40e8b028f03a2c36640e8b048f03a2c03fc0e8b060703a2c28d40e8b002d03a2c36b40e8b049303a2c0bec0e8b063f03a2c2a140e8b09f503a2c13a40e8b0b4703a2c1ddc0e8b067103a2c041c0e890dad869a836b61b320dad8247836b6005a0dad807f836b60c0e0dad851a836b609220dad815c836b6056e0dad86d4836b608e60dad823b836b6095e0dad823e836b60ed60dad83bd836b60fbe0dad83bc836b609020dad86d5836b602fe0dad86c8836b61762075286d5c34d41b57047706d5c12bc1b57047d06d5c12041b57012b06d5c18541b57086706d5c36ac1069) (ReplayFast.packedGroup 3 0x2b703cec1e7410d307bb0434c2a2410d309050434c2f8c0c19079d821c81e7608560a8083b9c34d40ee7049103b9c259c0ee70be303b9c09040ee7060d03b9c23ac092d04f5869a813d61b3204f58247813d6005a04f58095813d6087204f58303813d6146a04f5815c813d6056e04f5822c813d6046a04f580fe813d603f604f5820a813d60bea04f58138813d6056604f582be813d60b1604f58672813d6017a04f483a2c34d40e8b0d9903a2c123c0e8b00ff03a2c12440e8b097303a2c0ae40e8b04af03a2c1dac0e8b077b03a2c1f7c0e8b077903a2c333c0e8b04e503a2c2c2c0e8b029103a2c02f40e8b02a703a2c2eb40e8b05fd03a2c1eec0e8b0ba303a2c09dc10dd052b869a814ae1b32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45301f7c05fc07df010701f7c219c07df074501f7c11dc07df060501f7c13d407df096701f7c0fbc0f3b009303cec22240f3b0ce503cec18340f3b09ff05f140fbe005a03ef815c80fbe0afa03ef82c180fbe04e203ef83ce80fbe07de086981ff821a6179a08698306821a60f2a0869862482f2a0f3b0d3503cec09b40f3b049103cec259c0f3b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd3501f7c14ac07df04e901f7c145407df0d9901f7c181c07df048f01f7c28d407df0da101f7c086407df042501f7c10e407df00ff01f7c124407df02b901f7c278c07df) (ReplayFast.packedGroup 0 0x7df))))))
def a0 : List (Nat × Nat) := [(268,0x3f81fa0f807883901c00c0057027c1380900400184040011), (424,0x32f87142c00f804001fc0f206102f0140040011), (503,0x5d007f03f41f00f107203801800ae04f824010007903080bc040011), (514,0x32f974038a0f804f827410007f03c81840a004f01800bc040011), (522,0x1fa0d5062827c13a08c), (523,0x68832e97402c00fd06a033c13e09d04202000fe079030813c040011), (530,0x7141fc0fd07c03c41c80c005882b813e09d04802000fe06102800bc040011), (622,0x17e0aa81c508803f41e20d4064830016209f04e82401080500260080022009), (659,0x6b032e97e038a11007e83c41d209f04e82400a004f01800bc040011), (661,0x6b007f03f41f00f107203801800ae04f824010007903080bc040011), (930,0x35898d4ba017e07f03e01e20e4070030016009f04e82000fe079030814005e020), (953,0x1a20cba5f82aa07142200f107483901a80b0054827c13a08402800bc040011), (1745,0xba01c507f03f41f00f1070030016008003c81840bc030010007402200e), (1747,0x17e438a0fd07c03c41c80e0060027c13809004001fc0f205e02800bc04001d), (1749,0x5f90bf03f41e20e4070035019e0c004f827012008404001fc0f206402f015009e02f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4dd832881376096204dd80e9812ca068b0d3501a2c017c068b028101a2c123c068b00ff01a2c1244068b097301a2c0ae4068b061501a2c11e4068b0c0f01a2c0bec068b07b701a2c0bc4068b02f901a2c1ed4068b047301a2c04ac068b002d01a2c25c4068b047701a2c12bc068b047d01a2c1dac068b077b01a2c1f7c068b077901a2c2114068b048101a2c36ac068b04e501a2c2684068b04e901a2c05d4068b018101a2c0a44068b089901a2c12c4068b0345026ec1fec09bb02a7026ec08fc09bb0241026ec1d3409bb0613026ec04b409bb00e902a340d161a6a034583db80d1608e60345823b80d16095e0345823e80d1609020345827480d1605f2034584b880d160f6a0345814780d1603a60345832880bba04330d35010cc368404330d99010cc181c0433048f010cc28d404330491010cc25cc043302b9010cc0adc04330615010cc0864068b07d901a2c0d1409bb0439026ec2c6409bb0527026ec093c09bb0107026ec044c09bb011b026ec13740a6f0855029bc12d40a6f0603029bc13cc0a6f0341029bc11cc0a6f04af029bc14840a6f01fb029bc2e6c0a6f0c0d029bc1eec0a6f028f0334413761a6a04dd858c81376091e04dd807f81376092204dd815c813760c2a04dd823c813760c0e04dd809581376005a04dd829581376095e04dd823b8137608e604dd84f18137609ba053785e7814de110e05378305814de17de0537835f814de1aba053785ae8269209bb0d35026ec185409bb0479026ec123c09bb0b19026ec04ac09bb002d026ec14ac09bb04af026ec11dc09bb0473026ec278c09bb02b9026ec181c09bb028f026ec15f409bb0583026ec191409bb0271026ec105409bb04dd029bc14840a6f09cb029bc0ffc0a6f03fd029bc33f40a6f00bd029bc1e640a6f0b7302fd41376051e04dd824781376057204dd815b81376087604dd833b813720a570d350295c12440a5709730295c0ae40a5702b70295c11f40a57077b0295c1de40a5708450295c30340a5707cf0295c183c0a5704e50295c0a3c0a5708590295c1fcc0a5706770295c12cc13c5024f869a8093e04ce024f82478093e01fe024f83038093e146a024f82488093e0f8e024f86b88093e08c2024f82128093e0536024f814f8093e181a024f860c8093e0aba024f82578093e0452024f8127814ae08ee052b8676814ae0a6e052b8239814ae085e07ba8293c34d40a4f02670293c123c0a4f00ff0293c12440a4f09730293c0ae40a4f06070293c12040a4f07550293c1ddc0a4f0d050293c11f40a4f082b0293c13940a4f028f0293c10940a4f04af0293c32440a4f05b30293c05fc0a4f06030293c1e640a4f087b0293c04ac0a4f02af02c640d161a6a0345830380d16091e0345851a80d1609220345815b80d160c2a034581a28149e10aa0527825a8149e0c06052781788149e095e0527823e8149e0ef2052786068149e090205278282813d2068b0d3501a2c123c068b00ff01a2c181c068b0a3501a2c1244068b02b901a2c0adc068b002d01a2c0d140a4f03ef0293c13840a4f04af0293c11dc0a4f04730293c1edc0a4f09e30293c13d40a4f01070293c14140a4f0bcf0293c26940a4f088705b341416020e0505823981416051e050585a0814161986050583058141603a6060c827ac34d409eb048f027ac03fc09eb0607027ac28d409eb0491027ac0ae409eb02b7027ac1f1c09eb0425027ac326c09eb0619027ac2d8c134904e1869a81386091e04e1807f8138607de04e182488138612e604e1815c81386056e04e1830a8138608f204e1823e813860ef604e186068138609ca04e1814781386084a04e1808381386088604e18229813860aae04e182588138610b204e1835f8184a08a7028f0229c074c08a701c30229c12cc08a705050229c1e540c1d044383db8110e13c6044384fa8110e0cea07528212c099c084b00ff0212c35c4084b04610212c0a6c084b029f0212c301c084b04fb02ab40fbe1a6a03ef813380fbe091e03ef815c80fbe056e03ef830380fbe0ef203ef849080fbe088203ef822180fbe095e03ef860380fbe09f603ef823b80fbe110e03ef830580fbe0c1a03ef823980fbe0e4e03ef83db80fbe020e03ef84fa80fbe19360b5c81a2c34d4068b048f01a2c00b4068b049101a2c0ae4068b060701a2c1204068b075501a2c1ddc068b047d01a2c259c068b085101a2c2694068b04af01a2c32e4068b028f01a2c11dc068b047301a2c1edc068b07bb01a2c27d4068b08ed0338408661a6a021986cc80866091e021986d08086601fe0219830380866146a021982488086612e60219830a808660432034581f780d16068a0425825a810960c06042581a38109612e2042582578109608fa042583b5810960ef6042583ef810960ef2042581a8810960902042584288109612ce042580848109602fe0425827481096199e0425814881096175a042584e98109605c2042580d6810960a8a0425813b81096112604258437810960f36042580968109601460425809781096054e04258544810960e9a0425830b810960c02042580db8138207df0d3501f7c086407df0da101f7c366407df060701f7c123c07df0a3501f7c124407df097301f7c0ae407df042501f7c0fbc08a704930229c18fc08a70a850229c13a408a704810229c1d5408a707770229c11f408a704e50229c12bc08a707fb0229c11dc08a70453027ac041c09eb0527027ac1dcc11110453869a8114e1b32045383038114e09260453831f8114e09d2045383bb8114e0eaa0453821c8114e091e045382488114e0572045386b88114e17420453814d8114e05ca045386968114e114e0453863f8114e0c3a056c81f7c34d407df0d9901f7c123c07df0da101f7c03fc07df060701f7c28d407df049101f7c25cc07df02b901f7c185407df052b01f7c0fbc08a704730229c11dc08a704af0229c1dac08a7077b0229c1f7c08a707790229c0d4408a704e50229c259c08a7017f0229c219c08a70ccf0229c12dc08a700bd0229c33cc0bf9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x601030ec18740cd307bb0334c0b840cd308530334c00b40c31061d869a818760922061d83bc8187612ce061d83bd8187610a2061d821c818760572061d862c818761736061d8101818760f9e061d811281876046e061d810a81e7a0c330d35030cc12440c330967030cc22640c3304b1030cc2f8c0c3304b3030cc024c0ca1055d869a815760ef2055d8248815760ef6055d84bb815760522055d823e815760902055d834e8157609d2055d8422815760ed6055d8247815760c2a055d823c815760a6e055d83dd8157605c2055d842981576005a04dc829bc34d40a6f0779029bc1dec0a6f0491029bc10340a6f0c59029bc2e6c0a6f0ac5029bc1f3c0a6f0557029bc08dc15a504dd8147813760cbe) (ReplayFast.packedGroup 2 0xc3b0d35030ec123c0c3b00ff030ec12440c3b0973030ec0ae40c3b0615030ec11e40c3b047d030ec1dac0c3b077b030ec1f7c0c3b0779030ec21140c3b0481030ec294c0c3b0977030ec13940c3b04e9030ec1a740c3b0291030ec18fc0c3b0493030ec20d40c3b0175030ec06040c3b055d030ec1fec0c3b02a7030ec1be40c3b))))
def a1 : List (Nat × Nat) := [(268,0xfe07e83c41c80e006002b813e0900400184040011), (295,0x1ac438a16007e83e41e80f107703801980c005e02b812008003f8184040011), (418,0xe283f41f00f107203801800ae04f827012008003f8184042011), (503,0x6b10e283f41f20f407883541800ae04e02000c205e028008002200e), (530,0xb003f41f20f407883001620ae04802000fe061028013c040011), (545,0x1ac4cbe5d00880314138080030817809e045018008002200e), (553,0x1a24bf45d108803f41f20f1077033c1620a9030808002200e), (622,0xeac7032fd1744aa812e07882c40dc06401f00bc01c004), (624,0x1ac4cbe1c507e83e41e80f1072030015c09c04802000fe061028008002200e), (634,0x1ac438a16007e83e41e80f107203801a80c0057024010007f030808003a011), (642,0x17e0aa816107882c40a004f022808003a011), (659,0x6b00e283f41f20f407883901980c0057024010007f0308140040011), (661,0xd6265f2fd071429c11007e83e41e20e406601b80bc050027808002200e), (667,0x197c38a0fd06002c415c0a004f8274132090), (686,0x197c38a12e07e83c41800b1057028013e09d04801b8030011), (780,0x75638197e8ba25540e284b81e20e406a02c013e09d04201b80c803e017804401c004), (782,0x65f0e283f41f00f1072030015c0a004f827412008003f8184030011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21983bb808660efa0219854280866091e0219815b808660cee0219868c808661006021981af808660676021982e080caa033b0d3500cec1214033b063f00cec13a4033b048100cec11f4033b04af00cec11dc033b047300cec123c033b060700cec11ec033b047f00cec1dbc033b08b700cec0d2c033b077f00cec1f6c033b0b9500cec046c033b010700cec1ddc033b075500cec00b4033b0a8500cec28d4033b049100cec0ae4033b02ff00cec36a4033b0d9b00cec2c3c1111003d869a800f61b32003d8248800f612e6003d8247800f60572003d830a800f608f2003d823a800f60432003d8378800f60f82003d816b800f605a2003d85fd800f60586003d815d800f60592003d823e800f60ed6003d83bd800f60fbe003d83bc800f6108a003d807f800f612e2003d83d6800f60256003d84e6800f60902003d8428800f609ca003d84b3800f609d2003d812a800f60502003d84d9800f60522003d801e8067608ae019d860680676068a019d826e80676181e019d80ba806761632019d858b80676108e019d84158067612ae0508801ec34d4007b0491001ec1bc4007b0779001ec0ae4007b077b001ec1394007b0973001ec0954007b0281001ec26cc007b0291001ec11f4007b0481001ec13a4007b0967001ec2114007b02bb001ec1854007b0479001ec11d4007b02c3001ec1eb4007b048f001ec2734007b012b001ec0b44007b0971001ec03fc007b083f001ec1f7c007b076b001ec2fec007b07c1001ec0b4c007b0835001ec05d4007b017d001ec05fc007b0181001ec1374007b07fb001ec0a9c007b06f9001ec2024007b0601001ec112c007b079d001ec0af4007b003d00cec28ec033b078b00cec151c033b02cf00cec0f3c033b02af00cec04c4033b046300cec035c033b050900cec1d7c033b029300cec06740ad1044b869a8112e0502044b815f8112e181e044b84168112e0322044b814d8112e01d2044b84208112e040e02cc812ac34d404ab06f1012ac11f404ab0481012ac13a404ab0779012ac0ae404ab0491012ac1dec04ab04e5012ac211404ab02bb012ac185404ab0479012ac11d404ab02c3012ac1eb404ab048f012ac273404ab012b012ac0b4404ab0971012ac03fc04ab083f012ac1dac04ab0bfb012ac1f0404ab0973012ac0adc04ab02550225c1e74089702bd0225c33740897017f0225c044c0897044b022dc0b4c08b70c0d022dc2c6408b704dd022dc20ac08b700c1022dc32440a11044b869a8112e0f82044b82398112e08ee044b82488112e0de2044b83bc8112e12ce044b823e8112e0902044b82478112e0256044b83ef8112e0ef6044b83b58112e106a044b84338112e017a044b82848112e19e605fc812ac34d404ab06f1012ac11f404ab0481012ac13a404ab0491012ac1de404ab0967012ac0ae404ab077b012ac139404ab0851012ac211404ab02bb012ac185404ab0479012ac11d404ab02c3012ac1eb404ab048f012ac273404ab012b012ac0b4404ab0971012ac03fc04ab083f012ac1dac04ab0bfb012ac1f0404ab0973012ac0adc04ab02550225c3034089703450225c0af4089705610225c3374089709b30225c044c08970291026e40d161a6a0345813380d1608ae034583bc80d1605720345824880d160ef60345827280d1612e60345841480d1616d6034583e780d1612fe034584e180d16186e0345810480d1612ca034582258089204ab0d35012ac0afc04ab07c1012ac11cc04ab0da70169408661a6a021986cc80866091e0219815c808661b420219807f808660432025581408095600be0255803080956068a025583ec8095604ce0255812a8116e08b6055782578155e08ee055782398155e0f76055782068155e114e0aca822dc34d408b70b19022dc124408b70973022dc123c08b702b9022dc185408b7047d022dc1dac08b7077b022dc1f7c08b70779022dc303408b70481022dc294c08b70977022dc139408b7079d022dc20ac08b7055d022dc0a4408b707bb022dc324408b70175022dc11cc08b70847025b409561a6a02558133809560502025582488095612e602558607809560f6e025584148095608e6025581798095608ee0255822d80956095e0255817a809560ef6025583bc809561382025584d48095613860255861b809561342025584b28095604aa056c81a2c34d4068b006101a2c0a04068b048f01a2c03fc068b049101a2c0ae4068b02b701a2c181c068b034502abc10e40aaf061d02abc12bc0aaf047702abc180c0aaf047302abc04ac0aaf002d02abc1eec0aaf08a702abc31fc0aaf05fb02abc02f40aaf066902abc155c0f3f077303cfc13a40f3f09e303cfc18fc0f3f049303cfc1e740f3f026903cfc17ac0f3f052103cfc272c0f3f0b5303cfc27fc0f3f0a5903cfc20d40f3f042d03cfc05d414ed079d869a81e76114e079d84b281e760922079d84b381e760872079d84b981e760572079d842881e7618b2079d827281e761736079d810181e760876079d811281e76046e079d810a81e7a0ee70d3503b9c229c0ee7096503b9c12440ee7096703b9c10e40ee7097303b9c0ae40ee7077703b9c2e640ee7085103b9c31640ee704e503b9c08dc0ee7020303b9c1e7c0ee7021501124155e1a6a0557805e8155e091e055780958155e05720557815b8155e0c0e055781478155e0ee6055782748155e0d3a055784f18155e0c7e055782498155e0aae079d813481e760bd6079d829081e761396079d867381e7614b2079d80ba820d20aaf0d3502abc10340aaf049102abc0ae40aaf0c5902abc2e6c0aaf0ac502abc10ec0aaf055703cec08dc15a50773869a81dce081a0773824881dce0c0e077383bb81dce17320773862c81dce046e0773856281dce15a605568334c34d40cd3048f0334c04ac0cd300ff0334c12440cd302b90334c0adc0cd306070334c24840cd30a5b0334c1d540cd304410334c07f40cd301fb0334c31640cd304e90334c2f4c0cd30ac70334c2ac40cd3063f0334c18140cd308f70334c22040925) (ReplayFast.packedGroup 3 0x255814c809560ef202558490809560eaa025580fe8095603f6025582578095609d202558279809561412025582718095608ee0255828a80956005a025585848095608e6025580bf80956020e025583db80956118a0255865d8095616d2025582fd8095619ca079880cec34d4033b07b100cec157c033b0d9900cec123c033b049100cec0ae4033b060700cec11ec033b047f00cec132c033b066500cec1214033b0b4900cec0d2c033b063f00cec13a4033b0b9500cec1204033b077f00cec1d54033b077700cec1dbc033b010700cec046c033b047d00cec1f6c033b04e500cec22dc033b04af00cec067404ab0219012ac0a3c04ab0b0f0444408661a6a0219830380866090a0219831f8086609d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3cf83db80f3e0f6203cf82af80f3e091e03cf824880f3e057203cf830380f3e16ca03cf808380f3e052603cf858780f3e110e03cf830580f3e13ea03cf835f819c205270d350149c11cc052707b70149c181c0527048f0149c28d4052702b70149c141405270da90149c124c15090255869a80956091e0255807f8095605720255815b809560c0e) (ReplayFast.packedGroup 0 0xf3e1a6a03cf823b80f3e08e6))))
def a2 : List (Nat × Nat) := [(30,0x3f81fa0f107203801800ae04f8240100061), (206,0xfe07e03c41c80e006002b812008003f0184040011), (268,0x1c50a704401fc0f106002740fc06e02f00c0040011), (298,0x7141f80f807203541800ae04e024010007f0308140040011), (329,0x2fc07142c20fe07c03c41c00c0058827010006102f008002200e), (418,0x65f0e283f41f20f1072037813208e), (487,0x1ac0c681c507f03f01e20e006a03401800ae04e021010006102f008002200e), (953,0xd6065d0e283f41e20e406a027c13a099), (974,0x1c507e83c41c80d404f8274132084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x367823b80d9e095e0367823e80d9e0ed6036783bd80d9e0fbe036783bc80d9e108a0367824080d9e13420367827280d9e09d20367814880d9e107a036780ba80d9e09ba0367844c80d9e161e04b0814ac34d4052b07b1014ac1244052b0973014ac123c052b02b9014ac181c052b047b014ac11fc052b04cb014ac1994052b0367014ac1214052b0b49014ac0d2c052b036d014ac0bfc052b02e9014ac18fc052b03e5014ac1034052b0c57014ac13a4052b0851014ac1204052b0755014ac1dbc052b0b57014ac11f4052b04e5014ac22dc052b04af014ac15a4052b029501e7c17ec079f043301e7c067c079f090d01e7c31fc079f057301e7c0d3c079f029d01e7c0a7c079f0c6b049240a561a6a0295814880a560c0e0295831f80a5609d2029583aa80a5608f60295823f80a560ede0295825080a560922029584b380a560efa029583bf80a56150a0295824780a5609fe029583ee80a560ada029580b180a56101e0295838180a56034204a480ccc34d40333003d00ccc1ec403330d9900ccc181c0333048f00ccc28d40333049100ccc18540333019d00ccc03fc0333029500ccc0f3c0333060300ccc0d240333034700ccc12bc033303e500ccc0d440333047d00ccc1dac0333077b00ccc1f7c0333077900ccc05fc0333014b00ccc12040333085100ccc259c03330cbb00ccc0a4403330bad00ccc274c033302e100ccc06b4033308cd00ccc1a040333054500ccc04bc0333061700ccc06640c0103cf869a80f3e052a03cf801e80f3e033a03cf83d880f3e0abe03cf86cc80f3e0c0e03cf824780f3e146a03cf824880f3e057203cf815b80f3e079e0405823e810160ed6040583bd810160fbe040583bc810160902040582728101609d20405831f810160906040582498101619be040580bf81016118a0405865d810160522040582718101608ee040582b48101608e604048271c34d409c70d990271c124409c7077b0271c214409c707790271c259c09c709d30271c06b409c705450271c11f409c704810271c13a409c7063f0271c124c09c7048f0271c03fc09c708670271c1f7c09c7012b0271c185409c705fd0271c138c0abb047302aec12dc0abb041d02aec06640abb0a4b02aec18040abb02b302aec04bc0b4d04e3869a8138e08fa04e382408138e09d204e3831f8138e092604e386cc8138e0c0e04e382478138e146a04e382028138e051e074481e7c34d4079f048f01e7c03fc079f060701e7c28d4079f02b701e7c12bc079f047701e7c11cc079f03cf0271c17ac09c705210271c1ddc09c70c570271c138c0abb04e902aec278c0abb0a5702aec14540abb063f02aec05fc0abb010702aec124c0abb08c502aec219c0abb05fb02aec18140abb043302aec33940abb041d02aec2b9c0abb0bef02aec10a40c1503cf869a80f3e092203cf81e78157612ce055d82578157608ee055d823981576091e055d807f815760572055d815b8157609ca055d82b4815760aba05c182748170613c605c1831f81706090605c1824981706161205c180bf81706020e05c184628170610ce05c182fd817060c0a05c180cf8170603e605c185cf81706161a05c183dd81706120a060c82aec116c0abb017f02aec041c0abb011b02ae415a61a6a05698248815a6057205698147815a6161e088882aec34d40abb04af02aec11dc0abb047302aec123c0abb012b02aec03fc0abb049102aec181c0abb055702aec2a140abb080102aec124c0abb08c502aec219c0abb05fb02aec18140abb019f02aec07cc0abb0b0d02aec2e740abb07ff03064155e0efa0557815b8155e08f60557868c8155e10060557833b8155e0c1a055783058155e0b82049e822dc34d408b7048f022dc03fc08b70607022dc0da408b7063f022dc120c08b70493022dc1c4c16050369869a80da6091e0369830380da6172a0369847c80da2079f0d3501e7c12bc079f047701e7c11cc079f048f01e7c04ac079f00ff01e7c0ae4079f02b701e7c181c079f092101e7c296c079f075501e7c07f4079f01fb01e7c13a4079f0ab101e7c138c079f051501e7c2c24079f017f01e7c041c079f011b01e7c2dbc079f08c501e7c0a44079f079901e7c17ec079f0b9f01e7c3394079f07bb01e7c19dc079f08ed05ae40a561a6a0295801e80a56033a029583d880a560abe029586cc80a560c0e0295824780a56146a0295824880a5612e60295815c80a56056e0295830a80a5604aa0295814a80f3e10aa03cf825a80f3e0c0603cf81a480f3e068e03cf817880f3e095e03cf82e880f3e07ca03cf807e80f3e078603cf83bd80f3e02ca03cf828280f3e099e03cf827280f3e05520538814ac34d4052b0d99014ac1244052b003d014ac181c052b048f014ac28d4052b07b1014ac0674052b0255014ac259c052b00ff014ac25cc052b02b9014ac0adc052b002d014ac112c052b047d014ac1dac052b077b014ac1f7c052b0481014ac2144052b04e5014ac0f3c052b04a3014ac13a4052b063f014ac120c052b0cdf014ac05fc052b0cbb014ac2314052b0291014ac17f4052b09a7014ac1584052b019b014ac1514052b027b014ac06ac052b07ab014ac2594052b0609014ac080c052b00f3014ac0534052b0225014ac0a540ba9044b869a8112e1b32044b82478112e005a044b80ce8112e0256044b83038112e146a044b83d88112e04aa044b807f8112e0572044b815b8112e08f6044b82578112e08ee044b82398112e0f6e044b81e78112e0bd6044b82908112e0eee044b84e58112e1416044b852c8112e09c6044b82748112e13c6044b80bf8112e020e044b841e8112e194a044b828a8112e16d2044b83cc8112e19ca05fa81e7c34d4079f047701e7c11cc079f07b701e7c1ec4079f055f01e7c3664079f060701e7c123c079f0a3501e7c1244079f097301e7c0ae4079f02b701e7c1394079f03cf0225c13a4089709e30225c2c040897063f0225c1414089701650225c120c089704930225c14e4089700fd0225c0f0c089703e50225c0aa4099d) (ReplayFast.packedGroup 3 0x3cf823980f3e091e03cf809580f3e01fe03cf823d80f3e08fe03cf81b380f3e02ea03cf80bc80f3e030603cf82c280f3e079e04058202812860bf604a182b681286077a04a1803c81286155e04a185f081262080b019f0202c1bcc080b0c870202c127c080b08b5030640f3e1a6a03cf825780f3e08ee03cf830380f3e08f603cf823f80f3e090603cf840080f3e14ca03cf867a80f3e0c1a03cf82fd80f3e033e0c8681b3c163406cf058b01b3c04b406cf012f01b3c306c06cf0483051b40be61a6a02f9824780be601fe02f9802f80be6050202f9824880be6057202f9830a80be608f202f9860780be605fa02f983db80be605e202f9817c80d9e0f6a0367823980d9e02560367801680d9e12e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66501e7c1dfc079f075501e7c1df4079f076f01e7c2d5c079f096701e7c1394079f029101e7c15a4079f03cf0202c124c080b0a630202c2a14080b0cf50202c05d4080b05fb0202c2994080b019f0202c321c0c1903cf869a80f3e052203cf824880f3e0c0e03cf83aa80f3e12ce03cf83b780f3e0efa03cf83bf80f3e10a203cf825780f3e08ee) (ReplayFast.packedGroup 1 0x1e7c34d4079f049101e7c315c079f085101e7c12bc079f047701e7c123c079f012b01e7c03fc079f097301e7c0ae4079f060701e7c11ec079f047f01e7c132c079f))))
def a3 : List (Nat × Nat) := [(204,0x7f03c41c80e006002b813e0900400184040011), (330,0x38a10007f03f01e20e406002b814009f04802000fc0610280070030011), (380,0x7142000fc07883901800ae04f827012008003f8184042011), (435,0x32e87142fc0fc04202000fe07903701900bc03e), (436,0x3811ac038a16007e03e018008003081780a0020), (487,0x6b032f07142000fe07e03e01e20e406002b814009f04e826412008003f818405e00e), (549,0x19781fc0fc07883901c00c0057027012008003080bc040011), (557,0x1ac038a16007e03e018008003f81840a0020), (683,0x3581974bf05540e285382200f104e82100dc05e02780c0040011), (692,0xc681c508003c41a80d00570240108031)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb869a802ee090a00bb831f802ee09d200bb8240802ee08fa00bb8257802ee091e00bb8303802ee08f600bb823f802ee069600bb83bf802ee0fb600bb83b7802ee0efa00bb83aa802ee00ba00bb857c802ee005a00bb8542802ee146a00bb8086802ee020e00bb808d802ee15e600bb8481802ee043200bb805d80666069e01998049806661112019982fd80666133a033a8027c34d4009f04850027c18fc009f04e90027c1204009f047d0027c12bc009f04770027c3664009f06070027c1ddc009f07550027c00f4009f03170027c0174009f0a850027c123c009f0a350027c1244009f02b90027c0adc009f0d9d0027c2d44009f050504d2400f61a6a003d86cc800f60922003d84b9800f6091e003d815c800f6056e003d830a800f608f2003d823a800f6007a004f80cc8013e0de2004f83e08013e05ae004f81688013e17f6004f81618013e0576004f81648013e05aa004f823e8013e0ed6004f83bd8013e0fbe004f83bc8013e108a004f841f8013e01fe004f84b88013e0f5a004f80958013e139a004f82408013e0946004f82728013e09d2004f80e98013e0502004f84d98013e0522004f865d8013e02ea004f80bb8013e02fe004f80c18013e09ba004f802780686057e01a180f980686098e01a180d08083e057a020f83c58083e01e6020f807c8083e0c12020f81678083e0436085e80d0c34d40343049100d0c1bc40343077900d0c259c0343077b00d0c21440343047d00d0c12040343084500d0c0aec0343061500d0c11e40343047500d0c0b0c034307ad00d0c123c034309cd00d0c2fec0343040d00d0c30040343096500d0c0684041f08d90107c321c041f07cf0107c0b1c041f0acf0107c332c058901f3869a807ce05aa01f38378807ce08fa01f38240807ce0ed601f3816b807ce0fbe01f38247807ce197601f380c0807ce01fe01f383bc807ce0ef601f38248807ce057201f3815b807ce05a601f382af807ce1aca01f38587807ce0a7201f38153807ce058a01f38154807ce0df201f382e2807ce101201f3828181d4a009f0d350027c0a44009f06f10027c11f4009f04810027c0b54009f004f00f9c0f0c03e7082d00f9c07b403e704c700f9c0aa403e7062300f9c133c03e7054f00f9c0b2c03e703a500f9c0e8c03e7014d00f9c07cc041f09c50284407b609d201ed831f807b6163601ed80a681f4a03a70d3500e9c366403a7049100e9c1bc403a7077900e9c259c03a7047d00e9c120403a707df00e9c128c03a7077b00e9c214403a702d700e9c123c03a7012b00e9c03fc03a7083f00e9c1dac03a702d500e9c0ae403a702b700e9c337c03a7017f00e9c231403a7083d00e9c0b2c03a7029100e9c030403a709a700e9c142403a7041d00e9c06bc03a7043300e9c067c03a70a4b00e9c24bc03a701ed00e9c1e9c03a7020f00e9c217403a7040700e9c113403a7022500e9c258c03a704690489406be1a6a01af815f806be0ac201af8336806be04f601af80d5806be10e201af80a68182203330d3500ccc00f403330d9900ccc123c0333049100ccc181c03330a3500ccc1ec40333055f00ccc0664035f028100d7c017c035f006100d7c0a54035f00ff00d7c0be4035f01af00e9c180c03a7034900e9c0d1c03a702e100e9c12bc03a703e500e9c315c03a7047d00e9c1dac03a707df00e9c1de403a7085100e9c120403a70a5300e9c128c03a7096700e9c25dc03a7029100e9c128403a7018300e9c074c079f033d01e7c067c079f06f301e7c321c079f034101e7c22d4065901d3869a8074e0ea201d383818074e068201d3846c81822035f0d3500d7c0be4035f028100d7c1ec4035f048f00d7c1244035f02b900d7c04ac035f002d00d7c0f3c035f047d00d7c1dac035f077b00d7c1f7c035f077900d7c2114035f048100d7c259c035f097700d7c1394035f04e900d7c1a74035f029100d7c18fc035f048300d7c124c035f0cbb00d7c05d4035f018100d7c060c035f01af00e9c11dc03a7056900e9c11cc03a709e300e9c226403a7065100e9c182c03a7060d00e9c074c17c501af869a806be09d201af8254806be050201af8248806be12ee01af8148806be0d3a01af815c806be09ca01af8247806be005a01af8095806be00c201af84b9806be0c2a01af823c806be035e0405825281016080a055d84298138e09ba06188252c34d4094b04910252c0ae4094b028f0252c0254094b0b0f0258410161a6a04058239810160502040582488101612ee04058148810160f420405834c8101609d2040584b38101610a20405824781016005a0405830a81016094a040582fe81016033e0405848681016190e0405867c812da035f0d3500d7c1244035f097700d7c0a44035f069d00d7c13a4035f096700d7c2144035f048f00d7c00b4035f02b900d7c1eec035f09e300d7c2264035f032f00d7c0a3c035f009300d7c2c3c035f053900d7c0c74035f0c8700d7c29bc035f01af02fe40cbe1a6a032f824880cbe12ee032f814880cbe0d3a032f827480cbe12ce032f842880cbe091e032f867380cbe0ca2032f849980cbe0bfa032f80cf80cbe121a032f864380cba079f0d3501e7c123c079f002d01e7c04ac079f02f901e7c03fc079f006101e7c0a04079f07b101e7c1244079f02b901e7c0adc079f060701e7c12bc079f047701e7c11cc079f07bb01e7c315c079f03cf0202c13a4080b09e30202c18fc080b04830202c124c080b04050271c25dc09c704e50271c0a4409c705690271c128409c701750271c060409c701830271c138c0abb05fb02aec230c094904e3869a8138e092204e384bb8138e052204e384b38138e10a204e3823b8138e033e04e384868138e190e04e383028138e15ba060c8252c04ac094b002d0252c1684094b00ff0252c236c094b0b430252c0414106504a182c6812861836058a8202c34d4080b04af0202c123c080b012b0202c03fc080b02810202c0ae4080b04410202c22c4080b0ac70202c17ec080b07990202c1814080b08db0202c04141591) (ReplayFast.packedGroup 3 0x77f005dc03fc01770973005dc276c0177058d005dc25c4017700bb00ccc18fc0333049300ccc36a40333012d00ccc368c033307fb00ccc1d340333023f0444402ee0f6e00bb83dc802ee005a00bb83b7802ee0efa00bb83aa802ee146a00bb823d802ee08fe00bb8321802ee16a200bb8086802ee022600bb8579802ee174a00bb8382802ee08d600bb8515802ee165600bb8500802ee079a04c08027c34d4009f0d990027c181c009f048f0027c28d4009f003d0027c1244009f02b90027c1214009f03170027c18fc009f005d0027c13a4009f07550027c1ddc009f04e50027c013c017702ff005dc02ec03330b9500ccc2b8c0333036b00ccc0ba4033307d900ccc099c03330b1900ccc20a41629))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb8027802ee01fe00bb8303802ee0176019980bf80666168e01998630806660c7e019985818124a01770d35005dc013c01770481005dc11f4017704af005dc180c0177003d005dc11dc01770473005dc1ee4017700c5005dc1edc01770d99005dc123c0177002d005dc04ac01770607005dc1ddc017702b9005dc124401770755005dc13940177) (ReplayFast.packedGroup 1 0x2ee1a6a00bb8240802ee08fa00bb8257802ee08ee00bb8239802ee0f6e00bb801e802ee0f7200bb86cc802ee091e))))
def a4 : List (Nat × Nat) := [(30,0x1fc0f107203801800ae04f8240100061), (39,0x7f03f41e20e4070030015c09004001f80c2011), (93,0x1ac01fc0fd07c03c41c80e006002b81380900400184040011), (215,0xdb616107003781800bb05b828413e09c048023810007f03e8184040010), (246,0x35885f01f80f804001fc0fa06102e01640a803c), (249,0xe283f81f80f807883b81c00d006002c0120080037018407c010), (407,0xd626352aa071425c0d4060028013e09d04c82100dc06401800bc01c004), (592,0x17e04202000fe07d03c81b80bc03e), (594,0x17e8ba21c508003c41a80d004200c405e011), (625,0x3ab1c0cbf45d12aa071425c0f1072035013e09d04201b80c803e017804401c004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1808d80346186a00d1841a803460c2e00d1814880346017e00d180f480346067a00d1814780346083a00d1858580346034a00d18153803460c1200d18068807260f9e01c9811e80726048201c984b180726110a01c9812e80726039201ea8068c34d401a306150068c185c01a306030068c12bc01a308450068c1de401a3077b0068c215401a3048f0068c124401a302b90068c0adc01a302970068c293c01a307530068c242c01a300e90068c0cb401a30c9f0068c1c2401a300d105284083e1a6a020f82748083e0c7e020f82498083e091e020f807f8083e0922020f815c8083e056e020f830a8083e08f2020f80958083e005a020f80a98083e08fa020f83b58083e0ef6020f83ef8083e0ef2020f84228083e06a2020f82728083e02fe020f80838083e0236020f84338083e147a020f86648083e0522020f805e8083e0f72020f83d98083e060e020f81848083e03d2020f804a8083e0126020f82588083e133a04b280f4c19dc03d3057d00f4c183c03d3027100f4c08dc03d3024900f4c293c0aa101a5821c8069604be01a580d2807a202a70d3500a9c123c02a700ff00a9c12bc02a7047700a9c11cc02a707b900a9c054c041f016f0107c05fc041f06ff0107c1184041f03d303fb4054e1a6a015380628054e095e015382478054e005a015380958054e09d20153831f8054e09260153828a8054e01fe0153815c8054e056e015382c68054e0b16015384338054e025a015380978054e0c0a015380db8054e021a015380898054e0dfe015381ea8054e0c66015380638054e0d42015383ae8054e02a6020f8672817ea036f046100dbc0f440fed01a1869a8068609d201a1831f80686092601a1821c8068601fe01a1830380686053201a1822c80686046a01a180fe8068603f601a182fa80686160e01a181598068602fe058a807ac34d401eb00bb007ac10e401eb004f007ac366401eb0607007ac123c01eb0a35007ac03d4034307d900d0c2c640a4d00f5869a803d6090200f5823e803d6095e00f58301803d6007a00f5823b803d608e600f583dc803d6018a00f586cc803d6091e00f58016803d6025600f58303803d60eaa00f5815c803d6092200f583bb803d609ca00f5807f803d6146a00f584b9803d601aa00f580b7803d602d200f580ba803d602fa00f580bf803d60f2600f5837f803d60e0a00f58235803d61ae200f58230803d615de00f583d7803d6079200f581e9803d608e200f58492803d6109a00f5831f803d60aae00f58249803d6051e00f58049803d6111200f58581803d6161600f58306803d6085a00f58120803d6052e0cd8806ac180c01ab00c5006ac00b401ab012b006ac11dc01ab0473006ac1ddc01ab077f006ac03fc01ab02ab006ac0adc01ab09db006ac163401ab058b006ac25c401ab00d5007ac043401eb0107007ac044c01eb011b007ac1e4c01eb06ff007ac1c1401eb046b007ac0f5401eb03cd007ac1ebc01eb0925007ac11c401eb063f007ac213401eb0493007ac33dc01eb0557007ac219c01eb012d007ac183401eb0889007ac181401eb05c303a6403561a6a00d5807f803560c0600d58095803560b1a00d581578035612e200d582c580356005a00d583bf80356092200d5815b8035608f600d5823f803561ae200d582308035611f600d581e38035607a200d5831f80356092600d5843380356025a00d58581803560c0a00d583a6803560fea00d5806a803d6156a00f581f0803d6050a00f580db803d6110e0922805dc34d40177004f005dc366401770607005dc123c01770a35005dc00f4017700bb007ac03d4034307d900d0c0684041f06030107c0c14041f04af0107c00ac09c101a1869a80686091e01a1807f806860c0e01a1851a80686092201a1815c80686056e01a180168068609c201a181f780686095e01a1823b8068608e601a184f1806860f7201a183db80686018a01a1827a80686021a01a182828068615ee09a4807ac34d401eb00bb007ac13a401eb063f007ac366401eb048f007ac013c01eb00ff007ac181c01eb0a35007ac00f401eb0491007ac25cc01eb02b9007ac0adc01eb0615007ac124c01eb0199007ac068401eb0855007ac12d401eb0603007ac0c1401eb02f1007ac11cc01eb04af007ac00ac01eb0b01007ac36a401eb077b007ac211401eb0119007ac052c01eb04e5007ac2c2c01eb02a7007ac1be401eb0809007ac03d4041f00430107c31c4041f08830107c1d4c041f000f0107c03a4193d01a1869a806861b3201a182478068601fe01a1830380686146a01a180d08083e02de020f80bf8083e08c2020f83fb8083e10ca020f81e98083e0dfe02ea80d0c34d403430d9900d0c123c0343002d00d0c13a40343063f00d0c124c034300ff00d0c181c03430a3500d0c0ae4034302b700d0c18540343047900d0c11d40343086700d0c0684041f076b0107c1f7c041f03510107c3324041f0ccf0107c041c041f07b90107c1ecc041f06ed0107c0c1c041f00bd0107c0c24041f01d30107c0254041f00930107c12c4041f099d02594074e13ea01d3833a81d4a03430d3500d0c36640343048f00d0c00b4034304e900d0c18fc0343049300d0c1454034300ff00d0c181c03430a3500d0c12bc0343047700d0c18140343047300d0c278c034307b900d0c1edc03430da900d0c031403430b0100d0c368c034308e100d0c33940bf50199869a806660d3a0199827480666091e0199807f8066605720199815b806660c0e0199814c806660ef2019984908066614b6019980fe8066603f6019982578066609e6019985588066614120199823b8066608e6019983dc806660f6e0199806280666160e019980868066602fe0199845182b6a01770d35005dc013c01770d99005dc181c0177048f005dc28d40177003d005dc1244017702b9005dc120401770755005dc1ddc0177047d005dc12bc01770477005dc11cc017707b9005dc1edc017700bb00ccc1f64033309a500ccc149c0333042500ccc27040333010d00ccc30cc0bf5) (ReplayFast.packedGroup 3 0x48f0063c03fc018f02b90063c0adc018f06150063c11e4018f012b0063c00b4018f052b0063c12bc018f04770063c11cc018f07b90063c0314018f06ff0063c1c14018f058d0063c162c018f03cd0063c0abc018f03d50063c21ec018f06330063c221c018f00c703ae403461a6a00d1807a8034609d200d1831f80346017600d1821c803461b3200d1824780346009e00d1807f803460c0e00d1851a80346007a00d182488034612e600d1815c80346056e00d1830a80346092600d181078034610aa00d1825a803460c0600d1818280346095e00d180158034608fa00d183b5803460ef600d183ef803460ef200d184228034606a200d185298034609ca00d182518034602fe00d18083803460232))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb8247802ee009e00bb807f802ee0c0e00bb851a802ee007a00bb8248802ee12e600bb830a802ee08f200bb805d8031e087200c7807a8031e01a200c783ec8031e163200c781278031e021a00c780bf8031e020e00c780898031e023600c78063804660c060119818280466068201198257804660056011982758046614a6052a8063c34d4018f) (ReplayFast.packedGroup 0 0xbb869a802ee1b32))))
def a5 : List (Nat × Nat) := [(93,0x7f03f41e20e4070030015c0900400184040011), (106,0x1ac0cba6340e285f81f00f107202b813a09004001fc0c2050027808003e011), (169,0x1ac4cbc1c507c039018009e04802000fe06102800bc040011), (204,0x6b10e283901aa0c0057027813808003f81e40c2020), (208,0xd620fe07e83e01c00d5062830013a08003f81b80c204f02280f804001f), (210,0x3f41b60be05d82c813a03a), (219,0x6b10b003e010007b03081780a0020), (233,0xcbe554088031410006102f013c08a030010007402200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cd0068c06240d0900c1869a803060de200c1823e80306090200c182748030617f600c182838030605a200c184b8803060f8200c1830a8030608f200c18576803060fd200c1832f80306113a00c18163803060a1200c1825880306133a02ca805dc03fc017706ff005dc0f4c08c1004f869a8013e007a004f86cc8013e091e004f82488013e0572004f815b8013e0c2a004f823c8013e08ea004f83038013e08f6004f823f8013e146a004f8027802ee0f6200bb82af802ee017600c181408030600ba00c184da8030610da00c184ae80306062a00c18182803060f6600c1818b8030615fa00c181898030608e600c1820680306005a00c1807f8030608ee00c182578030608fa00c183b5803060ef600c183ef803060ef200c182408030609ca00c182dc80306094a00c180608034602fe00d1808380346021e00d180888034602ca00d1846280346107a00d1843380346061200d1814880346060e00d1821980346083a00d1821580346084e00d181418034601a200d583a9803560c1e00d5844a8035601aa01198587812c201a3040d0068c35ec01a3073b0068c212401a306630259403061a6a00c1830a8030608f200c186cc80306007a00c1805d8030610da00c182398030608ee00c18257803060ef200c1815c80306092200c183bd8030609ca00c1802e80306060a00c18027803060f6200c182af80306094a00c182dc80306091e00c1818b8030601fe00c181888030612e200c1823a80306136a00c184ae80306081a00c183038030608f600c1823f8030615fa00c183d980306062a00c1814080306146a00c184b980306033a00c180ba80306030200c1806880306052200c18060804661902011981838046608660119820e8046608560119821380466023201c18231807060c9601c1806a8070613f601c184b280706161e01c1841d830ea033b0d3500cec11f4033b048100cec1de4033b07df00cec1dec033b076b00cec123c033b00ff00cec1034033b031300cec0c14033b049100cec0ae4033b08c500cec20f4033b086700cec0c24033b029100cec0c1c033b043300cec1074033b042b00cec109c033b011900cec118c033b064b00cec0354033b09fb00cec2594033b0b0f00cec20ec18750119869a80466057201198186804660f9e0119807c804661756011982ce8046605360534806ac10ac01ab041d006ac103401ab0463006ac192c01ab09fb006ac259401ab01c1006ac20ec187500bb869a802ee009e00bb83d8802ee0abe00bb86cc802ee0c0e00bb8247802ee146a00bb801e802ee092200bb84b9802ee057200bb815b802ee0c2a00bb80ce802ee01fe00bb805d8035601aa0119842a80466096a0119830180466060a011981a380466095e011980158046606a20119823e804660ed6011983bd804660ef20119842280466020e0119808d804660902011985298046609ca0119807a80466051e011984be804660a720119858780466110a0119858880466048e0119811e8258a01eb0677007ac15f401eb06e3007ac1d4c01eb0a51007ac0e0c0cb900d5824780356057200d5815b8035601ea00d580628035601aa0119823e804660ed6011983ef80466090201198274804660c7e01198241804661976011980bf8337a01ab0d35006ac123c01ab0607006ac12bc01ab0153006ac116c01ab017f006a403d61a6a00f58247803d6005a00f58095803d601fe00f58248803d6057200f5815b803d60c2a00f5823c803d60f7200f583d9803d6062600f58239803d608ee00f58257803d60ef600f583bc803d6108a00f581a8803d609ca00f58252803d6020e00f5808d803d60cee00f582be803d60dc600f583a9803d614a200f581c18197201770d35005dc36640177048f005dc013c0177019d005dc03fc017707b1005dc157c01770607005dc28d40177003d005dc124401770973005dc0ae401770615005dc0954017700bb007ac12d401eb0603007ac0c1401eb0349007ac0d1c01eb02f1007ac11cc01eb04af007ac00ac01eb03e5007ac0d4401eb00fd007ac0f0c01eb0da9007ac1dec01eb0165007ac133c01eb04e5007ac0aa40a7100bb869a802ee1b3200bb8027802ee0c0e00bb8247802ee146a00bb80ce802ee0f6200bb812a802ee01fe00bb82af802ee007a00bb8248802ee057200bb815b802ee0c2a00bb823c802ee08ea00bb8016802ee089600bb823e802ee0ed600bb83bd802ee0fbe00bb8240802ee09ca00bb8274802ee0c7e00bb8241802ee092600bb866f802ee02fe00bb8083802ee199200bb83dc802ee0f6600bb8376802ee094a01d28027c34d4009f003d0027c3664009f04910027c0ae4009f06150027c11e4009f04750027c013c017700bb007ac0a0401eb005d007ac26d401eb086d007ac257401eb0473007ac11dc01eb04af007ac1dec01eb0779007ac03d402330267008cc2c640233082b05b5403d61a6a00f58239803d61b3200f5823b803d6095e00f583bc803d6017a00f5823e803d6090200f58274803d60c7e00f583ef803d60ed600f58188803d612e200f58182803d60c0e00f5823d803d608fe00f58247803d615fa00f583d9803d601fe00f58249803d6018e00f580ba803d6030200d0805ec34d4017b040d005ec0c14017b0615005ec0a44017b00bd007ac030401eb0c81007ac0c1c01eb041d007ac10ac01eb01a5007ac259401eb0195007ac31440a1500d1869a8034608e600d1823b80346095e00d1823e80346090200d18274803460c7e00d18249803461b3200d183bc80346057200d18248803460ef600d1827280346108a00d183b580346091e00d180168034612e600d1830a8034608f200d1826e80346113200d1858580346096200d1815380346048200d1811f803460c2600d183a68034601d200d180968151a018f0d350063c11dc018f04af0063c11f4018f04810063c1034018f03050063c1854018f08670063c28f4018f03070063c0a44018f00bd0063c3204018f042b0063c1074018f01a50063c2594018f0c510063c06540a15) (ReplayFast.packedGroup 3 0xc9830a8032608f200c9823a8032605a600c986648032602de00c980ba8032602ee00c980bd8032602fe00c980c08032609ba00c980f980326161600c98153803260df200c98404803260c0200c9805d80326050200c984da8032612ba00c9821c80326081a00c98068803260a1200c9821580326032a00c98601803260a1a00c98285803260aea00c98166803260f9e00c9814d80326088a00c9813680326046e00c982d4803260d6200c9806480356042a00d5823780356080202248068c34d401a3048f0068c0b2401a3012b0068c03fc01a307c10068c185401a3050f0068c0ecc01a301310068c1ff401a308ff0068c151c01a303a30068c09dc01a3029b0068c03a401a3009f0068c210401a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc9806280326108a00c985fd803260a0e00c9824780326025600c981688032612e200c9841f803260ef200c983ef803260ef600c983b5803260f8200c98248803260572) (ReplayFast.packedGroup 0 0xc9869a803260de200c9823e80326090200c982748032605ae00c98164803260582))))
def a6 : List (Nat × Nat) := [(39,0x1fc0f107203801800ae04802000c2011), (93,0x58023c08003f81840b605002780bc04001f), (94,0x5f907f03f41a80c0057028013c09d04c81fc07e01e), (96,0x12e0788390180090037019007c030017807c020004), (99,0x17e42fc0fe07e83501800ae050027813a09904001fc0f206402f015009e01e), (100,0x38a0fe07c03c41dc0e0068030015c09e04802000c2010), (122,0x32f955029c11006282100dc05e028013c08a030010004401c004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11781478045e039e011780648045e0656011786898045e06760117802b8045e00d60117803e8045e05d20117860b8045e0d7a011785b58045e145a0117826c8045e054e011781bf81522022b0d35008ac3664022b048f008ac181c022b047b008ac11fc022b0485008ac18fc022b04e9008ac1dbc022b08b7008ac1d54022b02b9008ac1244022b0777008ac1394022b084b008ac2a14022b077d008ac196c022b0973008ac0dac022b0b95008ac0434022b0107008ac052c022b00c9008ac2c2c022b02a7008ac0354022b034f008ac245c022b0c4f008ac0a44022b0353008ac18f4022b0629008ac18ac022b0925008ac0f340a8d00d5869a80356092200d583038035609d200d583bb80356109600d58247803560efa00d5832d80356090200d5823e80356121200d582fd80356132200d581488035616ee00d5857d80356123e09248064c34d4019304850064c18fc019304e90064c2a140193048f0064c181c0193028f0064c07440193080301954013e1a6a004f818d8013e090a004f831f8013e09d2004f82408013e08fa004f82578013e08ee004f82398013e0f5e004f86cc8013e091e004f83038013e08f6004f823f8013e0ede004f845b8013e0eaa004f815c8013e0922004f83bb8013e09ca004f83bf8013e146a004f801e8013e12e6004f82658013e0cca004f84b38013e009e00c981408032600be00c98030803261b3e00c984d98032605fe00c98174803260f6200c982af80326169200c981b68032603ee00c980fa80326169a00c981a78032606a600c981958032600ca00c98585803260a7200c980628032606be00c986368032601f200c9814e8032618d609248062c34d4018b04910062c0ae4018b04630062c084c018b0b1304bc401961a6a006581f280196090a006583038019608f60065823f80196051e006580e780196067600658553801960732006583688195a009f0d350027c3664009f04910027c181c009f04850027c18fc009f04e90027c1d54009f09670027c00f4009f07770027c212c009f0a850027c123c009f0a350027c0ae4009f047b0027c11fc009f04cb0027c1994009f004f0032c0ac400cb07b10032c32e400cb0bd90032c0ba400cb028f06894013e1a6a004f82428013e0c7e004f82748013e0902004f823e8013e095e004f823b8013e1b32004f83038013e0eaa004f815c8013e0922004f83bb8013e09ca004f85428013e007a004f84b98013e091e004f81b58013e172a004f80838013e0296004f8027801960abe006581b680196169a00658195801961006006582e280196051e006584428019606b200658585801960a720065812380196047a09628027c34d4009f0d990027c1244009f09730027c181c009f04850027c18fc009f04e90027c1d54009f02b90027c1ddc009f04e50027c0194009f02e90027c1e74009d0065869a80196090a0065831f8019609d20065830380196091e006581b580196172a006580838019608f60065823f801960ede0065845b80196150a006583be801960cb6006583bb801960eaa0065851a8019609220065815c801961a1a006581478019616160065815380196193a006584748019606560065800480196048203588027c34d4009f04850027c18fc009f04e90027c3664009f06070027c123c009f036b0027c2e54009f01170027c0454009f04810027c11f4009f04af0027c11dc009f04730027c11ec009f047f0027c1dbc009f08b70027c00f4009f04910027c1ddc009f084b0027c2a14009f077d0027c196c009f0a350027c25cc009f02ff0027c0a4c009f0da30027c26b4009f0ae50027c0d4c009f004f0032c0a4400cb0c630032c26041109004f869a8013e069e004f81d98013e0742004f81dd8013e091e004f83038013e08f6004f823f8013e090a004f831f8013e09d2004f83b78013e116e004f83be8013e17ea004f85428013e121e004f82488013e160a004f86388013e0be2004f84dd8013e06be004f81598013e0512004f81f08013e0492004f84138126a007b0d35001ec3664007b0491001ec25cc007b048f001ec0ae4007b0615001ec11e4007b0475001ec00f4009f004f0032c1bc400cb07c10032c0b5c00cb02d10032c2fec00cb02c90032c0b0400cb047d0032c1dac00cb077b0032c1f7c00cb07790032c211400cb083f0032c03fc00cb09710032c04ac00cb05070032c031400cb04810032c139400cb04e90032c032400cb00d50032c0a0400cb09b50032c257400cb040d0032c10bc00cb01190032c0b5400cb0cbb0032c05d400cb017f0032c137400cb04c70032c067400cb05090032c262400cb029d0032c202400cb01c10032c0b3c00cb07cf0032c03e400cb02310032c309c00cb0acf0032c283400cb05350032c11bc00cb02c50032c0f2400cb03c50032c09b400cb006502ec40706081a01c184c480706085e01c1815c80706043601c18122807060c9601c1845c80706148a01c184b1807060ab601c1842480706083e01c1812982842033b0d3500cec0aa4033b02c100cec0314033b06f100cec11f4033b048100cec1dac033b07df00cec123c033b011900cec0b54033b0cbb00cec05e4033b042f00cec1034033b012b00cec1244033b02b900cec143c033b019d00e0c0b3c038307cf00e0c140c0383023100e0c309c0383061b00e0c16ec0a15019d869a80676081a019d810d80676049a019d810b80676058e019d8509806760ade019d81e0806760596019d813d831ea02330457008cc099c02330b19008cc30140f9d00d5869a803560de200d5823e80356090200d5827480356018a00d584228035617f600d5828380356091e00d580958035605a200d584b880356107e00d583ef803560ed600d583e080356092200d5815c80356056e00d5830a8035608f200d580688035609ba00d586068035605aa00d5865d8035602fe0cde8068c11f401a304810068c13a401a300c50068c20fc01a308450068c1dec01a3076b0068c023401a301750068c044c01a308a30068c02ec1011) (ReplayFast.packedGroup 4 0x115869a8045609020115823e80456095e0115823b80456007a011580e8804560c16011580e7804560c1a011581cc80456051e01158239804561b3201158303804560eee011583aa80456009e0115824780456146a0115815b80456022a011785428045e09260117807d8045e020e011780878045e19860117844a8045e0f6e011783388045e0f3a0117800e8045e15120576807dc34d401f70777007dc1d5401f70481007dc03fc01f70491007dc118401f70417007dc2c0c01f700fb03db404561a6a011581478045609020115823e80456095e0115823b8045608e6011586cc804560c0e011583bb804560efa011583aa80456091e0115851a804560cb60115840180456020e0115808a8045e09260117831f8045e1a26011785a38045e0f76011783ce81eda022b0d35008ac1204022b047d008ac12bc022b0477008ac11cc022b0607008ac1ddc022b0755008ac123c022b00ff008ac1244022b041706d44013e1a6a004f86cc8013e0c0e004f82478013e146a004f801e8013e0922004f815c8013e056e004f823d8013e08fe004f82658013e0cca004f82428013e0c7e004f85428013e09d2004f82408013e0eaa004f83be8013e0eee004f83b78013e08fa004f832d8013e116e004f82578013e08ee004f82398013e009e0115818b8045610da0115808a8045e0562011783d88045e114a0117866a8045e17b2011786838045e06a6))
def a7 : List (Nat × Nat) := [(30,0xfe07883901c00c00570240100061), (39,0x1fc0f1072038018009004001f80c2011), (50,0xfe07883001620af04001f80fa07903200ec06e029), (98,0x7141f00ed07483901bc0d006682bc150084), (100,0x38a11007f03c41800b105781f8040011), (104,0x75632f955038a12f07202000fe06102780bc04001f), (106,0xe045540e284781dc0e406002c015e05e01b808003e011), (125,0x1ac0cba5d00e285801fa09f04001fc0f2061028013c040011), (138,0x1ac01fc0fd07c03c41c80e006002c413e0900400184040011), (140,0x197c38a0fd07c83c413a099)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa582cf80296053600a582308029613c600a5815c80296092200a58452802961a0e00a5815b80296095e00a5823b802960c1600a58306802960e4e00a580b480296014a00b1805880716038a0213866a8084e0bf6021381dc8084e041e021383028084e0742021381d78084e01720213831c82712041f0d350107c0ae4041f04910107c1394041f09730107c3244041f0a7f0107c20ac041f09c304b2407161a6a01c582478071601fe01c5824880716057201c5815b807160c0e01c580fe8071603f601c585048071619da01c58529807160f7601c585b58071617ee01c585fe80716055e01c582fd807160b1a01c580578169a033b0d3500cec0454033b04e900cec18fc033b0d9900cec123c033b004f00cec03fc033b060700cec28d4033b003d00cec1244033b049300cec0674038b01c50107c11cc041f04770107c12bc041f077b0107c0d44041f09ad0107c2b94041f017f00e0407161a6a01c58274807160c7e01c5824980716092201c580c6807160c0e01c5824780716146a01c584b980716057201c5815b8071613c601c5808b8071602fe01c5808380716041e01c583bd807160bd601c582908071614b601c584e580716095e01c5852c80716107201c5823b80716052201c5826f80716042601c583058071617de01c5844280716038a02158612807ca04270d350109c1244042702b90109c0adc04270b450109c2f2403e5020f869a8083e0236020f80838083e02fe020f82488083e031a020f82478083e01fe020f84d68083e15ca020f80e08083e03e6020f83b58083e0fbe020f83bc8083e03d2020f841c8083e0522020f84d78083e1302088480f9c34d403e7014b00f9c05fc03e7048f00f9c0adc03e704af00f9c17ec03e7060500f9c02e403e70c0900f9c0ecc03e7013100f9c202c19ad01c1869a80706091e01c1830a8070608ee01c1825b80706095e01c182fe8070601720862808bc13a4022f063f008bc124c022f00ff008bc1f1c022f0b09008bc2ec4022f0775008bc120c022f0b63008b406761a6a019d8274806760c7e019d8249806761b32019d82478067601fe019d830380676146a019d815c80676056e019d830a8067608f2019d81478067603a2019d80e7806760382019d80ce807ce090601f38584807ce020e01f38088807ce023601f380a5807ce02ca01f380f5807ce13c601f383de807ce08e601f38259807ce0b8a01f3823b807ce0e7601f383a9812ba03d70d3500f5c123c03d701e900f5c12bc03d7047700f5c182c03d707270306407a6056e01e9868a807a606ea01e9838e807a6057201e983b5807a614a600f480e4c34d40393048f00e4c0ae4039302b700e4c1de4039301fd00e4c07ec039304af00e4c13dc0393047700e4c1c9c0c1901c1869a8070609d201c1831f80706092601c1830380706091e01c1851a80706057201c18134807060ef601c182f5807060a4201c181fd80706095e01c1827b8070608ee01c18239807060c1a01c184f1807060e4e01c1832d80706020e01c186d48070619de059e80cec34d4033b01cf00cec0744033b028f00cec13a4033b063f00cec124c033b061500cec11e4033b047500cec1a6c033b07ad00cec1a64033b0d9900cec1244033b018d00cec123c033b00ff00cec181c033b0a3500cec25cc033b02b900cec0adc033b019d00e0c11cc038304b100e0c12cc0383082300e0c11dc038304af00e0c1dac038307df00e0c1de40383035100e0c294c0383096700e0c13940383010b00e0c05fc0383010700e0c043c0383083500e0c1c9c0383089500e0c0a440383084d00e0c1d4c038309b300e0c00740383057700e0c001c038304ab00e0c1e740383019b00e0c1ed40383054500e0c09ec17e5019d869a80676051e019d8274806760c7e019d8249806761b32019d82478067601fe019d830380676146a019d815c80676056e019d830a8067608f2019d84f180676022e019d8083806761a2a019d832c806760e3a019d8138806761b52019d820a806760f3a019d83dd80676000e019d848282f5a022f04e9008bc18fc022f0493008bc03fc022f059f008bc2ec4022f0865008bc03b4022f0ba9008bc1edc022f079d03dd404561a6a0115801e804561b320115824880456031a0115824780456009e0115807f804560c0e0115851a8045605720115815b804560902011583aa804560eee0115823e8045612ce011582578045608ee0115823980456022a011783d88045e114a0117866a8045e1972011784d28045e1a0e011782fd8045e0f76011785448045e051e011780e78045e0c16011781da8045e0c1a011781dc8045e022e019d808480676020e019d808780676185a019d8482806760cd6019d8426806760f5e0470808bc0adc022f05af008bc19c4022f0797008bc0074022f007d02bb404561a6a011582408045608fa011582578045608ee01158239804561b3201158303804560eaa0115815c804560922011583bb8045609ca011584b3804560ede011583bf80456009e0115824780456146a0115801e8045612e60115823d8045608fe0115808a8045e1616011784d68045e15ca011781538045e0bf6011783028045e01720117808b806760abe019d822d80676169a019d829c8067602fe019d80b280676018a019d85f48067610d6019d824f8067601f20482808bc02e4022f076f008bc1ddc022f0755008bc1dfc022f0a35008bc11ec022f047f008bc045c033b049300cec18fc033b0d0900cec2fa4033b07bb00cec05fc033b079d00cec2d1c0f6d0117805c8045e0efe0117807f8045e08f60117823f8045e01f6011781d98045e0262011780bf8045e0296011782e38045e0a32011782c68045e0a8e011784b88045e0992062a808ac34d4022b0481008ac11f4022b04af008ac11dc022b0d99008ac123c022b004f008ac03fc022b0607008ac28d4022b003d008ac0a3c022b01d1008ac073c022b060b008ac1834022b0115008bc116c022f0107008bc052c022f0d19008bc2a14022f0801008bc2dc40925) (ReplayFast.packedGroup 3 0x4af010cc13dc04330477010cc1c9c04330bef010cc18340433028f05e6408561a6a0215815c80856092202158452808561a0e02158109808560392021580f580856051e09a48109c34d4042704910109c25cc042702b90109c073c0427024b0109c10dc0427057f0109c1e240ed901c5869a80716114a01c5824880716031a01c582478071601fe01c5830380716146a01c5815c807160f8e01c582cf8071608c201c5814d80716053e01c5827d80716016201c58052807160bd601c582908071607f201c581fe8071619da01c583dd80716085e01c584e3807160336053c8058c34d4016304910058c0ae4016302b70058c1de401630cdd0058c259c0163034503dd402961a6a00a582478029601fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x219845280866091e0219807f8086605720219815b808660b3e0219866e8086605360219842980866041e021983938086602d201c080e2c34d4038b02b900e2c1244038b08a500e2c341c038b048f00e2c03fc038b060700e2c28d4038b09e300e2c071404330107010cc046c04330215010cc1dec043305eb010cc1484043303ff010cc0fec0433) (ReplayFast.packedGroup 0 0x8661a6a0219823b80866095e021983bc808660ef6))))
def a8 : List (Nat × Nat) := [(82,0x3589978ba01c50b003f41f20f1072030015e0ac04202000fe06102a0140040011), (88,0x32f974038a16007e83e41e20e404f823810007f030814009e020), (138,0x35803f81e20e4070030013e0900400184040011), (139,0x3589974ba01c50b003e01e20e4070027c10007f030814009e020), (206,0x7f03e01e20e4070030013e0900400184040011), (224,0x2fc87142fc0c005d02d810007f), (226,0x6b12e807141fa0f907a03c41c80e006002bc13e08003f8184040011), (228,0xaa81c508803541800ac0540140040011), (244,0xd6265f2aa071429c11004201fc0bc05002780c0040011), (245,0x1ac4aa81c50a704401800ac05402100fe05e02800c0040011), (249,0x358997838a16107203001740b604001fc0f2061), (263,0x38a10007e83e41e20e406c035016e084), (265,0xe284001fa0f107202bc15a084), (266,0x6b12aa071429c11007e83e41e20e406002bc10807f02f0140040011), (268,0xbf21c50b003f41f20f1072030017409804001fc0c205001680a4040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43500c6c0634032707b700c9c07f403270a5f00c9c1814032700d900c9c2c2c0327099100c9c11b4032701cd00c9c113c0327096300c9c16fc0327024300c9c35640327080d00c9c1e140327021100c9c08340327021d00c9c21240327096500c9c064c108500d9869a803660c0e00d983bf80366091e00d980158036608f600d9823f80366099600d981478036603a200d980e7803660c1600d983068036601e200d98249803660c7e00d9848780366150a00d98329803660e4e00d9802b8036601b2021983828086619c6078c8078c00ac01e300ff0078c369401e301310078c007401e307950078c18c401e300570078c05a401e3006b0078c04e401e300f1010cc2ddc043309db010cc205c0433058d010cc21e4043303dd0524407f61a6a01fd8248807f6085601fd85f5807f603e20aea80c6c34d4031b0d9900c6c0ae4031b049100c6c181c031b075500c6c1394031b003d00c6c212c031b011500c6c1ee4031b048f00c6c013c031b00ff00c6c25cc031b027d00c6c14cc031b018d00fec2c2c03fb099100fec11b403fb01cd00fec113c03fb096300fec090c03fb0d5900fec203403fb078500fec084403fb020d00fec2b541091018d869a8063604fa018d8247806360056018d8303806361b52018d8149806360926018d831f82d42022b0d35008ac013c022b003d008ac3664022b0491008ac0ae4022b018d008ac045403fb028100fec017c03fb006100fec07f4043307b1010cc229404330205010cc11cc04330477010cc12bc04330779010cc259c04330345010cc214c0433077b010cc34d404330473010cc11dc043304af010cc211404330779010cc185404330479010cc0ae404330491010cc229404330d07010cc12c404330973010cc123c04330213010cc12cc04330823010cc025c043304e5010cc3354043309b3010cc17f404330291010cc07dc04330863010cc12dc04330171010cc05cc04330c17065b408160f6e020583dd80816081a0205845382b2a04070d350101c1244040706070101c1204040707550101c11f4040709670101c12bc04070cb90101c11dc0407047303dd407f61a6a01fd808a807f600c201fd802f807f6050201fd86cc807f6091e01fd8027807f601fe01fd8303807f6146a01fd801e807f6092201fd815c807f6040a01fd8274807f60c7e01fd8249807f603fa020383bd8080e0a420203852d8080e07f2020381fe8080e09ce020382578080e163e020384fd8080e18be0203823b8080e0842020380f98080e08e6020383db8080e183e020385668080e05360203814f8167203fb0d3500fec13a403fb063f00fec124c03fb028100fec00f403fb0d9900fec124403fb018d00fec123c03fb00ff00fec25cc03fb02b900fec185403fb047900fec07f4040704730101c11dc040704af0101c1dac040707df0101c1de4040708450101c294c040709670101c1394040709b30101c0a44040701f70101c07d404070ccf0101c12dc040705fd0101c05dc040701790101c0e84040703b30101c04c4040709cf0101c2744040705ed0101c0a14040702770101c14c40407027b0101c272404070203010cc303c04330853010cc336c0433046f010cc2b4404330979010cc14b4043304b3010cc2f940433052f010cc073c0433020705854080e1a6a020382488080e031a020384b38080e0a62020384b98080e0572020382728080e1366020380fa8080e0432020383da8080e0fe2020382378080e12f20203850a8080e040602258201808960a96084080fec34d403fb04e900fec18fc03fb049300fec1a7403fb028100fec00f403fb0d9900fec124403fb018d00fec09fc03fb048f00fec03fc03fb02b900fec0adc03fb07b700fec1eec03fb021900fec157c03fb048300fec0f9403fb01fb00fec11f403fb076b00fec1f7c03fb077900fec294c03fb04a300fec259c03fb04e500fec24b403fb0d1700fec317c03fb0b4d00fec0a4403fb0cbb00fec060403fb018300fec07f4044b03210112c0d34044b05c50112c1ae4044b0d4d0112c23f40ea501fd81f2807f611be01fd8381807f60c1e01fd846c8182203f70d3500fdc1edc03f7028100fdc09fc03f7048f00fdc03fc03f7049100fdc12bc03f700cd00fdc24b403f70d1700fdc317c03f7029100fdc181403f705fb00fdc2b2403f703bd00fdc053c03f70105036a403361a6a00cd82578033607ca00cd824780336057200cd815b803360c0e00cd82208033603fa00cd80fd80336116200cd856380336141200cd82fd803360c0a00cd852980336029e00cd805c8033609a600cd83fe8033618d200cd806682d7204330d35010cc103404330491010cc0ae404330439010cc1e74043308a7010cc316404330c7f010cc116404330235010cc110404330c67010cc1e94043305f5010cc073c04330423010cc22bc0b790205869a808161b32020582488081612e602058247808160572020583038081608f60205823f808160902020583bf808160eaa020583be808160eee020583b78081616ae0205823e8081612ce02058272808160522020580fb8081603ea02058257808160c0a020582fd8081608ee02058239808160f6e020583dd808160f3a020582af80816169a0205830580816033a020580b88081602e6020580bc80816038a0205829c8081612fa02058062808160f0a0205811e80816040a021984b18086608a2097880e2c11cc038b028f00e2c073c038b060d00e2c0e64038b03b900e2c305c038b0be1065b4067617d2019d8249806760906019d80a78205a022b0d35008ac00f4022b0d99008ac1244022b018d008ac013c022b0607008ac123c022b0a35008ac25cc022b02b9008ac1854022b0479008ac0454033b019d00e2c1ec4038b07d900e2c2294038b0d0700e2c071404330473010cc12c404330477010cc12bc0433077b010cc1de404330213010cc259c043304e5010cc3354043304b3010cc0d14043302190112c05fc044b01c10112c07dc044b098f0112c3244044b05610112c2c641055) (ReplayFast.packedGroup 3 0xff0103c0434040f017f0103c052c040f09510103c276c040f0a390103c1be4040f09710103c2924040f09250103c1324040f012d02c64068e1a6a01a382068068e0eaa01a382408068e092201a3815c8068e08c201a386c88068e053e01a3824b8068e183a01a386598068e040e01a384248068e0ae201a380d182c9a039b02b700e6c0a3c039b01d100e6c073c039b060b00e6c1834039b0da500e6c1e54039b03b900e6c01f4039b010703cb4064e017e019380158064e01fe019386198064e11ea0193808682c0a031b0d3500c6c3664031b02b900c6c1244031b060700c6c1d54031b04e500c6c11dc031b003d00c6c212c031b011500c6c1ee4031b004f00c6c123c031b0a3500c6c25cc031b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf183dc803c6005600f18027803c601fe00f1851a803c6007a00f184b9803c6031a00f182fd803c6017e00f185ed803c6092600f180c9803c60f6e00f1821c803c6039a00f18585803c6054e00f18103803c61b2200f180d1803c6092e00f182b5803c60c0a00f18120803c618c600f18305803c60c1a00f18442803c2040f00bf0103c1dfc040f) (ReplayFast.packedGroup 1 0xf1869a803c61b3200f1815c803c6092200f18303803c60eaa00f18272803c60ede00f183bf803c6090200f18257803c608ee00f18247803c6022a))))
def a9 : List (Nat × Nat) := [(102,0xd6265e0e283541800a004f827413208003f81f40f205e), (108,0x6b02fc07141f00f106002c415e08003f81840a003e01b808003e011), (120,0x6b032f17401fc0fd07c03c41c80e006002641200840400184040011), (138,0x1fc0f1072038018009f04802000c2011), (206,0x35785f81f80f804001fc0c805402780f8076037), (226,0x6af2fc04e825812807f03f01e20ba05882bc07c03b01b80a4022004), (230,0x3581974bf01c507882c415e08003c81840bc04f01d808002200e), (253,0x3589978ba01c506002bc13e09904202000fe07d03c818404201c), (254,0x7141c80d406802f01760b70578274132084), (257,0x6b00e283f41f20f1060027c11c018), (258,0x17402000fd07c83c418a0a004f8240038018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48f003bc0ae400ef0615003bc11e400ef0ccf003bc05dc00ef0181003bc01dc016b046d005ac2c2c016b0285005ac0a9c016b009f005ac0e8c1639007780c0801de02e6007780b8801de108a0077815c801de056e00778147801de03a2007780e7801de096200778259801de1046007785e3801de10f20077865b801de0ea600778412801de00220077803b802d6024605408024c34d4009301150024c36640093048f0024c013c009300ff0024c181c00930a350024c00f4009304910024c0ae4009302b70024c0124016b0473005ac11dc016b04af005ac11f4016b076b005ac1dec016b07df005ac1de4016b0845005ac1204016b0a53005ac13a4016b063f005ac124c016b0351005ac05fc016b0107005ac043c016b011b005ac20e4016b0291005ac02d401b305fd006cc070401b300bf006cc245c01b307b3006cc0a3c01b3065b007a402d61a6a00b5830a802d608f200b58248802d608e600b5823b802d6095e00b583bd802d6109600b584c0802d6096200b584b9802d6091e00b5815c802d6056e00b5827f802d616da00b584c6802d6096600b58411802d6051e00b58393802d6112a00b583d9802d60ea600b5801581fca00930d350024c045400930d990024c123c0093004f0024c03fc0093003d0024c1244009309730024c0ae4009302b70024c181c009307b90024c0124016b077b005ac17ac016b0521005ac296c016b0777005ac272c016b04af005ac2964016b04e9005ac278c016b0a53005ac11dc016b063f005ac124c016b0b07005ac05fc016b0107005ac30d4016b0839005ac1814016b0291005ac02fc016b05fb005ac2fb4016b0b6d005ac182c016b088505f7401261a6a004986cc80126091e0049808a801260f720049801580126009e0049807f801260c0e0049851a80126007a0049815b80126016a0049825780126009200d9823b8036601b200f18274803c613c600f1831f803c6041a00f18241803c6161200f180bf803c602ca00f180788068e0bf601a3805f8068e0e4601a38461832ea01e30d350078c041c01e3003d0078c366401e304910078c212c01e3048f0078c013c01e300ff0078c181c01e30a350078c25cc01e302b90078c2fb401e3018d0078c313c01e300f100d1c073c039100d9869a803660abe00d982578036608ee00d98027803661b3200d9830380366091e00d9851a80366007a00d9824880366057200d9823d8036608fe00d983bf803660eaa00d983b78036608b600d982728036602fe00d980a58036602ca00d985a6803660c1600d9806c8068e0bf601a3805f8068e17d201a384358068e092601a382418068e01f201a382e2819c201b30d35006cc041c01b30d99006cc0ae401b30491006cc181c01b30755006cc139401b30477006cc123c01b3002b006cc045401b3004f006cc03fc01b30a35006cc00f401b30973006cc068c01b300d900e3c0a4c038f00e500c64036608ee00d983028036614be00d880d1c34d4034704e500d1c2d340347084b00d1c25cc0347060700d1c11ec0347046d00d1c2c2c0347053900d1c113c0347096300d1c091c0347024500d1c18340347088500d1c1e54093d00f1869a803c61b3200f1815c803c6092200f18272803c6109600f184b9803c6189e00f1814980396086601fc805ac34d4016b0491005ac212c016b048f005ac00ac016b00ff005ac25cc016b02b9005ac0adc016b047d005ac1dac016b07df005ac1de4016b0845005ac1204016b0a53005ac13a4016b09e3005ac18fc016b0493005ac0d44016b017f005ac041c016b011b005ac30d4016b0839005ac03d4016b0291005ac02fc016b028f005ac2604016b09b1005ac2644016b00970190401261a6a004986cc80126091e0049808a801260f720049801580126009e0049830380126146a0049801e801260922004984b980126056e004982578012608ee004980788012609d2004984f1801260c7e0049824980126041a00498024802d615de00b583dd802d6021200b58086802d6020e00b581db802d601da00b580c6802d61a5600b582fd802d6017e0cc68024c34d4009304e90024c18fc009304930024c278c009304af0024c11dc00930d990024c123c0093002b0024c03fc009306070024c28d4009302b70024c068c009305fb0024c02fc009300b50024c0434009301070024c1c140093078d0024c012401cb0a2d0072c345401cb07090072c163c01cb028f0072c183401cb02710072c0dec01cb024b0072c244401cb01c7024c402d6017e00b58215802d609d200b5831f802d6092600b584f1802d6005600b5807f802d6146a00b5815b802d60f8e00b582cf802d608c200b585d8802d60fee00b58432802d6036e00b5814d802d601ca00b585d4802d60c5e00b581e9802d60f6e00b58300802d600ae00b5805a8084609f20211820680846032a02118144808460a7a02118136808461a2a02118384808460b1e02118147808460c1a0211813880846049609108106c13a4041b063f0106c124c041b00ff0106c0adc041b0a5f0106c1814041b03b30106c04c4041b06210106c2d54041b020d0108c05fc0423014b0108c202c1071020d8274808360c7e020d82498083601fe020d8230808360fee020d80db8083607a6020d861c8083602de05b08103c00ac040f0b010103c0434040f0b7703e44068e1a6a01a3821a8068e1b3201a382488068e109601a384b98068e057201a382158068e189e01a385f68068e083a01a380e78068e1b5201a385908068e1a4e01a38272807f201e30d350078c12bc01e304770078c366401e3048f0078c045401e307b90078c00ac01e3004f0078c03fc01e306070078c28d401e3003d0078c124401e309730078c1df401e300f100d1c2bbc034707bb00d1c04340347010700d1c064c0347018d00d1c17ec034700bf00d1c1af403470cc700d1c254403470b2b065a4064e0f720193852f8064e0c0a0193849381c12031b0d3500c6c1244031b084b00c6c0ae4031b0c4f00c6c2fb4031b028f00c6c2a240b05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x65b003bc1dec00ef02b9003bc124400ef0779003bc139400ef003d003bc212c00ef095d003bc185400ef0479003bc11d400ef09b5003bc103400ef0313003bc0a0400ef004f003bc181c00ef0a35003bc25cc00ef02b7003bc13fc00ef00e5003bc10cc00ef0307003bc04c400ef0077006cc0a4401b30981006cc2db401b3098d006cc12c401b304b3006cc208c01b3028f006cc02d401b3030b006cc1d4c01b30463006cc007401b3081d006cc11bc01b303f1006cc2b5401b30523040f402d6112a00b580a082f1a00ef0d35003bc04c400ef03b3003bc11cc00ef0477003bc12bc00ef047d003bc120400ef04e9003bc18fc00ef0491003bc1dec00ef084b003bc1de400ef07df003bc1dac00ef) (ReplayFast.packedGroup 2 0x36602e600d980b88036602d200d9825880366051e00d980e780366096600d9841180366182e00d9844a803660cf200d983c081d4a00ef0d35003bc366400ef048f003bc045400ef0049003bc017400ef07b3003bc21b400ef0473003bc11dc00ef04af003bc211400ef))))
def a10 : List (Nat × Nat) := [(36,0x3f81f00f107203801800900400184040011), (59,0x3f81f00f107203801800bb04802000c2011), (90,0x8003c81d80c204901800a4048011), (108,0x32f97e8ba25540bf83c418a0b105782a00f204f02280ec02200e), (114,0x38a0e406a03401760b70578274132084), (198,0x17e038a11007883b81760b70578260120084028008002200e), (201,0xc685d008f02d813c09803f818409e011), (259,0xd620f807002000bc054028013c07c037010007c03a011), (262,0xd6265d31a155038a0f807202d813c08404001fc0c2050027808003e011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47d008dc1204023700ff008dc2ec40237077503a9403c61a6a00f18027803c6059600f18169803c6092200f18378803c60ef600f18425803c608fa00f18240803c6091e00f1807f803c6107e00f183e0803c6057200f1815b803c60c2a00f1823c803c603ee00f185a2803c6184a00f18572803c6058a00f18163803c6104600f18147803c601e2011b815e8046e19ba011b80768046e1862011b80878046e0222011b80a58046e0ea6011b85308046e025a011b841981e0a01e30d350078c124401e306f10078c1de401e3077b0078c0ae401e304e50078c25cc01e309b30078c259c01e302d30078c123c01e3047d0078c120401e3076b0078c294c01e308450078c1f7c01e30bfb0078c1e7401e3019b0078c0afc01e305450078c2c0401e3017f0078c043c01e301110078c20e401e306a30078c02bc01e304d90078c126401e305a70078c1e1c01e301a90078c0abc01e302cd0078c210c12c9004f869a8013e0922004f83788013e0ef2004f84b38013e0ef6004f815c8013e09ca004f823e8013e0902004f83ef8013e0946004f84258013e091e004f807f8013e107e004f83e08013e12e6004f815b8013e0c2a004f823c8013e09fe004f80fa8013e1896004f85e48013e1366004f85b68013e051e004f81628013e058e004f84118013e009e00f18284803c617ce00f18679803c6057e00f1816a803c6035e0b008027c34d4009f02d30027c123c009f06f10027c11f4009f04810027c1dac009f0a530027c03fc009f083f0027c1de4009f077b0027c1244009f01310027c013c01e302bf0078c06d401e30ba30078c0af401e3027704494013e0262004f823e8013e0902004f85808013e077e004f80bf8013e021e004f80888013e0296004f82d38013e10f2004f856182092009b0d350026c13fc009b04910026c259c009b050f0679401261a6a0049801e801261b32004982478012609220049815c80126056e0049830380126146a004980278012601fe0049808a801260092004d83d8801360fb2004d8026803c604d200f183bd803c60bd600f18290803c60eee00f184e5803c6095e00f1852c803c614a600f1823b803c608e600f18436803c60f7200f18015803c600ba00f1868e803c60bf600f1805f803c600ee00f18319803c60c5e00f180aa803c602de058a803bc02fc00ef002b003bc03fc00ef0901003bc167c00ef010d003bc05fc00ef06bd003bc0f340b19005d869a80176095e005d823b8017608e6005d84f180176149a005d83028017619ae005d80b78017615f6005d85bb80176123e06328026c34d4009b0d990026c0ae4009b04910026c00f4009b00490026c2294009b0d070026c1ec4009b01150026c013c009b06070026c123c009b0a350026c1854009b04790026c11d4009b02130026c013400bb0473002ec12c400bb04b3002ec11dc00bb04af002ec1de400bb0cd5002ec017400ef09b5003bc046412b9005d869a8017608ee005d825780176012e005d845280176091e005d815c80176056e005d802e801de0e4e007783d9801de005600778396801de0f2a0752802ec34d400bb0477002ec12bc00bb0779002ec123c00bb00ff002ec05a400bb0107002ec070400bb059f002ec0a6c041d004d869a801360f62004d8452801360426004d815c801360922004d8683801360fb2004d82478013601fe004d815b8013610da004d83dc801360056004d80268017619aa005d84d280176051e005d802e801de08fa00778240801de13c60077803b803c60f7600f1866e803c6020e00f1808d8085200ef047d003bc120400ef08a5003bc0ae400ef02b7003bc046400ef0829003bc1edc00ef0443003bc184c00ef0107064d401761a6a005d8248801760572005d83d880176134a005d814780176091e005d8015801760fb2005d830380176095e005d82fd8017608ee005d805f801760c16005d8306801760732005d81dc8017600ba00778302801de075e00778052801de00ee00f18240803c60d3600f185ef803c60f5e04708052c1eec014b0a890495401de114a007785b5801de105200778153801de14f20496802ec34d400bb02b9002ec124400bb04e5002ec229400bb0973002ec324400bb020f002ec0a9c00bb097f002ec20ac00bb025b002ec23bc00bb0c3703dd401361a6a004d8452801360426004d815c801360922004d8683801360c0e004d814c801360ef2004d8490801360eaa004d80e480136020e00a48024c34d4009301150024c36640093048f0024c013c009300ff0024c00f4009304910024c25cc009302b90024c0adc009306150024c11e4009304750024c0124009b02810026c0174009b09b50026c21b4009b095d0026c1ecc009b03110026c0c4c009b04730026c25c4009b04770026c12bc009b047d0026c1dac009b077b0026c2114009b04810026c294c009b084b0026c196c009b00770026c17f4009b004d0078c0c1c01e3056b0078c070401e308810078c260401e300d90078c0a1410b5004d869a8013608e6004d823b801360bfa004d82578013608fa004d82408013609d2004d86cc80136091e004d8422801360cb6004d83bd801360572004d8248801360ef2004d8272801360ed6004d8529801360fbe004d82068013601fe004d815b801360c2a004d823c801360a1e004d82158013615ae004d8026803c6052200f18057803c6122e00f1806c803c60b4e00f18157803c6025a00f18097803c60e9a00f18300803c6037600f180ca80772009b0d350026c10ac009b04730026c11dc009b05fd0026c3664009b048f0026c12bc009b08450026c196c009b077b0026c0ae4009b04910026c1de4009b04e50026c212c009b047d0026c1204009b07df0026c1dac009b09730026c0adc009b06150026c11e4009b0ccf0026c05e4009b017b0026c0604009b00d90026c245c009b0b0b0026c06fc009b02a70026c150c009b06f90026c0a24009b08090026c1804009b01550026c0654009b0c030026c13e4009b050b0026c184c009b004d0078c0a6c193d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2810057c26cc015f02910057c07dc015f01f50057c333c015f05090057c0b2c015f01770057c05e4015f01810057c0e84015f03b30057c04c4015f09cf0057c2744015f05ed0057c0a14015f02770057c1364015f05310057c09ec015f087f0057c0b1c015f01cf0057c2c2c015f05430057c0a9c015f02890057c2c74015f03a704dd4013e1a6a004f81698013e091e004f83788013e08fa004f82408013e0ed6004f85298013e01fe004f83e08013e08e6004f841f8013e0ef2004f83ef8013e0922004f815c8013e056e004f8027802be059600af808d802be02fe00af80b2802be107200af80e0802be015e00f18612803c601e2012382d38048e058e0123816a8048e025e012381dc832a20237) (ReplayFast.packedGroup 2 0x27c34d4009f00490027c0b4c009f06f10027c11f4009f04810027c13a4009f063f0027c3664009f077b0027c0ae4009f04910027c1de4009f04e50027c00f4009f084b0027c123c009f02d70027c1dac009f0a530027c03fc009f08450027c1f7c009f0bfb0027c25cc009f09670027c013c015f))))
def a11 : List (Nat × Nat) := [(36,0xfe07883901c00c004802000c2011), (38,0x38a0fd07703901a80d005d82dc13e084), (39,0x1fc0f807883901c00c004f8240100061), (46,0x1ac4cbc0e406002d810007f03201780a804f010007c022004), (59,0x2000fe06e030815c0a004f01d808003e011), (82,0x2fc1740150098048018409e03e01b80c003e011), (141,0x65f0b003e018a08003f81e40c2054028013c08a020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18272800061096000182478000608fa00018240800060ed6000185298000601fe000184228000612e60001830a8000608f20001823a800060c6e000180008010e0582004380218027e0502009f84da8027e12ba009f82068027e0232009f80728027e1312009f816a8027e0596009f82668027e017e009f80b98027e02f2009f80c18027e013e00af8263802be122e00af8154802be037e00af8383802be0a8600af81d1802be0512087c804fc34d4013f014f004fc2fec013f07c1004fc1854013f0479004fc0a3c013f01cf004fc0b1c013f0823004fc1a2c013f06d9004fc0b3c013f08b9024c4010e1a6a004382478010e0de2004384228010e17f6004384de8010e01fe0043841f8010e0086009f81658027e017e009f84318027e02de009f80bf8027e0d7a009f83148027e0b3e009f81e48202200870d350021c1bc40087047d0021c1204008707790021c1f7c008704a30021c123c0087083f0021c1dec008704910021c0ae4008702b70021c13fc00870cd50021c1074008701f10021c3334008702d50021c06e4008701bb0021c337c008708490021c258c00870ae90021c2174008702bf0021c182400870043004fc053410e10001869a800060922000184b9800060de2000183bd800060572000183bc8000609ca0001831b80006058a00018287800061096000182478000608fa00018240800060ed6000185298000601fe0001841f80006108a000183ef8000617f6000183e080006056e0001830a8000608f2000184b38000603ee000186128000615ca000184d980006058e0001841180006051e0001814080006013e0001816580006015e0001816a8000619be000180a78000602fe00018087800060222000180b2800060b4e0001835a800060d160001815780006104a000183a9800061176000181ec8000607b60001823780006000205488057c34d4015f077b0057c0ae4015f04910057c1de4015f04e50057c25cc015f0c910057c0d14015f082b0057c2c640ac1009f869a8027e0922009f83788027e0ef2009f83bd8027e0572009f82728027e12e6009f80fb8027e1366009f81408027e12ce009f823e8027e0902009f83ef8027e0946009f84258027e091e009f841f8027e056e009f866a8027e17d6009f816a8027e035e0cde8027c34d4009f00490027c1bc4009f047d0027c1204009f04e90027c18fc009f0d990027c123c009f02d70027c1dac009f0a530027c03fc009f07790027c1f7c009f077b0027c00f4009f04910027c1854009f04790027c11d4009f02d30027c013c013f02c1004fc02bc013f0281004fc26d4013f095d004fc027c01af02cb006bc02fc01af0ccf006bc05c401af0177006bc05e401af0181006bc060c01af00d70078c142401e3056b0078c30fc01e309cf0078c202401e302850078c055401e3004b0078c262c01e30289027c4035e1a6a00d781658035e05a600d783788035e0ef600d7815c8035e092200d783bc8035e09ca00d7816b8035e056e00d7856b8035e058a00d780788035e039e00d7806b8042e058e010b816a8042e0b8a010b834581d4a01e30d350078c02fc01e3077b0078c0ae401e304910078c1de401e304e50078c212c01e309730078c245c01e30b0b0078c06fc01e302a70078c150c01e306f90078c0a2401e308090078c055401e3004b027c4035e1a6a00d781628035e081a00d781698035e0de200d783bc8035e0f8200d7830a8035e08f200d781478035e039e00d784118035e019e00d781668035e163e00d7813681aea019f04390067c1034019f07790067c1dec019f04630067c300c019f0d0104b24027e1a6a009f80278027e1b32009f801e8027e0092009f816b8027e0582009f80578027e12ba009f830a8027e08f2009f823a8027e136a009f81408027e091e009f83788027e108a009f85fd8027e137a009f81698027e08fa009f82408027e09d2009f831f8027e0ef6009f815c8027e0922009f83bc8027e09ca009f83b58027e14a6009f81688027e12e2009f807f8027e107e009f83e08027e12e6009f815b8027e0866009f80728027e0a12009f80618027e0766009f80988027e186a009f80b88027e02ee009f80be8027e0302009f80c18027e01e2009f81628027e178e009f81668027e0ea6009f804f8033e039e00cf80678035e058e00d7845a80b52013f084b004fc11b4013f0b0b004fc0a14013f02a7004fc027c01af03a3058e4033e1a6a00cf82318033e081a00cf823e8033e090200cf82748033e0ef600cf815c8033e092200cf83bc8033e09ca00cf83ef8033e094600cf84228033e0ed600cf81478033e039e00cf843c8033e1a0200cf84128033e0e9a00cf83048033e126e00cf856a8033e019e00d7811e8035e152e00d782378035e01ae010b81c081a2201e30d350078c1dec01e302b90078c124401e307790078c139401e301d10078c227c01e30cfb03e7402be1a6a00af8169802be0de200af83bd802be057200af8248802be0ef200af8272802be109600af8247802be08fa00af8240802be0ed600af8529802be01fe00af841f802be0fbe00af815b802be023600af8085802be02fe00af80a5802be107200af861a802be052200af805f802be0a1200af84c0802be122e00af8165802be058a00af80e7802be058e00af8057803c6086a00f1816a803c60b8a00f183ff81d4a015f0d350057c1244015f05090057c1bc4015f077b0057c1dac015f047d0057c1204015f048f0057c1de4015f07df0057c20e4015f02910057c245c015f028f0057c0b2c015f041d0057c294c015f00ff0057c0ae4015f02b70057c02bc01e302bd0078c30c401e307530078c302c01e302bf0078c2fac01e30ae90078c295401e308490078c112401e304470078c06e40fcd00af869a802be059600af8284802be0de200af823e802be090200af8215802be015e00f18157803c6025e00f184fc803c6032a06008057c34d4015f02cb0057c1074015f05a70057c2f1c015f02b30057c0b34015f0c530057c30741091) (ReplayFast.packedGroup 3 0x4382848010e08fa004382408010e09d20043831f8010e0ef6004384258010e0f82004382398010e091e0043841f8010e0fbe0043815c8010e056e0043830a8010e08f20043823a8010e0086009f80e08027e02fe009f866f8027e19ba009f82418027e068a06ee8021c34d4008706f10021c1dac0087047d0021c1204008704e90021c12a4008707790021c1f7c008704a30021c123c00870a530021c0b44008709710021c03fc0087083f0021c1dec008702bb0021c0b0c008704910021c0ae4008702b70021c07d400870cd50021c0b5400870cdf0021c05fc0087089b0021c028c008705a70021c0534008708f10021c06ac0c110001869a800060de2000183bd80006057200018248800060ef2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4910039c1bc400e7077b0039c212c00e708450039c2fec00e707c10039c0ae400e706150039c11e400e702670039c303400e703450039c341c00e702130039c0a3c00e70c0f0039c0af400e702c50039c0b1c00e708230039c2c6400e707110039c0ee400e702cf0039c136400e7007304a24010e1a6a004382488010e0de2004383bc8010e12ce) (ReplayFast.packedGroup 0 0x39c34d400e7))))
def a12 : List (Nat × Nat) := [(0,0x1c507c83c41c80e006002dc15e09004001fc0c2010), (33,0x38a0f907883901800b6057827c12008003f8184040010), (39,0xfe07c03c41c80e00600240100061), (57,0xe284b02500fd07c83c41c80de06002bc12006101d80dc042010), (103,0xcbe1c507e832416e0ac0500274132090)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62c805fc223c017f048b005fc121c017f00a3005fc01e40cf100b3869a802ce111e00b384cd802ce091600b38243802ce0c0e00b3823d802ce08fe00b38265802ce0cca00b384ac802ce092a00b38241802ce100200b385ff802ce014600b3803c802ce0cf200b38349802ce00d600b3809c802ce18b60d5a8057c25ac015f07d10057c1404015f048d0057c34fc015f01b30057c07bc015f02610057c098c015f09630057c2594015f09370057c0804119d00a3843a8028e124600a38007819e2009f06030027c223c009f04770027c11cc009f048b0027c121c009f02870027c21dc009f0b330027c1a0c009f00190027c248c009f057d0027c019c009f00510027c01f4009f072f0027c279c11190017869a8005e08ee001782398005e1372001783018005e1842001784478005e1336001782468005e0916001781558005e0c0e0017800b8013e09d2004f848a8013e13c6004f831f8013e1786004f81f28013e00aa004f85998013e0c16004f80388013e0032004f80278028e0d9600a383988028e01ba00a3828e81fda00ab088f002ac122c00ab0489002ac121c00ab0aa9002ac057c00ab0163002ac059c00ab0d23002ac01ec171d004f869a8013e091a004f82458013e0912004f81438013e1a82004f85998013e06aa004f800c8013e01c6004f80748013e0e620b4a800bc11dc002f0473000bc26e4002f0603000bc3084002f088f000bc1224002f0487000bc11ec002f047f000bc1204002f04ad000bc0374002f002d000bc005c009f06870027c182c009f000b0027c20bc009f06af0027c0144009f006b0027c04e4009f01570027c04a4009f08130027c316c009f073d05134002e0c16000b80058013e1a7a0496801ec00b4007b088f001ec11cc007b048d001ec122c007b0487001ec350c007b082f001ec34e4007b0875001ec1834007b006b001ec055c007b0271001ec0a24007b00ab001ec10c4007b073504094005e0c06001784478005e08ee001782398005e127a001782458005e0912001782438005e050e0017843b8005e1a82001785998005e0d060017824b8005e0032001782ef8005e0e82001784918005e00a20017803e8005e00ce001784f381cba00130d350004c12bc001304770004c11cc001309b90004c180c00130c210004c0a8c00130d990004c1f44001309ab0004c0ad40013048d0004c1224001304870004c0aac0013023b0004c2554001308510004c00f4001307bb0004c1584001303b10004c06b4001305ab0004c24bc001302770004c3214001301db0004c065c001301d70004c09bc001302990004c34bc001309ef0004c0984001309630004c172c00130009000bc13a4002f0915000bc278c002f063f000bc19cc002f0bc3000bc0f94002f00ed000bc1e6c002f00b3000bc04ec002f01590675400261a6a000983038002608f60009824080026093e0009824b8002601c2000980048005e01d6001782b18005e007e001780848005e0fc6001782bb8005e0caa001780138005e002e004f8400811ba007b0d35001ec0a8c007b0d99001ec08ec007b04af001ec11dc007b0473001ec26e4007b07d1001ec25bc007b02b5001ec1234007b048b001ec1224007b0487001ec0aac007b0997001ec063c007b0b4f001ec1a34007b0c83001ec09ec007b01ab001ec069c007b07ab001ec079c007b01e3001ec09ac007b09ef001ec0abc007b0259001ec095c007b01d9001ec2594007b0963001ec0a64007b0043001ec00f4009f04e90027c2454009f09e30027c18fc009f00fd0027c353c009f0bc30027c1dc4009f013d0027c056c13a9003d869a800f608ee003d8239800f61372003d8301800f61842003d8303800f608f6003d8240800f6092e003d801e8013e0c16004f824f8013e0036004f85f98013e00a209de8021c0914104d003d869a800f60822003d8244800f60856003d823b800f608e6003d84dc800f60c06003d8610800f61336003d8245800f6050e003d843b800f6030a003d855d800f61666003d8341800f60a4a003d85e8800f60506003d800c800f60e32003d846a800f611a6003d821f800f61446003d82f0800f60c8e003d8040800f617e6035a8000c34d400030d990000c123c000304910000c1854000304790000c11d4000306070000c11ec0003047f0000c00f4000300490000c1bc4000302d70000c0b4400030bfb0000c11f40003076b0000c1dec000307df0000c2114000300ff0000c25c4000304810000c294c0003084b0000c13a40003004f0000c0004008705090021c010c00ab02c1002ac030c00ab0cd7002ac05bc00ab0907002ac0a0400ab09b5002ac257400ab0119002ac0b5400ab00a3002ac0b2c00ab056b002ac0e8400ab0ca1002ac260400ab00550057c012c015f02c50057c2024015f03af05f84028e1a6a00a382178028e081a00a383bd8028e057200a382488028e0ef200a382728028e109600a384b98028e014600af804f802be087600af8118802be184e00af8285802be109200af82dd802be0c9200af8204821820147040d0051c0ae4014701d10051c2b3c014704c70051c1f3c0147021b0051c085c1425009f82178027e081a009f82318027e0c96009f84c281aca00e701270039c03e40a9d0043869a8010e0002004382848010e0de20043823e8010e0902004382748010e0ef60043815c8010e0922004383bc8010e09ca004384258010e091e004383b58010e14a6004381688010e12e20043807f8010e107e004384228010e0fbe004385fd8010e12e60043815b8010e0c0e0043823d8010e08fe004384b38010e008600738140801ce136600738148801ce03ea0073866b801ce0596007380b8801ce02e6007380bc801ce02fe007381d0801ce00e6009f816a8027e1942009f81de8027e029e009f843e8027e04f6009f81c28027e0a62009f826c8027e04ee009f804f8028e0c0200a385238028e032200a383c580af2013f0183004fc03fc013f0137004fc2fc4013f00cb004fc0e94013f05db004fc04140b45) (ReplayFast.packedGroup 3 0x69d0075c015401d700fd0075c2ccc01d700190075c032c01d701250075c048401d705170075c12a401d700690075c127401d702610075c27bc01d700d70075c076401d707570075c09cc167d00d780a28035e02c600d78645827520197093d0065c122c01970a410065c0584099d00c3869a8030e0c0600c384478030e08ee00c382398030e054600c386cc8030e0fa200c384b78030e135600c3815a8030e090e00c383038030e08f600c3823f8030e01ba00c380168030e009e00c383438030e0c1600c380598030e01fa00c3801e8030e017e00c385428030e15ea00c385d38030e12e200c385548030e02be00c380b28030e02c600c3837d8030e08c200c385a58030e0e4a00c383e58030e01ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd35000bc12bc002f0477000bc11cc002f09b9000bc180c002f0c21000bc223c002f02a3000bc3664002f07d1000bc26ac002f02b5000bc266c002f048d000bc122c002f0489000bc121c002f02ab000bc181c002f047b000bc265c002f068d000bc005c0187096b0061c030c01d703610075c12b401d70d890075c0d8c01d703e50075c13a401d7) (ReplayFast.packedGroup 0 0x2f))))
def a13 : List (Nat × Nat) := [(0,0x7f03c41c80e00600240100061), (4,0x65e0e203c41c80cf06002b813e09004202000c2011), (5,0xd1065d2fc035416e0a804f8240022009), (11,0x65e0e203c41c80ce06002b813e09904802000c2011), (30,0xbf01c403e81700a004f01800bc0520260100074022008), (33,0x3e81e20ee075833c19a0aa), (39,0x18d03880f105702a40a0030010007402200e), (42,0x358955038808003e81e40c203001780a403a011), (57,0x5f010007d03d018409a02d), (79,0x38a0f906682ec1500a004e8264120084), (81,0x55402800f806e03001780a8052026010007402200e), (87,0x7101fe0e406a03241780aa050827c132084), (89,0x31a07101f80f106002000f805001800bc052026010007402200e), (95,0x2aa07100a003001780a404c02000e804401c009), (101,0x38808003e81d00d805c01800bc05a00c), (107,0x1ac438812f03e81e40e0061)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4af0094c11dc025304730094c1eec025300070094c121c025303b10094c12240253068d0094c0e34025301250094c2a1402530bc30094c03b402530c730094c329c0e8d012583dd80496071a012582438049600c60125844780496091a012582458049618ee0125839c804960d8e012580548049619a2012580298232a02470d350091c001c024704870091c018c0247088f0091c122c024704890091c181c0247047b0091c11fc024704cb0091c1994024709590091c1254024708010091c03b402470c730091c1c54024707470091c1ce40247006d0091c01ec024706fb0513404861a6a012182578048608ee01218239804860546012186cc8048613560121815a8048613360121815580486166601218305804861486012180908048e09d20123834e8048e122a012384f18048e0c7e012385e18048e01ae01048090c34d40243028b0090c09a4024302a30090c36640243023b0090c12bc024304770090c1f440243048d0090c181c0243047b0090c04840247008b0091c1a34024704330091c067c024704130091c34dc024702ad0091c16e402470d2f0091c03fc0247049f0091c1a3c024700f900654022e1486008b84478022e08e6008b81c68022e0032008b82d68022e00a2008b80408022e0116012386478048e1ada012383278160202430d350090c122c024300710090c09a40243088f0090c12bc024304770090c11cc0243048d0090c181c0243047b0090c11fc024304830090c20040243064f0090c044c0243068d0090c10cc0243019f0090c104c02430d370090c16e402430d2f0090c03fc0243049f0090c0384024300f104914044e111e011382458044e0f46011385c08044e1aa6011380408044e115a04d48087c34d4021f00170087c0024021f02a30087c3664021f0aa50087c08ec021f04af0087c11dc021f04730087c26e4021f06030087c3084021f02b50087c0aac021f09970087c1a34021f010b0087c043c022704e90089c2454022709e30089c18fc0227005505e14043e1a6a010f823b8043e08e6010f84dc8043e1842010f81518043e1b32010f84cd8043e0c0e010f80878044e01fa01138089804860c1a012181cc8048617fe0121851180486150a012180b08048615520bc28089c1204022702870089c103c022704890089c10ac0227018f0089c0fb4022704730089c26e4022709ab0089c14040227048d0089c122c0227041b0089c10c4022706ab0089c0ab4022705b90089c10f4022707a90089c002c02270b390089c14f4022703f30089c0444022702730089c19b4022701e30089c14a402270251026840446111e0111849e80446091a0111824580446090e0111843a80446105e011180558044602ae05a28087c34d4021f04870087c018c021f04890087c10ac021f02690087c0fb4021f04770087c0a8c021f0d990087c26ac021f099b0087c1404021f048d0087c181c021f08010087c193c021f0bff0087c02cc021f060d0087c2ce4021f04310087c10f4021f05b903554042e0912010b82158042e0fa2010b82468042e090e010b85998042e0c16010b81458042e030e010b820c8042e1576010b80ec8042e12ea010b8130827ba002f0d35000bc12bc002f0477000bc11cc002f09b9000bc180c002f0c21000bc223c002f02a3000bc3664002f09ab000bc266c002f048b000bc121c002f02ab000bc181c002f047b000bc005c021707bb0085c0ec4021700790085c0d84021702d90085c12b402170d890085c0d8c021703e50085c03b4021704e90085c1a74021700d70085c041402170b330085c018c021700070085c31cc021706c70085c1c84021705910085c01b40217011d0085c13bc021709610085c348c02170a2f0085c0f7c0cbd010581f280416090e010581d880416111e010584ad80416127a010582458041600e2010586a98041601d6010583ab804160d8e01058327804161116010581c780416002a067e8075c122c01d700710075c03b401d703e50075c24f401d704890075c121c01d700690075c026c01d700990075c145c01d708cd0075c239c01d701430075c0ea40fd900c382748030e0c7e00c380768030e07ca00c384ad8030e127a00c382448030e090e00c381c68030e195e00c3807e8030e003200c384038030e1aae0b1a803cc34d400f30487003cc12bc00f30477003cc11cc00f307bb003cc0ec400f309b9003cc180c00f30c21003cc223c00f3048b003cc037400f3002d003cc030c00f3068d003cc03ac00f30287003cc018c00f30007003cc21d400f30583003cc01e4020b003f0082c01ac154100eb869a803ae005a00eb806e803ae111e00eb8239803ae133600eb8303803ae08f600eb823f803ae166600eb8305803ae148600eb807580416020a010b80088042e0212010b84268042e08e2010b83d78042e0dca010b857f8042e0226074e8084c122c021300710084c223c0213093d0084c121c021307e50084c19cc0b050105869a8041609160105803880416005a0105806e80416111e0105823980416090e010583038041608f60105823f804160afa010584918041600fa010580838041602ae010580348041601e20105837e804160e9e010583948041615ea07f4807fc09c401ff001d007fc2f14093d00f18245803c600e200f18521803c6090e00f181d8803c6111e00f18239803c6127a00f18244803c600ce00f1804c803c60eca00f1826c803c6189200f186b3803c6007e00f1803e803c6010e00f181d4803c61ada057a8075c34d401d7002d0075c037401d704870075c0ec401d7048b0075c181c01d7047b0075c11fc01d704cb0075c199401d709590075c125401d704830075c200401d700ed0075c18fc01d7090f0075c03ac01e303910078c20c401e306730078c312401e30d670078c00fc01e30139050f403ae01ba00eb8316803ae1abe00eb80a58167a018706030061c00b4018700dd0061c11dc018704730061c26e401870c210061c121c0187004f0061c1a1c0187060b0061c2a24018700b30061c03f40079) (ReplayFast.packedGroup 3 0x170087c2e04021f008d0087c023c021f01450087c2e1c18e9001782438005e0766001780148005e0106001780488005e02860b828004c34d4001304af0004c11dc001304730004c26e4001306030004c3084001302a30004c3664001309ab0004c266c0013048d0004c121c001300170004c08ec00130aa50004c0024021f02690087c043c024307bb0090c0484025b00070096c048c025b01290096c067c025b012d0097c1834025f070d0097c2ffc025f006d0097c0504025f0a850097c1ccc1785012d8246804b60866012d83e8804b61356012d8280804b60916012d8244804b6090e012d820d804b60316012d85c2804b603aa012d84f7804b603ca012d8294804b604a204d08094c34d40253))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15849e80056090e001581b880056073a0015800a804860fca0121833f8048606e60a028087c34d4021f00290087c11cc021f02a30087c3664021f07d10087c26ac021f099b0087c1234021f048b0087c1224021f04870087c181c021f047b0087c11fc021f04cb0087c1994021f09590087c1254021f04830087c2004021f03b30087c18fc021f) (ReplayFast.packedGroup 0 0x1582458005600e2001584478005612b6))))
def a14 : List (Nat × Nat) := [(4,0x19783880f1072030015c09f04802000c2011), (10,0x155038807401c00c005e02d010007c022005), (11,0x3811abc38812d04001e40c2030017808003e011), (60,0x32f07101f80f106002b8130090040018409e011), (69,0xbf01c406002a40fa06101800bc05a02000e8064022004), (97,0xd621c407e03e010007d03c818406002d0100074032011), (117,0x756381871010007d03c818405e02d0138080032011), (120,0x5f82aa07101800a902800c005e02d0138080032011), (127,0x6b0343835417809d04d00b402200d), (130,0x7563819740aa81c409702000fa07903080c005e02d0100064024011), (132,0x155038805001800bc05a02000c804401c00a), (133,0x2fc07101fe0f107203781800ae04c824010a028), (135,0x17e03880f1072033c18008003e018406002f016808003e011), (136,0xe202000fa07402e014005e029010004401c008), (137,0x3b51abcba05540e2021406002f0168074032011), (145,0x3880fc07c030010007c03080c005e0290100064022004), (146,0xba05540e2027013007d03080c005e0290100074022004), (148,0x19783880f1060027013008003e818406002f0148080022004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48b00c1c13c4030706c700c1c060c030f00a900c3c19e4030f00dd00c3c2b84030f005702c14058e1a6a016382578058e08ee016385ff8058e0c1a016380148058e08e6016381518058e1b32016383e88058e056a0163849e8058e091a016382448058e0c0e0163823d8058e08fe016380c28058e17860163831f8058e09d2016380378058e011a016380438058e02c60187863a8061e1aba0187814c8061e0d2e0187824f8061e05660187837a8061e13320187812b8258a00df0a210037c1ebc00df04710037c121c00df00630037c0ebc00df00290037c223c00df048b0037c1b0400df06c70037c230400df06790037c061c00df0a330037c2af400df04d90037c01bc031706e100c5c174c03170cbf00c5c0f2c0d99018782438061e12c2018780bf8061e00de018781f5831d2030b0d3500c2c16dc030b04af00c2c11dc030b0bff00c2c1834030b048700c2c018c030b03af00c2c00a4030b047300c2c26ac030b093d00c2c122c030b048900c2c0aac030b060700c2c11ec030b047f00c2c0f94030b018300c2c0234030b008f00c2c0514030b016300c2c035c030b06fb00c2c1ae4030b05c500c2c2e24030b0aa900c2c1204030b049700c2c2e2c0d19018385108060e0f5e018382388060e090e018380318060e075e018380148060e111e018382458060e0d8e018384608060e0cf2018380be8060e02fe018385198060e157a018380378060e0dc20183838f8060e0df6018381f181fd202ff048700bfc0ebc02ff095b00bfc24f402ff096100bfc0e6c02ff04bb00bfc0ddc0db9017d8243805f600c6017d8447805f60916017d8363805f60cf2017d8246805f60052017d8278805f60152017d8460805f60d82017d8510805f60f5e017d8238805f6075e017d8320805f602aa017d84b0805f611ba017d837d805f60a92017d8519805f6157a017d84af805f60ba6017d81eb805f6023e017d809a805f60986055480bdc121c02f703af00bdc00a402f7063f00bdc05c402f7008d00bdc051402f7016305c4405e61a6a01798243805e6075e01798014805e6095e0179823b805e6091601798244805e60c0e0179823d805e608fe01798265805e60cca017984ac805e6092a01798241805e610020179831f805e617fe01798306805e602e201798046805e6011e017980a2805e60e7e0179863a805e60d1a0179814c805e613ae017982dc805e6013a017985c9805e60f860179833c82cea02ef096f00bbc123402ef048900bbc16dc02ef096d00bbc322402ef022700bbc268c02ef022300bbc156402ef020b0690405c60c7e01718243805c600c6017181d7805c6005201718360805c61182017180aa805c611ba01718459805c60df6017181eb8195a02ab002900aac01bc02ab014105c1404be1a6a012f8257804be08ee012f8239804be0012012f83dc804be1372012f8301804be1842012f8151804be1b32012f84d5804be1336012f8246804be0556012f8599804be0c16012f8521804be1b02012f8206804be0866012f809780556029e015580a68055602ae015580aa805c602160171869b805c616f205b880abc34d402af02a300abc266c02af060700abc11ec02af047f00abc0dbc02af0bc300abc0d8402af063f00abc037402af0a0506ba405561a6a0155824580556090e015583038055608f6015581d98055607ca0155800a80556025a015580468055601ae015585be80556020204ac80a7c34d4029f02a300a7c181c029f047b00a7c11fc029f036f00a7c120c029f080100a7c0d8c029f063f00a7c0374029f0a0506ba404be1a6a012f8246804be0012012f8257804be0c06012f823b804be1666012f86c0804be0866012f8206804be1486012f8145804be0c16012f8244804be0856012f8239804be0f72012f84dc804be1842012f8151804be1b32012f8280804be090e012f8087804be029a012f80978053e0216014f80c38053e0832014f84b68053e1576014f83d48053e03ae053c80a6c34d4029b002900a6c223c029b048700a6c181c029b047b00a6c11fc029b0a8500a6c2134029b0bc300a6c11c4029b03b300a6c1ebc029b06e500a6c254c029b008d00a6c0514029b016305c4404be1a6a012f8257804be08ee012f8301804be1842012f8239804be1372012f8004804be0f72012f8599804be021e012f8305804be090e012f8155804be025e014d8274805360c7e014d85e1805360766014d81f28053601ae014d800a804b2025f0d350097c12bc025f04770097c180c025f0c210097c11cc025f09b90097c0024025f07b90097c2ccc025f010f0097c16dc025f048b0097c01c4025f00290097c0a8c025f0d990097c25bc025f093d0097c1234025f04870097c181c025f047b0097c11fc025f04cb0097c04bc029b0bc300a6c18fc029b090f00a6c3584029b013700a6c1f14029b066100a6c1bf4029b072900a6c2e04029b049f00a6c129c029b049b00a6c0234029b022700a6c0984029b020900a6c2df4029b004300a6c0a84029b01cb068f404de127a01378041804de0122013784f2804de0d2e0c748097c34d4025f04810097c12bc025f04770097c180c025f0c210097c11cc025f09b90097c0024025f07b90097c2ccc025f010f0097c16dc025f048d0097c3604025f04330097c122c025f00710097c182c025f00290097c0a8c025f0d990097c1f44025f096f0097c24f4025f04870097c181c025f047b0097c11fc025f03b30097c0f94025f00150097c04b4025f008d0097c021c025f00910097c0514025f01630097c2df4025f0c990097c1e54025f06fd0097c1ca4025f0b890097c0a84025f04970097c127c025f0baf0097c0904025f0d290097c2e34025f02a50097c258c025f02610097c0824025f07e1068f404b60516012d8244804b60856012d8014804b6111e012d8245804b6090e012d86a9804b60eae012d826c804b608de012d804c804b6030a012d83e1804b601060d6a8090c132c0243063f0090c243c024300170090c358402430cad0090c05141701) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12f8303804be08f6012f823f804be025e018780bc8061e02c6018785428061e15ea018780a68061e1786018781c48061e070e018781c58061e0c86018781f28061e0e3e018783ac8061e19820187803d81fd202c70d3500b1c00a402c704af00b1c11dc02c7047300b1c0a8c02c70d9900b1c0ad402c7099b00b1c122c02c7048700b1c0aac02c7060700b1c11ec02c7047f00b1c058c030f018300c3c2f0c030f036100c3c18fc030f00dd00c3c0404030f006f00c3c3614030f064500c3c023419fd018382438060e00c6018382458060e08fe018381f28060e0306018780468061e011e0187806b8061e12c2018782568061e02020b7c80c1c121c0307006300c1c00a40307088f00c1c12340307) (ReplayFast.packedGroup 2 0x21f0d350087c0a8c021f0d990087c26ac021f010f01b1404be1a6a012f8257804be08ee012f8239804be0012012f83dc804be1372012f8301804be1842012f8447804be0546012f86cc804be1356012f84cd804be12b6012f849e804be0916012f8244804be090e))))
def a15 : List (Nat × Nat) := [(55,0x3811abcba05540e204b80fc07d03c018406002f014808003e011), (135,0x17e03880f1072030010007c030813806002f016808003e011), (144,0x1da8d5e5d02aa071010007d03c818406002f016808003e011), (150,0x17e0aa81c4097030015209904200c005e02d010007c022004), (151,0x19783880f1072030015c09904802000c2011), (155,0x70235787102f812d04001f40c2030017808003e00e), (166,0xba05550e203c418008003e818406002f010007c024011), (167,0x5d00e203f019c0c004001f00c203001780b403e011), (170,0xe046af0e204b825208003c8184070030017808003e011), (171,0x1740aa81c4078833818008003c018406002f016808003e011), (177,0x1978aa81c4078839018008003e818406002f014808003e011), (184,0xed46af2aa071025c08003c818406002f014808003e011), (187,0x1c407f83d81e20e807383901a80cf06682b813c090), (188,0x32f07101f80f8072030013208003e018406002f014808003e011), (189,0xed46af2aa071010007d03c818406002f014808003e011), (190,0x3811abcba05540e204b8100079030813806002f014808003e011), (191,0x38807401800a404c0200088038010005), (193,0x3439740aa81c406702000fa079038018406002f014808003e011), (194,0x65e2aa07101fe0f1067830010007d03c818406002f014808003e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4750013c066c004f00270093c1ee4024f09e10093c01c4024f019f0093c03e4024f07570093c29c4024f030d0093c09cc024f0b610093c0c3c024f02270093c178c024f0c930093c050c024f01610093c0a6413a90027869a8009e111e002781558009e0546002786cc8009e056a0027823e8009e09020027848a8009e1336002782748009e0c7e002782498009e01ae002781f28009e0fa2002784b78009e127a002782458009e09120027830a8009e08f2002780138049e13c2012781458049e00e2012780cf8049e0eae012785388049e04e6012783088049e0476012785528049e01f2012783078049e044e012784d18049e1a52012781108049e1a5e012783098049e0bd2012780718049e0c9a012780748049e02c6012783278049e13de012783da8049e05660127807e81b6a01f300f90093c049c0347001d00654067e0916019f80388067e111e019f81558067e056a019f823e8067e0902019f848a8067e01ae019f81f28067e090e019f81d98067e0d3a019f82748067e1356019f849e8067e0912019f81428067e00d2019f804d8067e0a2e019f80cf8068e168601a385608068e0e9a01a383088068e02ce01a3812b8068e0b9601a382f08184a033f02a300cfc121c033f06fd00cfc1c2c033f014300cfc252c033f08ab05924066e111e019b806b8066e091a019b82458066e0912019b82438066e0052019b80c88066e0b0e019b80558066e032a019b801d8066e013a019b80cb8066e0c52019b80ae83052032f02a300cbc24f4032f0b2500cbc18cc032f0167034b40656091a019582458065601ae01958447806560322019582c3806560152019581f280656090e019581d9806561042019583708065613ba0195809a80656191a063280c8c223c032303e500c8c0a8c0323048b00c8c12240323048700c8c026c0323009900c8c20840323018b00c8c22ac1649018b849e8062e0916018b809f8062e02ce018b84f28062e0d7a018b834b827ca007f0c11001fc016c12710027823e8009e0902002784f18009e111e002781558009e0546002786cc8009e056a0027848a8009e1336002782748009e0c7e002782498009e01ae002782458009e090e00278013800fe0f76003f8076800fe0046003f80c3800fe0c22003f806e800fe0316003f8363800fe0ce6003f8390800fe007e058280c5c03b4031703e500c5c121c031703b300c5c12240317009b00c5c02640317046500c5c16d40317066703564008e01da002381f28008e090e002381d98008e12b60023849e8008e0912002380118062e0c9e018b83398062e071e018b83908062e100e018b825c8062e0276018b84ea8062e06fa018b807b8175a030f00ed00c3c1204030f09e300c3c223c030f03e500c3c121c030f03b300c3c1a64030f093d00c3c1234030f048b00c3c000c030f005900c3c161c030f06c700c3c02ac030f067300c3c1c84030f013b00c3c0564030f069704ea40166047600598076801660902005984f18016607ca005983e880166091a00598245801660912005982438016601360059804c80166021e005984668016608ca00598473801660f6e005980b3801660caa005981c880166033e0059860a801660c1e0059830d801661a5e00598698825920007088f0001c256c0007093d0001c121c000703710001c000c00b3038f002cc1c8400b3003f002cc12e400b3037904944009e08fa002782408009e13c6002784478009e0556002781518009e1b320027815a8009e122a002784cd8009e09d20027831f8009e09260027806b8009e07ca0027849e8009e091a002782458009e132e002783db8009e01fa00278013801660c220059806e80166005a0059800980166021e005982c380166015600598450801660db60059807381ab200270013002cc0e4c00b30645002cc01440b59002781558009e0546002786cc8009e056a0027823e8009e09020027848a8009e01fa002782448009e031e002782468009e04760027802c8009e04e6002780138061e0046018783368061e1a9e0187826a8061e04f6018783b88061e1906018780288061e166e0612802cc0a8c00b30d99002cc2a9400b302ab002cc0ad400b3047d002cc120400b30915002cc03f400b3088f002cc266c00b304e9002cc18fc00b30493002cc035c00b309ab002cc24f400b3048d002cc122c00b30489002cc0164030f010f00c3c161c030f028900c3c02ac030f00a900c3c2c6c030f015b00c3c1dc4030f0bf300c3c09c4030f060f00c3c058c030f075700974058e12de0163812b8058e04ca016380218258a025f0d350097c08ec025f04890097c10ac025f018f0097c1f44025f05010097c1234025f048b0097c077c025f09ef0097c0984025f01e10097c079c025f09750097c2d3c025f031d0097c106c025f024d02944043e01fa010f84478043e07ca010f81518043e0916010f82448043e090e010f86a88043e00ce010f804d8043e0d96010f826c8043e1a9e010f80228043e0ee2010f809e8043e11560b24802cc122400b3018f002cc24f400b30269002cc2d3c00b30c83002cc09ec00b30613002cc038c0da50009869a800260546000986cc800261356000984cd80026090e000983038002608f60009823f80026095e0009823b800260c060009823980026111e0009861080026137200098004801660f7200598097801660f76005984938016600f20059802c8043e1666010f80318043e117e010f80918043e02c6010f85428043e029a010f85e18043e12360642802cc34d400b30487002cc0ec400b30029002cc11cc00b3093d002cc122c00b30607002cc11ec00b3047f002cc132c00b30a43002cc01c400b30765002cc043c00b3014d002cc288400b307af002cc11c400b30187002cc2f0c00b3063f002cc243c00b30d61002cc361c00b30a1d002cc01641529018781f28061e030e018b80448062e0122018b80a2833a2030f002900c3c223c030f048b00c3c1224030f048700c3c354c030f075700c3c328c030f009b00c3c04fc1199) (ReplayFast.packedGroup 3 0x9150013c266c004f04e90013c18fc004f04930013c035c004f03e50013c1f44004f048d0013c122c004f04890013c1854004f04790013c11d4004f088f0013c009c024f02810093c2a4c024f09b90093c2784024f04b10093c354c024f019f0093c03e4024f07570093c1b1c024f0a710093c183c024f02730093c1844024f02270093c324c024f012700d1c1ecc034709b500d1c2574034704d500d1c08cc10ad012781408049e091a012782448049e1b2e0d8c8013c34d4004f088f0013c0aac004f02a30013c3664004f02b50013c11f4004f04810013c2454004f099b0013c13a4004f063f0013c124c004f00d70013c0f94004f069b0013c1a64004f093d0013c122c004f06150013c11e4004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12780048049e08fa012782408049e09d20127831f8049e0926012781558049e056a0127848a8049e091a012782458049e0912012784cb8049e031e012780858049e05e2012786418049e01fa0127800c8049e0e620127840d8049e0c260127807481662004f0d350013c0aac004f02a30013c3664004f02b50013c0024004f047d0013c1204004f) (ReplayFast.packedGroup 1 0x127869a8049e0546012786cc8049e04760127830a8049e096a012782398049e13720127859a8049e1336))))
def a16 : List (Nat × Nat) := [(1,0x1740aa81c409701d00b003801800bc040019009004401c005), (4,0xcbc1c407883901800ae04802000c2011), (9,0x7d030814006002000e804401c005), (17,0x358955038808003e81e40c202f010006402200f), (19,0xe203c41c80c0057024010006101800bc050011), (31,0x3e01d808003e01d00b004401c005), (44,0x34497403880ff067827c10007d03c818405e0270100064022004), (124,0x38808003e81d00c204d01800bc05a011), (135,0x6b12aa071010007d03c818405e0270100074022004), (147,0x3880f1072033c1800ae04f826412008003080b8050011), (151,0x3880ff07b03c41c80cf066830015409f04c8230058028), (177,0x10107f83dc1e20e4067833416e0aa), (195,0x6892e8071025c0ff067827c10007d03c818406002f010006402200e), (197,0x6b10e205e425c08003e818406002f010007c02c00e), (200,0x6b10e204b810007d03c818406002f013808003e00e), (202,0x6b10e202000fa079038018406002f010007c02c00e), (203,0xd621c404001f40f407903b01840b4056), (205,0x358871010007d03c81c00c2030017808003e011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ef001ac0acc006b0059001ac18cc006b00350079c059c1829005981f280166090e005981d9801660fa20059849e80166091a00598244801660532005980738016601ee0059834b80166190a0059836d8016602b200598019801660fae0059861781f32006b02a3001ac3664006b07d1001ac08ec006b09ef001ac0acc006b02ab001ac0ad4006b0481001ac2454006b099b001ac13a4006b063f001ac124c006b03e5001ac24f4006b0633001ac2754006b00f3001ac056c006b0159001ac0164006b00ed001ac158c006b0035036d401661a6a00598246801660916005983e8801660476005984f78016603ca0059813f801660c2a0059823c8016613c200598685801660f76005983db80166100a00598138801660036005980978183a0073023b001cc223c00730487001cc0ecc007302ab001cc0ad40073047d001cc120400730915001cc1f440073095b001cc12340073048b001cc00e400b300590086c04f4021b013b0086c052c021b01470086c059c021b00a10086c3054021b02770086c0214021b07cd0086c00dc021b06330086c199c021b003503544021609160085860a80216091a00858609802160d9e00858056802160dee0632802cc34d400b302ab002cc0ad400b3047d002cc120400b30915002cc0f9400b30487002cc0ecc00b30489002cc233400b305e1002cc205400b307bb002cc117c00b30613002cc0a6c00b3018f002cc19bc19050039813f800e60902003984f1800e6111e00398243800e6076600398244800e6010a0039804c800e600720059809e8016602760059807e801660f6e00598685801660d4e0058807ec121c01fb0067007ec24f401fb00fd0086c043c021b0d4f0086c0e4c0af1003981f2800e6054600398245800e6090e00398455800e6119a00398592800e61a160039836581eda004f0d350013c0aac004f02a30013c3664004f02b50013c0024004f047d0013c1204004f09150013c266c004f048b0013c121c004f06150013c009c007304b5001cc1ba400730473001cc11c4007309b9001cc06b400730ab7001cc0c14007300390086c0d0c021b00dd0086c0404021b002b0086c2c24021b010d00c4c041c0313064505ee400e61a6a00398013800e6035a00398182800e6156e0039830a800e6096a00398239800e613720039818f800e6166a0039842a800e6055600398151800e61b320039815a800e600120039823e800e609020039848a800e6133600398274800e60c7e00398249800e607ca00398243800e607660039834c800e612b60039849e800e60916003980da800e60396003980dc800e6038e0039813b800e6124e0039801c80626007601898010806260a3e0189844580626031201cf80b38073e097e01cf860a8073e072a063280c4c34d40313048900c4c10a4031303e500c4c121c031303b300c4c0a8c0313095b00c4c24f403130a1700c4c17840313081500c4c27540313033f00c4c0a6c031304bd00c4c0624039f0275029e4072e055601cb815a8072e122a01cb81f28072e090e01cb81d98072e0d3a01cb82748072e0fa201cb849e8072e091a01cb82458072e091201cb804e8072e026a01cb80998072e104201cb828b8072e0c6601cb82f38072e02be01cb80b08072e02ce0b8680e3c34d4038f000900e3c11f4038f048100e3c009c038f061500e3c2cd4038f04b500e3c11cc038f09b900e3c06b4038f0ab700e3c0c14038f01b500e3c16dc038f031f00e3c2154038f099b00e3c13a4038f063f00e3c124c038f02ab00e3c0a8c038f0d9900e3c0ad4038f091500e3c25bc038f093d00e3c1234038f048b00e3c1224038f048700e3c181c038f01b900e3c249c038f003900e3c00ec038f01bf00e3c04fc038f013900e3c050c038f062900e3c3264038f079500e3c18cc038f019700e3c0cfc038f034100e3c2ebc038f029900e3c02ac038f024100e3c25b4038f0b7f00e3c178c038f010b00e3c18ec08dd01bf8151806fe091601bf850b806fe164a01bf84ea806fe02ba062880dcc0f940373048700dcc0ecc0373095b00dcc122c0373082100dcc02840373014700d8406d61a6a01b582db806d610aa01b58155806d6054601b586cc806d6056a01b5848a806d6133601b58274806d60c7e01b58249806d607ca01b5849e806d6091a01b58245806d6091201b58243806d60c0e01b5804d806d6013201b58410806d6036201b5809f806d6027201b580a1806d602ce01b5864c806d6036601b5839d806d6175e01b58139806d60a3e01b581a0806d6192601b582f1806d6053201b58054831920367093d00d9c12340367048b00d9c1624036706bd00d9c02b40367069704f9406c6054601b18243806c611560b2480d6c34d4035b061500d6c009c035b04b500d6c11cc035b09b900d6c0c7c035b0b3500d6c2154035b048700d6c266c035b000900d6c11f4035b048100d6c13a4035b063f00d6c124c035b03b300d6c0aac035b02a300d6c3664035b02b500d6c2454035b09ab00d6c122c035b012700d6c030c035b02f100d6c069c035b0c1500d6c22d4035b034100d6c06a4035b034300d6c0374035b01ab00d6c04d4035b063300d6c31140ccd01ab8076806ae07ca01ab8466806ae0b6a01ab80a5806ae0cce06ac80d4c12340353043300d4c1f440353096f00d4c26ac035305b700d4c08ec0353022700d4c365c03530d2f00d4c32f4035305b900d4c325c035301b1069b4069e02b201a780b08069e02ce0ce880d1c122c0347048900d1c121c0347009b00d1c0264033d0127869a8049e04fe0127830a8049e096a012782398049e13720127859a8049e1336012780048049e08fa012782408049e09d20127831f8049e0926012781558049e0546012786cc8049e056a0127848a8049e091a012782458049e1a16012781708049e05e2012780938068e01fa01a3800c8068e0e6201a381a18068e01ba01a383c88068e08c201a3807381ab2033f00ed00cfc239c033f08cd00cfc0ea4033f013b00cfc050c033f079b00cfc1adc0ce5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdd007ec028401fb02af007ec04d401fb00f3007ec0a6401fb00e7007ec03dc01fb096b007ec1b6c01fb02b304f7403ce0d5a00f3839b818ca014300dd0050c278c0143088f0050c121c014303b30050c256c014301ab0050c342c014307b70050c01640143013d0050c052c014301470050c059c014300fd0050c02140141005981f28016605460059824580166090e0059845580166142e00598592801660d5a0736801ac34d4006b0615001ac11e4006b0093001ac2784006b099b001ac11f4006b0481001ac13a4006b063f001ac124c006b02ab001ac0a8c006b0d99001ac0ad4006b0915001ac1f44006b048b001ac1224006b0487001ac08ec006b0039001ac0abc006b009d001ac04d4006b) (ReplayFast.packedGroup 2 0x6b0d35001ac1854006b0479001ac024c006b09e1001ac0aac006b02a3001ac3664006b02b5001ac11f4006b0481001ac2454006b099b001ac13a4006b063f001ac124c006b03e5001ac1f44006b093d001ac122c006b0487001ac09fc006b0035007ec362c01fb))))
def a17 : List (Nat × Nat) := [(19,0x7101e20e406002b812008003080c0050011), (26,0xcbe1c407883901800ae04f82000c203101780a0040011), (28,0x32f97403880ff078833c13e08003c81d80c203101780a0040011), (44,0x1ac438817804001f40f2076030814009e020), (66,0x35887102f816008e02000fa079030808003a017), (80,0x6b12e8071010007d03c81d80c204f017808003c011), (121,0x1ac410007d03a01840ac054028013c076020), (147,0x1c407883901800ae04f824010006101700a0030011), (207,0x55404001e40ec07403080ec06002d010006402c011), (209,0x2aa071010007903a018406002d0138080032011), (211,0xaa81c40be82000f206101800b4032011), (212,0x3880ff07c03c41c80cf06682a413e09d), (213,0x1ac410007d03c81d80c205002780e0040019), (216,0x35887102f007d03c81d80c205a), (217,0x35887102f811e04001f40c203e010007c02c00e), (220,0x358871010007d03c81d80c203e013008003e016), (223,0x35887102f007d03c81d80c205601f008003e00e), (229,0x6b12fc15503880ff078839019e08003c81dc0c203e016808003e011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd85e2806f60b72042680dac34d4036b061500dac12d4036b047300dac059c036b0c7300dac2aa4036b0d0b01784003e1a6a000f830a8003e096a000f82398003e10aa000f81f28003e0546000f82458003e090e000f84558003e119a000f850b8003e164a000f86858003e13aa000f81788003e02b6000f80af8003e0d8a000f855c8003e100a000f81d48003e001e0cb6801ac009c006b099b001ac0024006b047d001ac1204006b04e9001ac18fc006b0493001ac0aac006b02a3001ac3664006b02b5001ac2454006b093d001ac122c006b0487001ac0254006b0063001ac049c006b0135001ac04cc006b003500dac0504036b016700dac1bec036b0c1500dac24d4036b06970319400d6090e003584cd800d600120035823e800d6090200358274800d60c7e00358249800d6004e00358093800d602660035809a800d6055e00358155800d60546003586cc800d6006a01b58031806d6012a01b58447806d6056a01b5848a806d601ae01b581f2806d6076601b58245806d60b8a01b58309806d6036a01bd8308806f601ba01bd8079806f6168601bd808e828c2036b0d3500dac223c036b07d100dac25bc036b048d00dac122c036b048900dac1854036b047900dac16dc036b023b00dac08a4036b09ef00dac0984036b01e100dac098c036b01e500dac258c036b023d00dac07fc036b05cb00dac31bc036b0a1900dac06f4036b040b00dac1314036b027300dac2144036b075700dac07e4036b04b300dac154c036b084f00dac106c10310127804a8049e111e012781558049e0546012786cc8049e056a0127823e8049e09020127848a8049e1336012782748049e0c7e012782498049e01ae012782438049e0766012782468049e091601278093806d6028201b580a3806d602ce01b58639806d6155201b5860a806d6035a01b58596806d61a4601b580558065a035b0d3500d6c1ed4035b099704294049e012a012782438049e00c60127845e8049e111e012781558049e056a0127823e8049e09020127848a8049e01ae012781d98049e0d3a012782748049e12de012782458049e0d72012782e28049e102a0127827e8049e1686012783a68049e0c260127814d8049e054e012783088049e03fe012781148049e0a220127829f8049e04760127865582862006b0095001ac223c006b027f001ac0ad4006b0481001ac2454006b00d7001ac121c006b03b3001ac122c006b09e3001ac0154006b07b7001ac342c006b0d69001ac03b4006b0023001ac061c006b06b9001ac29ac006b0611001ac047416850027869a8009e0556002781518009e1b320027815a8009e00120027823e8009e09020027848a8009e1336002782748009e0c7e002782498009e07ca002782458009e0912002782438009e0c2a00278013800d6051e0035801a8049e10aa0127825a8049e166a012785128049e137201278093806b6156e01ad8182806b6035a01b5804e806d6026a01b580e5806d6104201b586c5806d60c6601b5864681c12035b0d3500d6c00d4035b012700d6c0c14035b0ab700d6c1854035b002700d6c0a3c035b0a2500d6c26e4035b0b3500d6c2154035b02ab00d6c0a8c035b0d9900d6c0ad4035b000900d6c11f4035b048100d6c2454035b099b00d6c13a4035b063f00d6c124c035b03e500d6c121c035b03b300d6c1a64035b095b00d6c24f4035b012f00d6c00c4035b002500d6c0084035b051f00d6c222c035b018900d6c052c035b04bf00d6c2c24035b039504f94062607ca01898151806260916018982438062611560189850b80626164a018984f981cda024f0d350093c1854024f00270093c0a3c024f00350093c2894024f09b90093c0c7c024f0b350093c0aac024f02a30093c3664024f02b50093c0024024f047d0093c1204024f09150093c266c024f04e90093c18fc024f04930093c0f94024f069d0093c24f4024f048b0093c121c024f012700c4c03b40313018900d6c22ac035b08cd00d6c32bc035b02af00d6c04cc035b02f100d6c145c035b01ad00dac362c036b00dd00dac1a5401e501ad869a806b6054601ad86cc806b60fa201ad84cd806b6127a01ad811d806b6035201ad84f7806b6068201ad815981d2a03130d3500c4c266c031304e900c4c18fc0313049300c4c03b40313048900c4c10a4031302ab00c4c0a8c03130d9900c4c0ad40313091500c4c25bc0313093d00c4c122c0313048700c4c04ec0313014b00c4c059c0313065500c4c30540313034100c4c24fc0313033f00c4c08b40313024100c4c25ec03130aab00c4c0aa403130b2900c4c179c0313026d00c4c146c0c650035869a800d6004e00358155800d60546003586cc800d6056a00358004800d608fa00358240800d6122a003584cd800d609d20035831f800d60926003581f2800d60d36003583e8800d6091a00358245800d6091200358243800d60c2a0035823c800d6111e00358017800d60126003584f0800d61372003584f1800d60f5e00358238800d6006a018983dc80626025e0189815780626013a0189809a806261042018983198062605320189807380626191a0189807b806260e0a0189835e806260366018983e1806261b16018981508062602b2018980b280626129a018984cc806260c6a01898131806260c26018985db82592025f0d350097c1ee4025f09b90097c266c025f00090097c11f4025f04810097c13a4025f063f0097c124c025f02ab0097c0a8c025f0d990097c0ad4025f09150097c1234025f048b0097c121c025f06070097c03f4025f013d0097c04fc025f014b0097c059c025f06290097c06cc025f003b0097c0214025f06330097c065c025f07b70097c0a64025f00e70097c03dc025f0bbb0097c18d4025f02b30097c10cc025f060f0097c184c025f010d0097c1e441b15010d83e88043612de010d8246804360912010d82db8043615b2010d84b680436175e010d84cc804361a52010d812b8043602c6010d83f08043612c6010d822a8347a01fb0487007ec22ac037d) (ReplayFast.packedGroup 3 0x2a30007c3664001f02b50007c2454001f099b0007c13a4001f063f0007c124c001f03e50007c1f44001f093d0007c122c001f04870007c06d4001f08ab0007c1714001f000f00dfc0cfc037f02af00dfc06f4037f034300dfc0374037f00f300dfc0a64037f00e700dfc03dc037f096b00dfc1b6c037f02b304f7406f60fa201bd84b7806f6135601bd8280806f6091a01bd8245806f6091201bd8243806f60b6e01bd811d806f6045201bd84f7806f604c201bd80f0806f604c601bd80f3806f612c601bd80ff806f60b9601bd855f806f6047a01bd8637806f6143201bd80eb806f6081601bd8262806f610a201bd80fc806f6150e01bd82a9806f6126e01bd81f9806f607ee01bd81fa806f609b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338274800ce0c7e00338249800ce07ca00338151800ce091600338244800ce090e00338455800ce0b8a00338466800ce142e0033840a800ce164a0033819f800ce1a1600338170800ce13aa0033814d800ce05e2003380c7800ce0856003380ad800ce0cde00338402800ce190600338019806fe00b20d8a8007c34d4001f027f0007c0aac001f) (ReplayFast.packedGroup 1 0xce1a6a0033830a800ce096a00338239800ce04fe00338155800ce056a0033848a800ce1336))))
def a18 : List (Nat × Nat) := [(7,0xd621c407883901800ae04f82000c203001700a4040011), (19,0x3880f1072030015c0900400184050011), (25,0x35887102f00ff078830015c09f04001d80c203101700a4040011), (26,0xe203c41c80c0057027c12008003080bc040011), (126,0x1ac438817803e81e40ec06101f008003e00e), (134,0x32e87101fe0fa07883901a80cf06683241780ae04f0240098048), (147,0x32f87101e20e4060027c10007603080bc052011), (151,0x17403880f1072030015c09e04802000ec06101f00c402200e), (196,0x1ac438817804001f40f2076030814004001f), (214,0xaaa1c4060027c038018), (218,0xe205e41800ae03e81e40c203001700a403c011), (222,0xe203fc1f00f607883901c00cf064830013e020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8f0036c054400db0aa70036c0cd400db00dd0036c03cc00db00e70036c03dc0db5005f869a8017e1286005f84cd8017e0c2a005f823c8017e1662005f82588017e064a005f84dc8017e01ba005f80138017e0296005f85848017e0d5a005f80738017e01ee07908013c1a74004f04e90013c0f94004f093d0013c122c004f04870013c22ac004f00590013c03cc004f01330013c039c004f00f70013c145c004f07910013c0594099d0007869a8001e07ca000783038001e08f6000782408001e095a0007823e8001e095e0007823b8001e155a000786b78001e08e6000784428001e0732000784dc8001e004e000783468001e1a16000780038017e18e600318243800c6076600318244800c6119a00318399800c60136003180368164a004f0aa90013c350c004f016106a34003e1a6a000f84cf8003e1286000f81518003e1336000f82438003e0556000f83038003e08f6000f823f8003e0996000f83328003e12b2000f824a8003e1002000f86c98003e122a000f81948003e06c6000f819c8003e0766000f82408003e01ba000f823e8003e095e000f823b8003e08e6000f84dc8003e1ac6000f83938003e00d6000f803e8003e0272000f86748003e10e6000f86858003e1a8a068c8004c34d4001302a30004c3664001302b50004c266c0013093d0004c12340013048b0004c121c001302ab0004c1854001306070004c0024001f047d0007c1204001f04e90007c2454001f063f0007c124c001f00270007c0a1c001f000f0018c2adc0063005f0018c12d4006303050018c11cc00630a930018c01ec0063000d0018c2214006304310018c00c4021b013b0086c04fc021b014b0086c051c021b01670086c2aa4021b0c150086c0bc4021b0a9b0086c1eec021b00950086c0a64021b00e70086c03dc021b06350086c2eec021b06970086c1e44021b033f0086c0d04021b02b30086c043406850031869a800c6001e00318155800c600120031823e800c60902003184cd800c609d20031831f800c6092600318013800c6156e0031802f800c6060a00318549800c60546003186cc800c6056a0031848a800c607ca00318243800c607660031834e800c60fa200318246800c6091600318244800c611560031835c800c60b8a0031819f800c60062012781578049e013a012784108049e0c660127814c8049e191a012785188049e0e0a012781538049e023a012781a18049e0e9a012781148049e1332012786448049e02ee09fc8018c34d40063007b0018c003c006302ab0018c00240063047d0018c12040063099b0018c13a40063063f0018c124c006300270018c2adc0063005f0018c0c1400630a930018c1854006304b50018c11cc006302a30018c3664006302b50018c24540063012f0018c00c40311007b869a801ee001e007b8155801ee0012007b823e801ee0902007b84cd801ee09d2007b831f801ee0926007b8013801ee156e007b802f801ee060a007b8549801ee0c2a007b825a801ee08e6007b8151801ee1b32007b815a801ee122a007b849e801ee091a007b8303801ee00f60127809f8049e0296012780a38049e02ce012786398049e1552012783dd8049e05e2012782198049e012a0127814c8049e01ce0127807b8049e0c6a0127834b8049e1776012783c88049e067e012781598049e06820127808680d0a012b0d35004ac1234012b0433004ac1034012b04e9004ac18fc012b0493004ac122c012b0c15004ac2a4c012b0855004ac121c012b03b3004ac0a8c012b0489004ac27cc012b0633004ac1f4c012b0b7d004ac27dc012b07f7004ac166c012b0a29004ac00ec012b08d1004ac09a4012b0341004ac206c012b029f004ac0d0c012b01b3004ac0a14012b0a0f004ac09cc012b0a670424401ee1a6a007b8007801ee0556007b8004801ee08fa007b8240801ee1336007b8274801ee0c7e007b8249801ee004e007b855b801ee00be007b8182801ee1526007b8151801ee1b32007b815a801ee122a007b801a801ee07ca007b834e801ee127a007b8245801ee0912007b8243801ee1156007b835c801ee0b8a007b836b801ee171e007b83a6801ee126a007b819f801ee04ae007b811e801ee00c6007b804e801ee1042007b8319801ee0532007b8073801ee191a007b83a5801ee0e0a007b81a0801ee02ee03428031c121c00c708ab0031c0a8c00c7048b0031c285c00c70b250031c27b413a9005f869a8017e0546005f86cc8017e056a005f848a8017e006a005f806b8017e0d3a005f82748017e012a005f80198017e0f66005f85498066a006b0487001ac0ecc006b069d001ac13a4006b093d001ac122c006b0141001ac057c006b09d5001ac28c4006b0697001ac054409dd0033804a800ce091600338243800ce00c600338363800ce0cf2003382a4800ce1a460033803d813ba001f0d350007c009c001f02870007c0aac001f02a30007c3664001f02b50007c0024001f047d0007c1204001f09150007c266c001f04e90007c18fc001f04930007c035c001f04870007c0ecc001f07d10007c122c001f04890007c1854001f000f0019c0a040067005f0019c0184006709b90019c3634006709950019c06b4006706850019c0b8400670bff0019c223c006700950019c049c00670d8f0019c04cc006706110019c2d0c0067011d0019c1bec006701410019c057c00670a3104ea4003e1a6a000f813f8003e004e000f81558003e0546000f86cc8003e056a000f80048003e08fa000f82408003e122a000f84cd8003e09d2000f831f8003e0926000f81f28003e0fa2000f849e8003e0916000f82438003e006a000f8007800ce001a003380c7800ce1156003382e2800ce006601bf819f806fe055e01bf80de806fe1b1601bf806e806fe01e601bf814c806fe01ce01bf807b806fe12d601bf836d806fe056609ee80c7c34d4031f061500c7c12d4031f047300c7c121c031f03b300c7c122c031f013b00c7c059c031f0aa900c7c3054031f02f100c7c342c031f06a900c7c146c0c65) (ReplayFast.packedGroup 3 0x598146801660fa2005984cd801660c2a0059802c8039e027600e780a58039e02ce00e785548039e00f600e7804b8039e001a00e784a38039e066a00e781778039e01ba00e786858039e161200e7835481ab200f70d35003dc050c00f70139003dc121c00f703b3003dc09fc00f7099f003dc0a3400f7093d003dc122c00f70615003dc31cc00f701ad003dc2efc00f70947003dc342c05dd0059869a8016607ca005983e880166127a0059824580166090e005984558016600da0059804b80166066a0059806e8016600b2007b8079801ee055e007b814c801ee01ce007b807b801ee12d6007b836d801ee056609ee8036c34d400db04870036c22ac00db03e50036c24f400db048b0036c122400db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0030c267c00c309430030c0a3400c307d10030c122c00c304890030c121c00c306150030c0f9400c300070030c017c00c300350030c016400c302810030c018401cf09b90073c363401cf09830073c265401cf09470073c0b8c01cf00970073c2a9c01cf05cf0073c059c171d0059869a80166090e005981d98016614d20059813f80166133e) (ReplayFast.packedGroup 1 0xc30d350030c0a8c00c30d990030c0ad400c309ab0030c002400c3027f0030c29a400c3))))
def a19 : List (Nat × Nat) := [(3,0x1ac03880f106703001580a804802000fa07903080b803c011), (4,0x1c407883901800ae04802000c2011), (7,0x1c407e03c419c0c0057824010007e03e018403c011), (19,0x1ac438817804001f40f2061028013c05a020), (24,0xe205e010007903a01840600290120080032008), (25,0x3ab1c0caa81c409704a01c807901f00bc052011), (26,0x6b10e204a41c808003e81e40c2029), (44,0x1ac438812807f83c41800af04f82000fa07903080a4040011), (47,0x6b10e203c419c0c0057824010007d03c8184050011), (48,0x3880f1072030013e09004001e40c2011), (49,0xd621c40bc01f40f2076035818407c01f), (54,0x1ac438817809403381800ac04001f40f206101800a4040011), (61,0x7102f2128078830017c0af04f81e40c20300148080038011), (74,0x1ac438817c0b004d823c0f806002b813a09904001f40c205401f00b803e011), (199,0x6b10e205e41800ae03e81e40c202e014808003c008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d85568027601da009d8521802760f1e009d85df80276116a009d862680276092e009d842680276093e009d848c802761a1e009d8372802760632009d806e8344200db0d350036c002400db000f0036c039c00db00f70036c1fbc00db00250036c0f9400db04870036c0ebc00db099f0036c0a3400db02a30036c366400db07d10036c25bc00db048d0036c122c00db04890036c0aac00db08ab0036c1ae400db05c50036c01b4013b028f004ec025c013b0d95004ec2a7c013b0aad004ec0cc4013b0273004ec25c4013b04af004ec11f4013b0481004ec13a4013b00fd004ec0abc013b009d008ec2084023b0633008ec3234023b0a31008ec1c14023b02a7008ec047402b3061100acc1d3402b301bb00acc07fc0ab1006d869a801b60012006d8007801b6004a006d8073801b60b8a006d8243801b60d72006d807b801b60fde006d81f2801b6133e006d8151801b61b32006d84b7801b60916006d8244801b602a2006d8274801b60d3a006d801a801b6171e006d8036805660dae015985538056600c6015983a6805660662015981578056603760159811e8056603fe055880a8c34d402a305c500a8c121c02a308ab00a8c1fbc02a303e500a8c250c02a3028d00a8c24f402a3048d00a8c122c02a3060700a8c11ec02a3047f00a8c120402a3047d00a8c125c02a304af00a8c11dc02a30aad00a8c290c02a3039900a8c049c02a3068d00a8c04bc02a3049f00a8c04cc02a30bf900a8c09e402a30d0f00a8c12b402a300dd00a8c040402a3073700a8c051c02a3084d00a8c246402a306e500a8c286c02a3062b00a8c1b6c02a300ad038d4051e02020147806e8051e0fde014782458051e0912014782438051e1aee014783938051e19fe014783828051e00d60147804c82582026704730099c1eec02670a890018404be0b9e012f80b08231a01db04730076c1eec01db0a890076c03b40bc9012782458049e0082012785548049e02b608c8807bc34d401ef0025007bc0f9401ef0487007bc0ebc01ef099f007bc250c01ef02a3007bc366401ef07d1007bc24f401ef048b007bc122401ef0615007bc11e401ef07b9007bc1ecc01ef0303007bc11cc01ef0823007bc025c01ef0477007bc144c01ef04af007bc11f401ef0481007bc00d401ef0b8f007bc04e401ef014305df4039e1a6a00e780048039e001e00e780128039e128600e781468039e054600e786cc8039e0fa200e784b78039e133600e782468039e091600e782448039e090e00e7830a8039e08f200e785988039e1ade00e782588039e0f7a00e781938039e060200e782578039e137200e783f78039e08fa00e782408039e00be00e78073803de027a00f7809d803de027e00f7809c803de029600f780a1803de02ce00f7808f803de116a00f78147803de0c1e00f78578803de1b2a00f78113803de04d200f78139803de16fa00f780d9803de13e600f78493803de010a00f7814c803de01ee0127831a8049e05da012785dc80c8a023f0d35008fc266c023f0943008fc0c9c023f048b008fc3054023f028d008fc35bc023f04af008fc11f4023f0481008fc1ef4023f0615008fc11e4023f0b31008fc121c023f0607008fc3264023f073b008fc0c8c023f0baf008fc183c023f010d008fc0a64023f04d7008fc1d8c023f02ed008fc2ee405b9010d83f780436127a010d8246804360916010d82438043613e6010d83198043616fa010d82fc80436015205e28073c34d401cf028d0073c35bc01cf04af0073c11f401cf04810073c121c01cf099b0073c250c01cf03270073c0ecc01cf06150073c11e401cf0b310073c009401cf02a30073c366401cf07d10073c25bc01cf048d0073c122401cf009b0073c0a6401cf0a170073c28c401cf096d0073c0abc01cf02a70073c27bc01cf02610073c258c01cf01bb0073c32240ab1009b869a8026e090e009b84558026e0902009b81808026e0fde009b81f28026e0f7a009b830a8026e08f2009b82588026e0916009b84f98026e0c66009b84ea8026e0096009b839b8026e02b6009b80ac8026e02ba009b84a78026e1192009b80718026e01c2009b81768026e0646009b86878183a004b0d350012c267c004b09430012c0a8c004b0d990012c1f44004b096f0012c26ac004b099b0012c24f4004b048b0012c121c004b06070012c11ec004b047f0012c132c004b06650012c2564004b04950012c120c004b08010012c364c004b03150012c0ca4004b03390012c0ecc004b063f0012c2a4c004b0d770012c358c004b0cc50012c0b9c004b0025004dc018401370139004dc05040137014305df401861a6a00618241801860c7e006183038018608f60061823f8018618ea00618549801860fde006182438018607660061840080186054600618245801860912006184eb8018614620061804d80186013a0061808f8018614ba00618382801861272006181ab801861ae6006181b18018605fa0061868780d72004b0d350012c0aac004b02b50012c2454004b04810012c11f4004b04af0012c11dc004b04730012c1224004b042b0012c121c004b09ab0012c266c004b06070012c11ec004b047f0012c132c004b06650012c2564004b04950012c0ecc004b099f0012c0ce4004b09430012c0ca4004b0d930012c2004004b07d10012c1234004b048b0012c09cc004b00250030c008400c30c790030c135400c300510030c0bf400c30d250030c098400c301e50699401461aee005183f780146127a0051824580146090e00518597801461a76005180288018601020bbe8007c34d4001f00090007c267c001f09430007c0a8c001f0d990007c26ac001f02b50007c266c001f06070007c11ec001f047f0007c09fc001f0a690007c003c00c300610073c124c01cf03270073c0d8401cf03370073c18fc01cf0a850073c037401cf00970073c13a401cf04810073c11f401cf04af0073c11dc01cf04730073c26e401cf07270073c01ac01cf007d0073c041c01cf08730073c1d3c01cf0d450073c342c05f5) (ReplayFast.packedGroup 3 0x141004ec04e4013b013f004ec04ec013b0487004ec0ebc013b099b004ec24f4013b0c73004ec0274020300e90080c037402030101008ec2efc023b08b5008ec1efc023b07b5008ec214c023b0d89008ec343c0dcd0101869a80406133e01018146804060c2a010184a38040605de0101816f8040606620101819a8040613c6011c806ec03740203010103fb403a601c600e98313803a601d2015984f982042023b0d35008ec121c023b03af008ec1234023b0489008ec2ef4023b0d0f008ec147c023b0333008ec038417a9009d869a802761552009d824380276075e009d84a180276051a009d849e802760916009d83038027608f6009d823f802760902009d823e80276095e009d83468027608ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd855480036182a000d804e80036051e000d804b80036001a003b86ca800ee155a003b8177800ee04e6003b8257800ee08fa003b8240800ee1536003b8074800ee01ba003b80d9800ee05be003b8198800ee066a003b801d804061a1e010183198040617760332804ec34d4013b048b004ec059c013b0c15004ec2aa4013b0143004ec052c013b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd8151800361b32000d83e88003612de000d84cd80036091a000d8245800360912000d82438003601ee000d83f78003600da000d809d80036027e000d80a58003602ce) (ReplayFast.packedGroup 0 0x361a6a000d8073800360012000d800780036004a000d84cf80036051a))))))
def a20 : List (Nat × Nat) := [(6,0x3880f1072030012008003c8184040011), (7,0x1c4078839018009f04802000c2011), (18,0x3880f1072030015e09e04001f00c2011), (40,0x1740aa81c407882f815e03801800b405202000f807402200a), (48,0x1c40bc04781f80ee06002bc13208003e01e40c202d014807c02200e), (77,0xd121c40bc03b819e0c005782a013c08003e81e40c205401680a0040011), (78,0x1c40bc83c41dc0c005f02bc12008003e81e40c2030014808003e011), (110,0xd6216007c02000c205a027808003e011), (115,0x1c407883901800900400184050011), (116,0xd6216004001f40f2061024808003e011), (118,0xbf0118054026012007903080dc04001f), (134,0x6b12aa071025811e03081680a8030016808003e011), (143,0xe205f025811e08e04602200f1077033c1800af04001f40c2030014008003e011), (147,0x1c403e81e40c202d014807c03a011), (151,0x8003e81d00c204d01800b4048011), (153,0xbf01c40bc02a013009004001e40e806101800a4048020), (163,0x2aa07101e20af030813c06002d014808003e011), (168,0x6b00e205e01e20ee06002bc12008003e81e40c2030014808003e011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f831f800be1646002f8448800be14fa002f8154800be0486002f8124800be12c6002f8152800be005e00538029801d605e200758176801d605ea00758038801d6192a00758681801d6003a007582a0801d612d20075803f801d60286007582b3801d6176a00758548801d605e6007580ff8286200a7048b0029c0aac00a700190029c00ec00a70a410029c150400a7070f0029c12d400a700750029c26dc0d41003b81c6800ee090e003b8040800ee00fe003b80b9800ee0286003b80b0800ee13e2003b848e800ee0ed2003b8380818ca005f0d350017c258c005f02a50017c121c005f01310017c08ac005f09730017c0ecc005f093d0017c122c005f04890017c0aac005f06150017c11e4005f04750017c0b74005f02e10017c1bac005f0c950017c340c005f00710017c0064005f09690017c1504005f05650017c05cc005f00b70017c050c005f029b0017c334c005f09410017c3554005f06330017c2524005f075b041b4006e1a6a001b81458006e0912001b83ea8006e16ea001b84c38006e090e001b81d98006e0916001b83038006e0902001b823e8006e095e001b83468006e08ee001b83018006e0d06001b82398006e0c16001b83dd8006e00a6001b804b8006e071a001b809d8006e18ba04968007c34d4001f04890007c1f54001f00090007c034c001f0b750007c30a4001f027f0007c1234001f048b0007c121c001f02ab0007c1854001f04790007c2784001f0b330007c2cd4001f003b0007c27ac001f07bb0007c11dc001f028f0007c2a3c001f002f0007c12bc001f04850007c2244001f047d0007c04c4001f0c230007c1204001f060f0007c278c001f001b0007c0094001f091d0007c003c01b70611006dc281c01b700db0070c17cc01c3016d0070c05a401c308ad0070c19cc0b1d00d3869a8034e1b3200d384d580d9200a70d350029c223c00a704810029c11f400a704af0029c11dc00a704730029c290c00a707d50029c09fc00a704870029c0ecc00a7048b0029c122400a706070029c27ac00a70b750029c006400a707bb0029c025c00a704970029c2ed400a700530069c022401a7067b0069c1a9401a70d5304454025e1a6a0097813f8025e09020097823e8025e095e0097823b8025e08e6009784f58025e0912009783ea8025e16ea009783dd8025e071a0097800c8025e0472009781158025e12e6009785218025e12b60097849e8025e091a009782458025e0c0e0097823d8025e0482009780358025e150a009785158025e1656009784008025e191e009785918025e11160097821a8025e01020097803f8025e16b20097833f8025e16b6009785bd8025e055a054c8035c34d400d702410035c09fc00d704810035c11f400d704af0035c11dc00d704730035c27ac00d704890035c1f5400d70b750035c1eec00d7038d0035c006400d7088f0035c24f400d7048b0035c181c00d7047b0035c11fc00d707a30035c354c00d7006b004bc127c012f006d004bc288c012f0adf004bc0204012f04d9004bc19cc012f0d79004bc15e4012f00d302ee401b6111e006d83d1801b61aa6006d81c6801b60032006d8239801b61486006d849e801b60916006d81ce801b61116006d84f3801b60c9e006d8352801b60102006d86b68187a006f07bb001bc0064006f048b001bc121c006f03ab001bc234c006f0adf001bc011c006f0a99001bc00dc0bed006b811c801ae0456006b813f801ae13d6006b84b9801ae0b6e006b82e4801ae1a52006b8241801ae02260850801dc34d4007707d5001dc09fc00770009001dc122400770487001dc0aac00770615001dc11e4007709e1001dc2ccc00770b35001dc11dc007704af001dc11f400770481001dc19f400770915001dc278c00770a3f001dc27ac00770b75001dc04c4007707bb001dc00940077091d001dc003c00770611001dc281c0077012b001dc17cc0077016d001dc05d415450025824580096090e0025809e800960276002580c08009602ce002584568009613e200258339800960ed207208007c34d4001f06150007c11e4001f09e10007c1224001f07d50007c0024001f0b330007c11dc001f04af0007c11f4001f04810007c19f4001f0b750007c1eec001f04e90007c18fc001f08910007c2c8c001f04870007c04c4001f0b350007c223c001f03b30007c122c001f02ab0007c003c004b06130012c03bc004b0bb50012c1784004b0a6b0012c05ac004b03e70012c1fe4004b075b03644003e1a6a000f84b98003e0456000f82db8003e1666000f823b8003e095e000f823e8003e0902000f82748003e0c7e000f82438003e0766000f82468003e0912000f80068003e0496000f82e68003e054e000f811e8003e1506000f84b18003e04ba07668006c34d4001b02390006c25cc001b022b0006c1854001b04790006c17fc001b0a7d0006c3254001b02430006c258c001b0d030006c07fc001b09690006c087c001b0a8d02b3400261a6a000984cd80026090e000983038002608f60009823f800260546000986cc8002612de000983e8800260012000d84cf80036001e000d80128003601ce000d81d780036001a003b8189800ee0926003b819b800ee1526003b831f800ee150a003b804b800ee09d2003b86b1800ee1aee003b80a3800ee0902003b8662800ee095a003b823e800ee05ca003b8257800ee08ee003b8239800ee0042003b817d800ee000a003b81ad800ee1a1e003b824b800ee01c6003b864c800ee00d6003b803e800ee020e003b831382eca000b00970002c0384000b072b0002c1fcc000b001d0002c15dc000b0005028f4008615260021804b800861aee002181cc80086090e002181d7800860d22002180288008600420c748006c34d4001b00e70006c0024001b000f0006c0094001b099f0006c250c001b02a30006c1854001b04790006c11d4001b03e50006c003400770281001dc2a4c007709b9001dc26d40077095d001dc0c0c00770823001dc025c0077078f001dc04bc0077030b001dc2fe40619) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc47003ac01c400eb002d003ac006400eb0897003ac05d400eb0717003ac02b4102d0053869a8014e1486005382458014e0c0e0053823d8014e0902005382568014e08fa005382578014e0d1a0053823b8014e0c060053800c8014e08e6005383058014e111e005380168014e0f76005380178014e1456005385958014e191e005386a58014e00fa09288017c223c005f04730017c0064005f0a430017c122c005f07a30017c01b4005f0a230017c2b7c005f007d04944006e1a6a001b80078006e0516001b82448006e0faa001b80048006e01a6001b85ba8006e1852001b84c38006e0916001b82438006e0556001b830a8006e12e6001b81158006e0472001b800d800be09d2002f848a800be137e) (ReplayFast.packedGroup 2 0x12f003b004bc0064012f0487004bc04c4012f04e9004bc18fc012f048b004bc01c4012f0a23004bc0eac012f039f004bc1d84012f0047004bc1da4012f0a8b004bc0604012f0d5702d24011e0916004784a58011e008e06de803ac34d400eb048d003ac122c00eb0487003ac185400eb0479003ac11d400eb02e1003ac1bac00eb))))
def a21 : List (Nat × Nat) := [(2,0xaa808003e818409a02d014808003e011), (4,0xe203c41c80c004802000c2011), (6,0x10007f03f41e20e4070833c1920c005b82b815809f0480138058028), (7,0x3880f1072030015c09f04802000f807901600a0040011), (13,0x7101e20e4067830015c09f04802000f807901800a0040011), (16,0x1c08d5e5d02aa07101e20be05781f40c202d014807c03a011), (18,0x1ac4aa81c40bc82000f20700100074032011), (23,0x5f82aa07101800a901800bc05a02000e806402200e), (27,0x7023579740aa81c408c027013007502a00e006002d015008003a011), (29,0xd621c409682000fe079038008003a019), (35,0x1ac438807002d80f806002d015008003a00c), (41,0x358071019c0c0057027013003001680a0040011), (53,0x6b02aa07101e20e4070833c1920c0054827c0f803001780b4040011), (54,0x5f82aa07101800a901800bc05a0250100074032011), (58,0x1c407083381800ae04e026010007f03c80f806002d0100078030011), (75,0xd626870e203f81f00ce04001fc0f207001f00c005e02d0100074032011), (105,0xe203c41c80e006002000f8060)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1730016c02dc005b01430016c334c005b091d0016c1da4005b06330016c2a2c005b03ad0380400661a6a0019800c800b60012002d8155800b61336002d8069800b6001e002d800d800b60082002d8257800b608fa002d8240800b6147e002d8274800b60c7e002d8448800b6122a002d855b800b605b6002d816e800a60052002d8308800b602060d488014c00a4005b048b0016c01c4005b04810016c13a4005b063f0016c2c8c005b07a10016c290c005b028b0016c1224005b04870016c25cc005b022b0016c30ac005b0a7d0016c183c005b02a90016c0074005b0a410016c2394005b00830016c05cc005b00910016c01a4005b00670016c0264005b0d1b0016c17bc005b07c30016c1b0c1afd0019869a800660012001981558006613360019806980066001e0019800d800660082001982578006608fa0019824080066147e00198274800660c7e0019844880066122a0019855b800661326001984f4800661b060019800c800b6005a004583088011602060d488016c34d4005b09930016c22a4005b07b50016c1204005b04e90016c18fc005b0b230016c0a2c005b09730016c08ac005b00750016c30ac005b0a7d0016c070c005b060f0016c090c005b0d7d0016c258c005b00df0016c0bcc005b01ff053d400661a6a001982458006600e2001982408006609d20019831f8006611220019855b800660c2a0019823c8006608ea001983d9800660dda0019800c800b6061e002d801680116112e004580ba80116010e00458047801160122004580a282e4200330d35000cc0064008b07b30022c122c008b00710022c13a4008b063f0022c2244008b0b230022c121c008b01310022c0a2c008b0ab70022c0ecc008b099b0022c24f4008b09730022c08ac008b0c2b0022c29f4008b030d0022c0aa4008b02430022c2904008b09630022c0204008b01730022c01f4008b00910022c050c008b0d530022c0114009708d30025c29cc00970a8b0025c17840097026d0025c0a6c00970ab301854011609160045803880116090e00458098801160766004584ad80116127a0045824680116015a004580228012e0b4a004b826c8012e0eb6004b81ce8012e0726004b81f3819fa00830d350020c0a2c00830ab70020c121c008303b30020c24f40083048b0020c181c0083047b0020c11fc008304770020c180c008306830020c11cc0083060b0020c27a4008307b90020c249c008307bb0020c00a4008307650020c0044008305870020c1b840083093b0020c0224008300a70020c04d40083004b0020c1d8c00830b3d02fb400460052001182398004614860011824380046072e00118033800460f5e0011823880046109a001186518004609b20011802b80046010600118046800460022004186b68160200370d35000dc003c00370ab7000dc0024003700d3000dc122c00370487000dc0aac00370615000dc11e4003709e1000dc2ccc00370b35000dc1ee400370477000dc12bc0037047d000dc1204003704e9000dc245400370a3f000dc18fc00370b23000dc22440037001b0020c0a3c008300a90020c362c008308d70020c23cc008300410055c1eec0157099303db402a612e600a98115802a600ea00a9829c802a6049605fe800dc1204003709e3000dc00a400370487000dc0ecc0037099b000dc006c01530c430054c1eec015307b70054c024c0153013d0054c04ec0153013f0054c04e419e1009382438024e0262009382748024e0c7e0093834e8024e09160093848e8024e0d3e009383f58024e02de009383a48024e11c6009381f38024e0ed20a8a800dc12040037069b000dc1ebc00370471000dc13a40037063f000dc224400370b23000dc121c00370131000dc278c0037069d000dc266c0037093d000dc122c00370489000dc264c003707b7000dc0104003708d7000dc1d0c00370611000dc016c0037001b0049c0eb4012703e70049c0fa401270c550049c1d6c0127069f02c64016e0916005b80208016e0052005b849e8016e027a005b809f8016e028a005b80a48016e1822005b84f28016e13b20466800dc08ac00370973000dc18fc00370487000dc006c00b70b1d002dc0a9c0b65001f81d68007e07d2001f854e8007e18aa001f802d8346a00370d35000dc121c003703b3000dc08ac00370973000dc29b400370877000dc13b4003701c3000dc090c00370963000dc1274003704a9000dc0f9c003705e1000dc0cc4003701ff053d4003e1a6a000f80048003e01a6000f849e8003e091a000f82458003e0912000f82438003e0556000f83ea8003e130e000f86148003e16ea000f80078006e0036001f81478007e151e001f80498007e003e00a98591802a6090a00a98448802a610aa00a98301802a6063e00a98178802a605c200a9805c802a6026200a98611802a6095e00a981a0802a608fa00a98240802a6004a00a9801d802a6123a00a9803a802a61b1600a98503802a601c600a98055802a6015200e7822e8039e02da0c408071c11f401c704810071c121c01c703b30071c24f401c700970071c038401c706130071c03bc01c705e10071c32c401c703ab02cb40386045e00e18120814ea012f093d004bc1224012f02a9004bc090c012f0597004bc0a0c14e9007584b9801d604560c94800dc34d40037000f000dc1224003707d5000dc0024003700d3000dc2dd400370c29000dc261c0037027f000dc266c0037048b000dc0aac0037001b003ac014c00eb04e9003ac245400eb09bf003ac18fc00eb0891003ac01d4012f00970070c0bc401c3068d0070c1ed401c302f70070c01c401c3047d0070c04ac01c309310070c05d401c300870070c024417810097869a8025e090e009780988025e127a009782468025e0916009783038025e08f60097800c8025e00760097804b8038610aa00e181a180386004a00e1848e80386140e00e1806d80386015600e180548038608ba00e180b68310201b704e9006dc18fc01b7093d006dc121c01b70595006dc011c01b703ab006dc1da41515) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19849e8006609160019830a8006608f20019823a8006600e20019800c80076005a001d83e28007616c2001d800e800a6012600298454800a600520045809e8011602760045809f80116027200458258801160f7a0045867880bb2003b0d35000ec1854003b0479000ec11d4003b0481000ec1a6c003b0a43000ec24f4003b048b000ec01c4003b07c5000ec2d84003b04e9000ec18fc003b0b23000ec2adc003b07b9000ec0c04003b07b3000ec0074008b030f0022c225c008b01750022c021c008b008f0022c05141721001d869a800760516001d84b9800760456001d86158007614fa001d8186800760552001d800e82902005b04e90016c18fc005b093d0016c122c005b04870016c01fc005b) (ReplayFast.packedGroup 2 0xec25cc003b01ff000ec29f4003b024304b1400661a6a00198004800660556001984cd8006601a6001980078006600360019802080066095e0019823e8006609020019851f8006609d20019831f8006611220019848a800660d360019852180066156e00198243800660766))))
def a22 : List (Nat × Nat) := [(7,0x1c407883901800ae04f824010007c03c80a0040011), (8,0xbf01c406002a407c03001780b404e02000f8064022004), (12,0x3880f1072030015c09004001f00f203001780a0040011), (13,0x1c407883901800ae04802000f807901600a0040011), (14,0x8003f41e20e4068033c1920c706002b8158090), (15,0x358955038808003f81e40ea02000f807402200c), (22,0x1ac438812d07f03e010007f03c80a8040019), (32,0x18d03880f8070830015c09e03e01e40e003001680a0040011), (45,0xafc1c40bc80f806002f010007c03a011), (58,0x8003f41e20e4070833c1600a9), (73,0x6b10e205e01fc0f804001fc0f202f010007c03200e), (75,0x7102580fd07883b41c80b005480b405400c), (84,0xbf410007e83c41c80e106782c0058028), (109,0x6b10e205e02580fe07c02000f207001f00c005a02a010007403200c), (112,0x4001e20ec07083241600a9), (113,0x197c38817809604001fa0f107203841600a904001e40ec04d01680a803200c)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x53001d0014c0d0c005301030014c00ac00530c330014c1894005300830014c05bc1781
def a23 : List (Nat × Nat) := [(20,0x344955038810007e83c41c80e1068032418e0c005702b012008003f81d808003e01d80c005c02d010007c03a011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1752 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1752 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1752 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1752 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1752 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1752 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1752 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1752 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1752 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1752 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1752 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1752 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1752 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1752 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1752 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1752 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1752 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1752 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1752 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1752 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1752 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1752 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1752 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1752 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1752 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1752 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1752 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1752 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1752 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1752 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1752 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1752 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1752 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1752 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1752 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1752 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1752 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1752 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1752 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1752 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1752 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1752 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1752 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1752 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1752 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1752 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1752 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1752 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1752 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1752 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1752 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1752 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1752 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1752 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1752 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1752 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1752 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1752 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1752 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1752 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1752 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1752 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1752 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1752 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1752 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1752 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1752 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1752 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1752 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1752 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1752 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1752 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1752 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1752 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1752 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1752 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1752 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1752 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1752 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1752 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1752 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1752 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1752 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1752 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1752 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1752 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1752 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1752 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1752 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1752 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1752 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1752 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1752 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1752 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1752 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1752 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1752 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1752 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1752 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1752 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1752 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1752 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1752 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1752 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1752 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1752 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1752 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1752 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1752 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1752 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1752 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1752 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1752 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1752 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1752 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1752 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1752 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1752 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1752 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1752 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1752 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1752 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1752 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1752 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1752 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1752 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1752 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1752 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1752 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1752 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1752 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1752 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1752 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1752 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1752 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1752 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1752 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1752 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1752 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1752 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1752 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1752 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1752 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1752 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1752 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1752 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1752 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1752 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1752 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1752 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1752 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1752 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1752 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1752 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1752 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 46, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1752 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9966) : outRef i%2≠0 → outRef i/2<1752 ∧ newAt (outRef i/2)=i := by
  by_cases he0_78 : i<4992
  · by_cases he0_39 : i<2496
    · by_cases he0_19 : i<1216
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
        · by_cases he9_14 : i<896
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
              · by_cases he12_13 : i<832
                · have h := routePg12 ⟨i-768,by omega⟩
                  rw [show 768+(i-768)=i by omega] at h
                  exact h
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
          · by_cases he14_16 : i<1024
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · by_cases he17_18 : i<1152
                · have h := routePg17 ⟨i-1088,by omega⟩
                  rw [show 1088+(i-1088)=i by omega] at h
                  exact h
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
      · by_cases he19_29 : i<1856
        · by_cases he19_24 : i<1536
          · by_cases he19_21 : i<1344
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
              · by_cases he27_28 : i<1792
                · have h := routePg27 ⟨i-1728,by omega⟩
                  rw [show 1728+(i-1728)=i by omega] at h
                  exact h
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
        · by_cases he29_34 : i<2176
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
              · by_cases he37_38 : i<2432
                · have h := routePg37 ⟨i-2368,by omega⟩
                  rw [show 2368+(i-2368)=i by omega] at h
                  exact h
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
    · by_cases he39_58 : i<3712
      · by_cases he39_48 : i<3072
        · by_cases he39_43 : i<2752
          · by_cases he39_41 : i<2624
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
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
        · by_cases he48_53 : i<3392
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
      · by_cases he58_68 : i<4352
        · by_cases he58_63 : i<4032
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
        · by_cases he68_73 : i<4672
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
  · by_cases he78_117 : i<7488
    · by_cases he78_97 : i<6208
      · by_cases he78_87 : i<5568
        · by_cases he78_82 : i<5248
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
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
        · by_cases he87_92 : i<5888
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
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
      · by_cases he97_107 : i<6848
        · by_cases he97_102 : i<6528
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
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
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
    · by_cases he117_136 : i<8704
      · by_cases he117_126 : i<8064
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
      · by_cases he136_146 : i<9344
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
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
        · by_cases he146_151 : i<9664
          · by_cases he146_148 : i<9472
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9966 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9966 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9966 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9966 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9966 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9966 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9966 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9966 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9966 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9966 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9966 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9966 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9966 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9966 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9966 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9966 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9966 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9966 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9966 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9966 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9966 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9966 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9966 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9966 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9966 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9966 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9966 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 24, newAt (1728+i.val)<9966 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1752) : newAt i<9966 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
