import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x7368ece0bf8ecc0bf0ec973f1cf473a5cd936d01c136c45e7192495216ac68e1849cf373a1cd82935ce7735c8010e18a4b0e1ca4e0ba8a4c2925cd6274c2851ff828221941b321708591b4427d0e0426f09b449a128449b064c2bc0df43830dfc37e04502ae0ab427909fc27a043c187 else (if page < 2 then 0x3a8cea2745dd0d740dcee7384cef4d0d3447354c633198c514c20c6231913a04e9cb6d2dd52d62db136b2dd0b7328312972814a04281ca061d887511d412921d4d2cf1d592f273510f67451d0b2954ed32945d1b7429cff20c086a36f48677449d0973f9cf673adcdb7421cfd73d5cea else 0x4fcd48652214b87501d28748dd1a7445d0773edcf274fdd3c74b5d227465d107419cfa73c5ce44ea53aa4ead1c347451c247411d44e5912344c51357481d187439ce24d2134b4d1d4434d250123ffd0164c75011404cf703ddcf823dd941e3dfcf7e4b6d4443a60ea83a80e9f4a6941c)) else (if page < 4 then 0x31a8b772974a1021c880e1d9c4b20555c0b6eb9b6e6c2dadd67499986481c456475c3b70f5c3a4bad7275a019fc62491376cc58466a418376b4583c69c5af46101a7f6b2dab35c8d82663e197563359b0659571064f58a462818245f017bc5db176b57a96f85b2d64e4fc53f24fe1485 else (if page < 5 then 0x157855d157055b156455814e053714d853314c852e14b4526147451714044fe13f44fb13c84ef13b44e713984e513904e213704db13484d113404cf13384cd13204c713184c012d14e353714bb52e54a1527548c518144750a14024eed3ac4e653704b7908e406cf843ab0dc53610d0a else 0x2a00a6e29b4a6c29a0a62297c9172450913244490e243490c242c908241c90424048fe23648d8235c8d623548d323388cd232c8c923108c223048bf22f08b622cc8b222c48a622948a4228489b226488a2220887221887d21f087b1e9c79f1e147841e0456d15b056a15a0564158c55f))) else (if page < 9 then (if page < 7 then 0x3c20f053c10f033c04ee53b90ee33b88e233888e1c386ce1a3854e133848e1037a8de73754dd234ecd3a34d8d3534d0d293490be02f70bd72f54bd12f24bc22e9cba62e94ba42e70b9a2e60b932e10b822e00ada2b64acc2b2caca2b00abb2aa0aa72a98aa52a88a9a2a34a8c2a24a84 else (if page < 8 then 0x4e0c10a43c89ee3a2480d360c80435f014735ecd7a3488d1d346c1301ff41960624132044810c75edd7875ad4a451b546a51a13da4f593d54f4d3d24f2d3ca4ba52e84b892e14b152c44b0d2bb4ae128449f8fc93f18fc53efcfbe3eecfba3ee0fb43eb4fab3c60f163c50f123c2cf0a else 0x7591d637589d617581d5d532802262fc8193f6586d240c9062f40bd32f590612070ccc3858fb73ee4b8333250657005c8468bdcb672d1c926e61b4a61b188168a588057e587c61e96584dbd4224db942152694904ab92ad50ecd3934e0d37507541b2968a594e11380202d36c202936a)) else (if page < 11 then (if page < 10 then 0x6cf5159118140975b92552b8c91d224401c2c3174205a5beb402c55a47ad40a3ab8d0d210c76b4b80a273c9dd6c44807743458d1434487f41fcc7f11fc07ee1fbcfce3c70e274fb52ec247142e50d94184b254834a314b652b54b76e5d19a6d210f053694cf75c9d6a75a5d687599d65 else 0x3a5969a56cdc7f248515445207ca331419b2d74d670cd815f48951f5117802a3328cc8351cd640d7024b0d8514e077521e0fc907441a43ef115047008788f01f481e361ddcae5f31a1f5ad9b874e91be9094d38c714d9f26fa179101f0f7d75d513035b41a74498024067803440284f6) else (if page < 12 then 0x4d512fd4e3d8e14714cb02098829282882010711c6638825e26193554efd3ee5068f1d38a0fcf4a352ed4b292cb3c78e294bb93ec3f4128e50bc8903770ddd08ec23a0b8458d4d4d3774d6c80f0ce408c3564af93630d8d4ef0e3d09389f204b8d7435d47fb0a9419c3495157472d75d else 0x46ecd9d502046a20dcafa294c2690be1d6f35a11c450d11e526cd1e93370ae84d7d1d305e8ed453445700cdcee909713c727793eb0cf02666b647425818c5e4d754123df1af847d074050cc6e30050d412529d731dd560e43ed4074b99265658807d4d3d86434fc7ac75d870e4d4470f)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x36413852dbd66d5325476159c4ea14084d522a88ab2428add29dc8923f2d471645d994350d1d6121033829483f51fa448536247ec08ccc9939ccd873568b483f942d52ca510e38d8eb11f7c486058cf260ac0e8e35b8d6c3da49f544cce3772b130e6154d5620e8a28398d3ad443147f else (if page < 15 then 0x4010e855040c5c50450094060e6217dca3711d4eb42c381fd396471202a9a5317b481118581190c60a30074872b050872739107be0c88f3d3c8c1d02698eb31648b1b2be0e6c08dc34702dceb008c8afe06e464d1c1c6fd354434a3908b1c474914546f8b6e4b5cc5d59b8c5a2650eaf else 0x75c5ea0d7c821520570a67ad4042ce8c495314407022c4f40da947304b457121dcf192f64a7624788da4d48bec2b90d193468b7b2de945d51719cb615d5ee1b58f1f534c5b139990633a0c1bd39002511bfca03453140b266914f0eaca0b67a811f03814261fe4474021436846c0e84)) else (if page < 18 then (if page < 17 then 0x44ace714484f30185cf324f414b551ad46c2f94ad64f3d3d4015cb365bb8ce63fdc1640d20e74674074607c06ea340d4ea55c086100f93dd37bcbe700f0b9033ec89429e090f3b9cac858b877e54e94e84865141247cea52670d8520a13be186cd025e68cd60dc056147a07c567a17cb else 0x7a84bc6a89d6d018c4b31db447b193099f0fdc67c0c5c201095cead43f5103505ccc6024819105d416b39a82c630289422cf41e408d82e20d14343306419804d8a0f1f5093817385f855941fc2f688ca3fc0709208c7c91c54694171413320f82cb28249363db81a43ded00c637c2ca) else (if page < 19 then 0x60298dd601596e65980136c35464523948d71cdc7c04bd4ae646819d4291d79256ca7b57f15a33ed4e9d609cc372848c2134f14b32fc0227068873447f44d73785a84163cde22a0988b0fd196f47289d5505871d14a40255e402080a3886c1bb51b444789f344b93c0520147e40b4df0 else 0x2794df217a4b5c1310d3e19f856f3a9c3fb4df13e24f243eb35c0c4029a86ce1c8dc163874dda510044b136851e4f94df13760a7433941617568de93f10ea93ba01a50064aa9012d9676464007452984e4d8d4d221ad72c673179233e1414196983d378ccf57050cdd63944d856d0503))) else (if page < 23 then (if page < 21 then 0x378080c1d141264558b463924b33674d3d90a61b080cb82311374e8c22b82934ad414030418ca409888e341428d0e589163c5c5602b6d4704fa54ac3a353d8246838421295550ae522f1660e9b5cdc78c525857b3384f86356c6d835cc36d520800002644c145246964544c61073ce72 else (if page < 22 then 0x61d082f30d55ab71f98e0048c2d61444dcc34841254decb71067ce2f6075847130996b1b5d8cc65a84e963c4dc44698e9530186751701c6e027ccdb3365d5c757947d2fac4d42c583730dc54b40a5c15b0a5830954d51343ec54946064fe2450ca38053147b0b740385e8919d20d803d else 0x391cd5c1238291446803004a47133cb032319f45b3255470100c429f1c2cb5e4d8809116bc32000746bf1ccc7201a606590288e2e16c0cdf2d5c5ad1108ce738e506c16e4eab193c7b61bf0b022078d8635555fd1be857e3aa8e9e5e99273488c2d013ac6d4189059d1c986212628c65)) else (if page < 25 then (if page < 24 then 0x2bf4813308cc071ce87380a50e5519447371990c6b1b90bf7184cc4730105f10a4036e0ee020c657c9843f6c63718700891ee8f21264098215d06721a286601c942f018201701824f570dc87fa4d8427c0a546503031af54fc0cd717510f91cf43ac1d8c5bf2b40ae131d473611e8488 else 0x538473952108244e4099128d4b4719e0f5e3d694155080f601ca4f5f5160d4f3cb8e413ce87f804d49272ba49711b3d3ef1808aea0a78e54394c5ae175858a0d3861f081062918180ae02c409a581c661537c0ab3a3c68523bc51266199c931a0c3667799c4642c88467883ed2770c1a) else (if page < 26 then 0x33b0ce93a4cc0f55e19a433793d755d5bee6c305fb5e9466e177081a048860c20e43b439146631748625198893e2730e5e2c109d130745d020b86a802b08123990e61253c7e439487eb172858c162c453250493c254c3783a901ec0ef17584ba8e861cb072f5d111cf404161e51655a2 else 0x75f0c2419b4c0d1414c1f30945961b40521148901a170cf311a5468d30386a62fec889390d015147ccc319547222605b6526b8b4f63449991d9473533a0b7866980df5ccd5e863912180400cea19a5b7f181469c1854604165cc71126062a126469355e44242fb8e7033accf1)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x70e05e370e1c382a51c383625c3870e06d517985df70e1c3870e1c3870e13a317acd6017885fb2dc058d70e16852964e4912bc6a819a5c3817945d800044b93bbc50117a009622a059d12805e42dbc5e712d057a29dc49a29ec4cd12704ba127853f126ce4b14452f11475387319d876 else (if page < 2 then 0x70e1c3870e1c3870e1c382a31c3870e1c382c91c3870e1c3870e1c3870e1c382e65c3870e0b251835c3870e05f770e059970e01f926e06ca70e1c38284863470e066f70e1c381785c3870e0d8e1909c3870e1c3821e5c3870e1c3870e1c3870e1c384b2dc3870e1c3870e1c3870e1c38 else 0x70e0598144c34d70e1c3870e1c3870e1c3870e02c470e1c3870e1c3870e1c3870e1c3870e00ac70e09ec70e04f270e1c3870e1c3813c0ddc70e1c3870e1c3870e1c3870e1c3870e059c70e1c3870e1c3870e1c3870e1c3870e1c3870e1c381a0dc381aa44bb4661c3870e1c3836a1c38)) else (if page < 4 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38465dc3870e1c3870e1c38369dc3870e1c3870e1c3870e1c38 else (if page < 5 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e0e2270e1c3870e1c3870e1c3870e1c3870e1c3870e1c382079c3870e1c3870e1c3870e1c38 else 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38))) else (if page < 9 then (if page < 7 then 0x70e1c3870e1c3870e1c38387dc3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e0e1d70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else (if page < 8 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38)) else (if page < 11 then (if page < 10 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e0e2070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38) else (if page < 12 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else (if page < 15 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38)) else (if page < 18 then (if page < 17 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38) else (if page < 19 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38))) else (if page < 23 then (if page < 21 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else (if page < 22 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38)) else (if page < 25 then (if page < 24 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38) else (if page < 26 then 0x70e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38 else 0x1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c38)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x12d088eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02b94847e5211d94846652111ce037014809f7014809c00fb80bc052027c202100c80470808403a011c202100e8066100e80640238404201f008c201f00e80463e11d8f84663e111be02100f806e3a1198e8446e808403a0158403a015006dd01080740370807403600db603b00f806fb00f806c0176c07601d00df601f00e806e32111c20590108066c8084032009b202100c8056100c805c0135c06e01f00bee01f00b801eb80dc032017dc03e01900be1028808402344042011004d1010804401b4402200d004c20110068026100f804401f3c05e011007de01f008803fe011007801fe011007802e100e804401b3405a011006cd00e804401b6807402200db402200d002da011006802fa011006802e100c804401324052011004d201900880269008802400b48044012007,0xa590a430a1509e809ba098d0960094a0934091e090808da08ad08800852082407f607c9079b076e07580742072c06fe06e806d206a406770649061c05ee05c1059305660550052204f404c60499046b043e041003e303b503870359032b02fe02d102a30276024a021e01f101c301950168013b010e00e200b50087005a002d0000) else (if page < 2 then (0x79034819c053c40d2067014d8425b61094d8423f6108cd84223840ba051010c081840ba05181030817c0a35f087ff02f815c03ffc0c205f00fe102f813c03ffc0c205f027e102f815c03f840be05b00fff030817c0b70207d0308177e81740aa01dfa06102e8077e81840ba04dc205d02a8077e81840ba055fa05d02d8077081740b601df206102c8067c81840b2049f205902a8067081640aa019f205902b8067081640ae019e2061028804788144092011c20510248047881840a2049c20510268047881840a204de20510278047881840a204fa28437f80fc0760379d84b676129bb03d80ec0377607b01d80aeec07602b00dcdc25f37094cdc23f3603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e0179784b65e12997847e5e11d9784665e1119684a65a11f9684765a119,0x9af09810953093d0927091108fb08e508b7088808590843081507e707b9078b075d072f070106d206a406760648061a05ec05be059005620534050604d804aa047c044e042003f203c403960368033a030c02f602c802b2029c026d023e020f01f901e301cd0169013a010b00dc00c600b0009a0084006e00580042002c00160000) else (0x4081fc0e20618103f81e40e30207f03e81c6040fe07d03cdfc2e37f09bdfc25f7f096dfc2537f08fdfc23b7f08cdf42e37d0b0df42777d097df425b7d094df423f7d08edf42337d088c081f40da05d8103e81d40bb0207d03d8177f81ec0b603bfe07b03580efe81ec0b603bfa07b03580eff81f40f603bf20770348167c81dc0ae037f207703380dff81e40ee037b884bee212db884a6e21118103881a40a3020710378147881bc0d20518103881bc0d3c40de06d028ff037819c05fc40de04f017ff03881bc05ffc0e206f027f1037819c05fc40de06b017ed032813405bf40da065016fd03881b405bc40da065016fd03881b40cbf40da06b016f103681ac05bc40da06b026c081e40e2069e206902480a7c81c40d2029f206903280a7881a40ca029e20690328127c81c40d2065,0x97b094c091d08ee08bf08a90893087d08670851083b0825080f07f907e307cd07b707a1078b0775075f07490733070406d506a60678064a061c05ee05c0059205640536050804f204dc04c604b004810452042403f503c70399036b033d030f02e102b302850257022901fb01cd019f01710143011400e600b8008a005c002e0000))) else (if page < 4 then (0x4f807e7403b3601b9900ccb805e5402b220118f007c28016020f90708307fc1f60db05dfc83dc1ae0b7ff077833c15fda0e506682b7fc1be0cf04ff0837419a09de106c8324133f20e106c8327641aa0c904cf0834419a0c9e1068833c193a20cf0668327b81bc0d0067832811c04ecf066832c1179e0c9063821e020c10588287d817c0b805b82c814c096f705b825c06f010788304163e20c10588247c41820b1054e082c4152091f106082c415b820b10568247041620ad054f883041620afc105882bc123820b105782a7041620af056f582ec15e0abbb05682ac117c20c10508247841820a104cf0830414209dc10508274133c20c1050827f0414209f04edd827413608bbb04f8274137ae0b704f825f5c16e09904be082c4142091cf057827c11f9e09f048823f7419a09d046e682b413a08dad04e823410b9a09d046822f64192099044e482641120878103c81c40c30207d0388186040fa079030c081f40f2071,0xb270b120afd0ae80ad30abe0aa90a940a7f0a6a0a3a0a0b09dc09ad097e094f092008f108c2089308640835080607b007810752072206cc069d066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x7e038012007c0300043e01c009003c0180021c00900398180021e00e004801c00c0010fe06702400fc04e0087e033812007c0270043f815c09003f00b8021f80ae04801f005c010f805702400f002e0087002b812006001700433815c09002700b8021fc0ac04801f8058010fc05602400f802c0086702b012004e0160043f815009003f00a00219c0a80480138050010fe04f02400fc01e0087c027812007800f00427812007300f00438013c09003000780215809e04800b003c010a804f024005001e0084f024004601e0087f027012007e00e0043f013809003e0070021f009c04801e00380109c04801cc038010e004e02400c001c00856027012002c00e0042a01380900140070021fc09804801f8030010fc04c02400f80180087c026012007800c00426012007300c0043c01300900380060021c00980480180030010ae04c024005c01800856026012002c00c0042a013009001400600213809804800700300109e0480078026010808207fc0fff607bf903cfb81dfd40ebe2071ef037f481a7940cbc2061df02fee8177640b3aa055cd026d880c6bc05f5a02da9014d3809e9404b42021,0xd470cfe0cb50c790c300be70b9e0b550b0c0ac30a7a0a3109e8099f0956090d08c4087b083207f607ad0764071b06df0696064d060405c8057f053604ed04a4045b041203d6038d034402fb02b20269022001e401ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x15c09c017008c039fc09e04e01f803c01cfc04f02700f801e00e7c027813807800f00738013c09c03000780395c09e04e00b803c01ca804f027005001e00e7f03f013007e03e0063f81f009803f01e0031f80f804c01f00f0018fc04c01f00e6018fe07802600fc07000c7e03c013007c0380063e01e009803c01c0031e009803981c0031f80e004c01f00c0018f807002600f006000c7803801300700300063f019c09803e0138031c00ce04c018009c018fe05702600fc02e00c7e02b813007c0170063e015c09803c00b80315c09803980b8031e00ae04c01c005c018ce057026009c02e00c7e02b013007c0160063e015809803c00b0031e00ac04c01c0058018e005602600c002c00c5702b013002e0160063f815009803f00a0031f80a804c01f0050018f805402600f002800c7002a01300600140062b815009801700a0031f809803e008c031f009803c008c031e0098038008c031fc09e04c01f803c018fc04f02600f801e00c7c027813007800f00638013c09803000780315c09e04c00b803c018a804f026005001e00c7f027013007e00e0063f013809803e0070031f009c04c01e00380189c04c01cc038018ae04e026005c01c00c56027013002c00e0062a01380980140070031f00e003c0180027f00ae03c00b8027f809803e0060027f009803c00600273809800e0060027fc0fc04801f80f8010fe07c02400fc0780087f02400fc0730087c02400f00730087e03c012007c0380043e01e009003c01c0021fc0e004801f80c0010,0x117d114110f810af1066101d0fd40f8b0f420ef90eb00e740e2b0de20d990d5d0d140ccb0c820c390bf00ba70b5e0b150ad90a900a4709fe09b5096c092308da0891084807ff07b6076d073106f506b90670062705de0595054c050304ba0471042803ec03a3035a031102d50299025d022101e5019c0153011700db009200490000)))) else (if page < 9 then (if page < 7 then (0x78038015807003000b3e019c0ac03c0138059e00ce05601c009c02ce006702b00c004e0167e033015807c02600b3f015c0ac03e00b8059f00ae05601e005c02cf005702b00e002e0167002b815806001700b3f81f00a803f01e0051f80f805401f00f0028fe07802a00fc0700147e03c015007c03800a3e01e00a803c01c0051f00e005401e00c0028e005401cc0c0028f007002a00e00600147e033815007c02700a3e015c0a803c00b8051c00ae054018005c028fc05602a00f802c0147802b015007001600a3f81f807e03e008fe01e0078038008ff01c007c030008fe01c0078030008fc01c0070030008fe015c078017008ff015807c016008fe013c078039807be01e009e03c01c003df80e004f01f00c001ef807002780f006000f78038013c070030007bf019809e03e013003df80c804f01f009001efc05702780f802e00f7c02b813c078017007bc015c09e03800b803dc00ae04f018005c01efc05602780f802c00f5602780e602c00f7002b013c060016007ab815809e01700b003d5c0a804f00b805001eac054027805802800f7c02780f002300f7f03e013807e03c0073f01f009c03e01e0039f80e004e01f00c001cf807002700f006000e7002700e606000e7c03301380780260073e019009c03c0120039fc0ae04e01f805c01cfc05702700f802e00e7c02b81380780170072b813807301700733815c09c02700b8039f80ac04e01f005801cfc05402700f802800e7c02a013807801400738015009c03000a00395c0a804e00b805001c,0x1197114e110510bc1073102a0fe10f980f4f0f060ebd0e740e2b0de20d990d500d140ccb0c820c390bf00ba70b5e0b220ae60aaa0a6e0a3209f609ba097e093508ec08a3085a081107c8077f073606ed06a4065b061f05d6058d054404fb04bf0476042d03e4039b035f031602cd0284023b01f201b6016d012400db009200490000) else (if page < 8 then (0x2d815e880c403201300900450027901c80df901b8067901b80a7a8057a8096500ae50168096d0128017280a404b680a404b5808e7011ca023c805400bd00c8056e00f003dc0120078a015002d80178017b51d5fa01cb7611abff81f80f803f01f00f1fc0fc07801f80f8070fe07c03c00fc0780387e03e01e007c03c01c3f81f80e003f01f00c1fc0f807001f80f0060fc07c03800f80780307e03800f80730307c03800f00730307e03c01c007c0380183e01e00e003c01c00c1fc0f006701f80e004efc07803380f80700277e038019c07c030013be01c00ce03c018009dfc0fc06601f80f804cfe07c03300fc0780267e03e019807c03c0133f01c00cc03e0180099e00e006601c00c004cfc07803200f80700247e038019007c0300123f81f00ae03f01e005df80ae03e01cc05df00ae03c01cc05df80f005701f00e002ef807802b80f00700177f038015c07e03000bbf01c00ae03e018005df00e005701e00c002ef007002b80e00600177c033815c07802700bb8019c0ae030013805dfc0fc05601f80f802cfe07c02b00fc0780167c02b00f00730167f03c015807e03800b3f01c00ac03e0180059f00e005601e00c002c,0xda60d920d3b0d1a0cfa0cda0cc60cb20c9f0c7e0c5e0c3d0c1d0c0a0bf70be40bc50ba60b870b680b470b360b260b0e0af60ade0a950a4c0a0309ba0971092808df08a30867081e07d5078c074306fa06b10668061f05d6058d054404fb04b20469042d03f103a8035f031602cd0284023b01f201a90160011700db009200490000) else (0xcb8635c6c5fbc685f9bf45d3bf05d1b4c57fed20fe07e01f80f955010c08400300137018209d04d02663c04f01f008003e01a00b5c0100071036018409e030017fa03041760b70520252020c104c01e00e006000c40418209803f01e00c001880830413c078038018003d0106082780fc078030007a020c104f01f80f806000f5c00f207103701a00c20500184780bc03e010007c034016b002000c205e02e01400410106082a00fc07c03000a2020c105701f00f00600174041820ae03f01f00c002ec105882780e002e014007ac007903881840bc0580280082e008003881b00d00500187083781b80d80680307d41ca0d5e90728297ac1cbce0e5f706f835f0417a0bbc105c82dfd01780b805902901294a095e505682975413a0959d04a8217541320959d04c82569c11e087fa07502afd03a8197c81d40abe40ea065fa07903af7039fb035812f781ac097dc0de067d6023ce023ca023d6065ce065be05b00ddd02d806fb817c0af7c0b2057ba05500af502e8156c815402bd40b2055,0xbf80be00bc80bb00b980b800b680b290aea0aae0a5709f309aa095308fc08a5084e07f70793073c06e5068e063705e0058a052604cf048604640442042d041803f603d403b2036903540332031002ee02cc02aa0288026702460225020401e301cf01ae018d016c015801440130011c010800e700c600a500840063004200210000))) else (if page < 11 then (if page < 10 then (0xe202cef008003e81e40ec06801c4b807c03701800bc05402900774037681a80cc064e046b1e2031408b69813801cb4c09800c5a804e0260038018aa800a00300123806102a80ec03e01ddc05e028013a09a046554042802800dc406082ffab1c0c0e206f03200bf8012006a03301900c0010be02000fa0740360170079d58e0606a03301925807103280f006002d0157e03901bc0d4066032013805c0229b01bc0ce03e01c00dc064016e406002e81680ac05402600700255e03f01800be05d02b013bd01b007c03b01800b405402400d4b00e206501d80bc05bbb0d5f7804001f40f205f02b80df901a80cc06402d01580a80220095bc0e406a03301900455903901a80cc0640114840e406a03301900457d03a00f007003201200526e07401e00e006402400a4a40e803c01c00c80480148f81d007803801900900291903a00f007003201200523a07401e00e006402400a6362fc82b805d7e8ba20ac0165fa2e882a0051c08dda0e00306b0343833809d6a0afe09800c74038a83a81cc06a03372c38b83980cdc58dda0e40326b03438330099d58e820f003868832e8320091da41fc0f803f01e3b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce286edd60689d5c687d1065fd0c65dcbc637,0xedc0ec60e6f0e0b0dcc0db40d910d6c0d470d080cd60c8c0c430c110bee0ba20b4c0af50ab60a5f09f0098c091d08c60857080d07f5079e072f06e5069b065105fa05a3054c04f5049e0447041503e303b1037f034d031b02cf029d026b0239020701d5019601570132011c010600f000da00b50090007800600048003000180000) else (0x2f007d03c8184092029c104e826412c088e405602a014a084fc07c03d41c80d48f017807c037010007c034019bc02000f207603881940717804001e40ec05d02a80e23006102b80dc04001900a58010006102e015c0a00208c00dc04001900a004400f7c04001f40e805b01d80765807103600ec05e02d0124700fa061010007402800c87013805c010007802800d7e04001fc0f407603700faf808003e81e80e806c01e4b80dc03e01800bc04c00e86013003801000680280096004001840bc0580280082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044b00d803c01800b404800cbc02000f207403401600711002800c002200e0060022fc08003f81e80dc05e01f4780bc03e00f806802c00eb802000e206e03601a00617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e9701b807c03001780a801d1801c008003201600a0022b006002c81580a804800c4700b803c01000740340148801400600200088030011e80dc06c03541880948083f81f80f80780383c01620ae05602a0121e80ec07403941880a4d8068032418c0c40447c83d81e80e806c02e2f808003e81e80d805c8003fc1f40f607702fa5006801800a404c008bc02000f20760340163f01c00dd06d0350199c20de06e03601a00a08003fc1f40f606f02fb7817c0a004f825811d55003e0110078013ab1c0c0fa06d03300b7a01c0ef008003c81d00e206701bc001f40e806b01d80c005a0249700f806e03001780a8022007bc02000f2071033816006f2803901a80c803701800b405201200500200091e01f00dc04001f00d004400fc80d406401b80a404e0120050013a01bb40e206f03200bf041620a904f00b803c010,0x14c21478143c140013c41360130912b2125b120411ad115610ff10a810510ffa0fa30f4c0ef50e9e0e470df00d990d420ceb0c940c3d0be60b8f0b380ae10a8a0a3309dc0985092e08d70880082907e00796074d070406bb0672062805de0594054a050104b8046e042503e6039a0382032b02c80264020d0175011100a200560000)) else (if page < 12 then (0xd6205a02b0153811abc0c205f02a013f811abc0f206102d0167880ff078830413a099be02000fa07103581700776004001f40c205502801240410007d030816c0a003e01d808003e0168f01840b603e01d808003e016e046af03c81680b20198f017807c03b010007c03a0168f01fc0c203e010007c03400ebe02000fe07d0360170077c4080030413a0999401c40ca03801800a4011c408f01fc0b602000f80677601680ac054e800e003501980c8060e280e00307140720192e982b005974c150028bf60ae01765f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04edb60e003063405700bb430320091cf81d40e6035019abf827013001c00c5d105602a0058028bf40ac05400b0051bb023006102d00dc04001900470235784600c205a01b8080032008e200c005e029010007c03200b8c016005201f00c8058023c08d5e05a02b0153811b0c1aa05a02b702357835c0b40548c016006e02000e806402d1c01e008003a01a00c8032aa047807c03700f80680320110024a00e206701b80c00520248e01f40aa03b010007c03b280340194070030014809a5007103280e00600290137c03800f006a03301900c12c03e81c407602f01680a65003701800b40520260045e00fe079038812406e0199600f006002d015004400b2903a01b00d00650220092fa07403601a00ca0440125f40e805c02c01540880148f812805401a00700300171802c007c032011003cb00d803c01800b40477804001e40e606801c5f00fe07d0388194077ca0cd05e02b415408c,0x11f811c6117a112e10e4108d10290fac0f480efc0e980e340ddd0da00d490cf20cc00c740c4f0c2a0c050be00bbb0b960b710b4c0b270b020add0ab80a930a6e0a490a0a09cb098c094d08e70874081007b9077a073b06fc06a5064e05db0584052d04d6047f042903d2037b032402cd0276021f01c80171012700dd009300490000) else (0x3b51abc0f606603201580a803b9701c40d603e01d80c005e026d6206a03301925c07103700f806e02f014803b8808003f81e80e206701f00a402d1f04001f40d805c01d808003e01de202000fa06501800b40375500520190050027d01b007c03b01800b404801f005f57358cb00fa07101d80bc05a024eac7030be02000fa0710330170077d58e0607d03881b40cd7c04001f40f406102a80f2000fa06c03081540a003c0100067b51d00d5e17c04001f40e206a0330170079c403f81f4041c403e8154070024010007c03bc08d0e0ce03f817c0a9d58e0617c07801fc0fa06f01dd5408e00ec05a02b0100074034006c680ae05600ec057d58e061c407c03c00fe07dafc0900087401e00e006403001680a804801400663406082c405c02c8003f81e80e206701f00dc06002900470033815c07f03881bc0c1c404001fc0f406e02b8098033ac41c0060e2046406002d012008003a0190065540148044014009f907283341920adb802000fe071036013c060011cd06482b4132085e046af03f817c0a801fe046af03f81840be054eac70303f81c40de064e806ed03e81b40cc02df9073833c1920b7057df010007d03981b00797004001f40e206e02680c0023da8d5e07d03881b40cd2c03601340780300168090023d000e405a02b015002400a0030013a01bb40471c03e816c07602000e80679f1bb7c01c80c005a02c81580a80480095d82b414009f04e8216fc08003f81b80d605e01d80dfb51abc0d40660327e03380f806a033019009d980c803501980c804c0246a83341760a004f8276aa00bc02200f0026af07001800b405602a6682ec14009f04e8253b51abc047c08d5e013ed470394019c09203701800a4023da80e406a03301900b405602a4a00ca04901c00c0052011,0x145a13f41390135e12fa1289121811c11182111310fb10a410310fe50f8e0f1e0e910e610dfd0db10d4b0cd80c990c400c1b0b9f0b600ae30a8d0a290a0409930954091808b40878082c07e00794074806ff06b50651060505a1052e050904b2049a042b03e2037e033f02e90293024a020b01bf01760151012c011400bd00570000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x4a00f206501800a404d7803f81e40d006102bdf010007d03d015403b6e0a90500274132087e7e0fe07e01f80f9cfc1fc0f003f01c3a083c01200700085d204e0240038010ba409e048007802174813009000c0042aa827813001e00c5d204f026003c018aaa0e004c01800315fc1f809c03e0072e9027813801e00e5d204e0260038018aaa0fc05701f005dcfc1f80f003e01c3880f90708304133c4080038418209de0602380030417609101ddd82000fa07403881b80d806801f00ec06002f0076c02f00f8076030016808003e01d00b0032f812c05d82000fa07101d80c005a01be201d8070030017809804001f00b003ba01a007803801900c00520260120052000fa07403881ac07c03b01800bc01d0007d03d01c40ca03c01c00c0052026e806c034019408803c01c00c804801494046016e06801b80c005202000c8022000fa07a03a01840b805802800f00417809402dc10007903280dc060029fa07103700f807602f01680a404d0007d03c819c06e0300148092000fa07402d80f807602a00edf810007f03e819c076037017cb807c03b01800bc04c011005d800fa07103081600a002000edf80fe07903881b80bc03e01bfd03881a007603701780b40537f04001f40f406c01800b40550007d03a016c07602000e80525c07103580f8076030017803b901a80cc02d01280480140068003c81c40dc06501d80bc05b1e01f008003e016006802ef008003e81e40ce037014cb00fa06b01d80c005a0249601c40d603b01800b40497c04001f40f206b01d80b6f008003e81e40ae03700cde010007f03c81d00d0037dc06c01d80dc05e02d014ff03f01f60ea06ff4007001c40de064030013f880f9048f1010007f038819c05e0290127100fe06701c00c005e02a00b7a03881ac07c03b01800b404801ae806ed0e202000fe071032017805a029eac7030e205f810007f03881900bd7e04001fc0e206702f00f806fac41e0070,0x162715dd15931549150014c114821443140413c513861347130812c9128a124b120c11cd118e1151111410fc10bf101b0f920f140e960e1a0d9d0d200ca40c260ba90b380ac90a660a03099f093b08d70873081107ad074a06e60684062105ca0573051c04c5046e041703c0036b032f02d602b3024f01eb017c00fc008900250000) else (if page < 15 then (0x74007001c40de06403000bfab1c0c2e008003e81c40dc05001800a74383380fe07103781937601840be05400ff6a35781fc0e206f0326af07f01c40de064017f3e38a81fc0de02feac7032aa071010007d038817005a0298003e81d00e205c016808003a01a008db82000fe06b01e00ec06e030017806a000fa071037014007c03b01780b401d0007f038819c0bc03701800bc0558d02740ae05601fc0fa03b00f8076800dc06002f00f806402801100455404001c40ca05001e00e005a029ed46af0b802000fe07102680a402355025c03e01b80bc0540290088013d01aa0cd06282f01700b205602a3811abc23006102d00dc052019008f0235784600c205a01b8074032016f403e01d80c005a02a00f8074023c00c0052026010007402200e002ee01f00ec06002f016809001c00c8003e81e80e806c01f00ec05401aa003b01800b4048011007002c0110007d03d01d00e206e02800b4023c4096047006002d010007400b1104001f40c204d01800b4023d00dda1c403e81c405e02d014c001840ae05001b807c032014e204901b80b40520200088032f812c04001f40d603b01800b78808003f81e80ce03001780b6aa04600b003701000640140088003c81c409203001480800332e038819c07c03701800bc055c403b00bc05202000f80580237c08e02000fa05b01d808003b0007d036015407602000f8076ec0fe07903880ec06e02f014f102fa06801800a40400190045fc06002d015008003a01a0067202d01580a801c00c00540092f04001f40f406c01800b40552f02c00c00520260100064011c408f01fc0ae02000f80765003701800a4048019003cb00d8030016809003a0119401c409203701780a40232c036013407802d01480465006801b80c005e0290124700b803b010007c03a00ce201f40f207101780b40531f04001f40b603b0100076f808003f81f40e806c01dde00f20740388184092038be02000fa06c030816c0777c04001f40d805500edf00fa07a038818409babc1c007f02f815003fb00c905b8280132087e046af030817c0a801f8c01840aa03700f80665807d03280c005a02a,0x185317fa177a172e16ef16a3165716181598151b149e142113b1133e12cf125c11e911761106109310200fb10f430ed40e640df50d850d210cbd0c570bf40b920b2e0aca0a640a01099d093908d50872080f07ab074706e50681061d05c6056f051804c1046a041303bc0365030e02b70260020901bf0175012900e00094004a0000) else (0xd003801800a40480200088038018008e202000f206803080c005202400c8046000e206c03401400780300168090019c08d5e11e030815007c03b00f807402dc0c1e0070e2036c17c0a004e8250117c40788304141c0c0e406a0330192e9026012006101080778803f00ff3f080838418207e03e4780bc037017808003e0190075d02aa047817609d04d80f80400160088013880ae04f01e005c01e0084001c40dc06c02800f005a0290066b108083040fc0709600f005e02d015004400b740120010ba40c10508078038018aaa0fc05601f00595541c009e030007aaa827813801e00e5d004c0062aa82b813002e00c76a2d381680ac054ba009e00f5d004e0072e8169c045748b52022b5209e011007ae9169c13c02200f6b006702b80fe071037ff03e019c0ae03f01e00e206fe106a830413fb00c1050026412c094f005882b814a090042dd004e02600420118003e81e80ca03b01800bc05bac43880fe07c03c00fb55038812f01800b403a019008cb80fe06b01d80dc06002f014dc010007103701940a0030b802000f207103701400600299701b807c03001780a403e0079601f40d602f01680a7e81c40dc06802800c00520260047d03c818409202d0148046c008003081780b805000cde010007d03c81a00ae038e7c06a03301935704600c205500f8066f008003e81e40d005801c4400e205001480800320110076b103c81680b2019e203fc1c20c10507803801800b405402000c8058022005aa81c408f00bc05602000f80127c12208f032db82000f206501e00dc06403001480538819409e03e01d80bc05a00eaa804f017803c0092c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03bed46af0b802000fa0710370140060029,0x1418139c131e12a1122111fc11a51175113610ea10c7107b10170f8a0f330ec30e840e2d0e080dbc0d7d0d3e0cff0cda0c9b0c5c0c370c120bed0bc80b960b570b0b0aa80a790a3009e709a8094508f90893082f07d80774071006c60657060205ab0554052204d6047f041b03dc039f032402be028f021201b00171011a00800000))) else (if page < 18 then (if page < 17 then (0xbc01fc0fa07902c00df8812e03881ac05e029bc01f40f206102b80df8812e038819c05e02de200bc05a01f00e80478807f03e81c405e02de820f007001c00c1cfc1fc0f803f01e2aa83e01e007803873f07c03c00f0070e820f804f01e003d5541e009c0380072aa83c01c00700306af07001cc0c12e03901b80c803e01b80c005e02d0090038009f40f407403600e0064030016809004201dc105d827413208c045f6b0e203f81f8020e200fc05f74005a025009002800d0006102f01700a002000e80680197809402000f206701b80c0053c407f838418209fb802000e206c0340184060011a003e01b80bc054029010004401c008aa81c409604a005a0290130046e80278130090010f101f40bc050027c12c0860426e02ec16e0a90500274132084ba00c1050827806e01c00bdd004c00dc0440170050012aa83f01c007c03055505702a005c028aaa0fc04f01f003d5f806e01900b80280097e03880c104880a003d7401380980308086e8030414201c00c5d0060828403c01cba455507802600e0018aaa0ae05600b8059c009c03501980c806000e6682b411a086afc5550096782bc11e0848a0430212fc08003f81e80dc05701f5e0100079032816008a0388f017807c03700f8074034019e806ed03881a80d2029e204780c205b00f8066fd17441580a8012c001f40e806102d80f807602000f805b5783800d40660320183811abcaa811e08e018407c03b00f807402374813c09c04c0240043bc0b7050027c13408ed621c403e81e00c00208003e81d00e206b01d80c005a00cf005602400fa07003681980217c04001f40e206502e00f2fa0b704001e40e805801e00dc06402000c8053880fe07e03e01c00c10507101820ae05602a0140090,0x13f413aa1360131612cc1282123811f911ba117b113c10fd10be107f104d0fb50f2c0ee30ea40e810e350dc50d610d240cc00c440bde0b9f0b3b0ad80a7f0a2609e709a80969091d08d108920853081407c807890733070406df06b0068e063705e0057c053004e604a7042a03de0351030502bc02700200019d014600ae00570000) else (0x2800f806002000f806802c0110070022e9027013009000a8043e41ec0f40740360153da8e826afaa811e02f00ec06e02000f80380096a0aaa0900090042fc08003f81f40dc06002d015009c03b01b8078025d58e0612e038819007603701800bc01d5500fa06c030814006002d01200740237808c02dc10007902c00dc04a02000cc6417606e01d80c005e02000f805801dc409704780ee030017808003e011bc05c01f00ec04001f00e8038019d80e005a01f00e806402c0110044001f40e206e03400e005a0290044001e40e206502800f006002d0155f810007f03e81b80ce03b01bdf810007f038815c09e03e01beb10e205f02f007d03c81c40c96003c81c40c205b02c014004155038811e02d807c0320110024400e2061018007402200c003d540e204b825002f014804400d55025806c01d80c005a00c00373e0e202000fe07901800bc0534007803000f8074028011005f102fc11e04001fc0b602000ffd02d80f807602a01000740330007d03d01540700320120077e81c40d003801680a4018008e204740d00300148080032008e201b806002f010007c03200b8f80c005a02a010007403400cea03001680a804001d00d00338813603c815c07002600fca006e030014809001e0078c00dc05202000f806400b7804001e40ec07403080663807d030808003a01a00a7100fa07902a807c03a019aa81c40be816003e019008c700fa0610168074034011e2035418209d04d0264109d80dc05e02d0148038011e009e03801a80cc06400f5602600d406603200b00317e03f81f40c204f01d80be5c07f02780dc05e029008c780fe06101d807c03a0168c017c0ae03701000640297003c81c40d806101480478812e03580bc05201f008f100ec02f014807c032011c0052026010006402c005e204d80fe06701c00bc02dc408f007c032011005eaf07001e40b405900cc700b803b00f80740337c03e81e40c204d016ca00d002f014804400fabc1f8071036819805be00ce03f81bc0c802fe203701b00c104e82663803b00e806402200b,0x177a16fe16b21669164415d1159214ed146d13ed136f12f11280121111a3113310c3105f0ffb0f950f310ecb0e670e010d9b0d350cd30c6f0c0d0baa0b480ae40a800a1c09ba0963090c08b5085e080707b00757070006a9065505ff05a9055204fb04a4044d03f6039f034802f4029d0253020701bd0173012900dd0094004a0000)) else (if page < 19 then (0x1ac0cd05d828013a091e203e419a0c104e82678809f04e8247880e104f8277880cf06082b413e09df003901c00b405602a00480140060027f83bc1c80afe8210106081f80e4070eae072ed47410397f83bc1c80cfda06b0352aa04b00d803b01800b4022005d621c404081f80f1c40800384182099e201d8070026010007c034011003f10067da0e7fc08d5e5540e205840c202900e8066e807101980c100f0072f016e0a50500274132085e203fc19e0a004f8212aa83801820b1038018005dd001c007903501a40c0029e20304142091aaa1c4078038015c08003000c003f1e030815c07c03700f80740353a03e816c07c03b015007f880ff06082bc047dac3880c103f01e38808003f816c05402000fca006e03001780a402a00888014009a0300168080022007b802000fe071032814005e011e200f6e9030414209000f00700217e8ba20c105880b0051c406082bc153f00c005e02a013008003e01a00b0046fc030416202c01470030416209c03000b005001cd806082741320968f00f807602000f807402c00ed606682ec15a0a004ef0303e81ec0cc06401ddd00e20184042019d621c409781f40f20710324b80dc04f01f00c005e02a008f101e00ac03c01c0058010ba411804f027013003801b808804001e0050020009820bb04f827412c08ec204f01f00dc06001f00c804401174025c11001f00c005e02000c804802200e006002ae8027813003700bca00e206501c00a404c011bf02000fe07603881ac07c03bd5e17807002000f207103501900c005a02b00def008003f81e40aa03700ceb10bc03e010007403881a80c8037e7c0e003301900c1da8dda0f003876a35783c00e10007f03d01c40dc06c02f014007c030c6c0f106082c405c028,0x140513bc13721342131212c8124b121c11d011b811931164114210dc109d10600fef0fd90fc10f4e0f020eac0e620e090db00d800d0d0ca90c520c150bd60b7f0b280ac40a600a4a09f109a5097508fa08bb0858081c07b8076f072306e4068b062705d0052904e0047103ca038b033402d0023601df016c012d00fb00c9004c0000) else (0xbf01c40bc04a012008003c81c4052019c681c406080b80512801b80bc05202400c80478185f010007d03881980aa03b00edd2060828412001e00c0042aa008f8812906081dc05e02000f8047b51554120010e806ed03f81c40de069014f0235787102f811e04001f40c202000f805801dc08d5e07d03081740add041fc0e003f0183880f007003040fc0780380182f017007602f010007c03a0140074b00de06b01e00c005a024be81f40d606102d80f807601fe2030414007000f0073880c105001c00c0020008dd00e2038413202f016804788179060dd10e203041220700145d10e2030415e0a001600a35881e40e206a034f1025c030017808c01dc4060827012002e01400700217e03880c101400435887102020f006081831b17443880c101700a2e8871018209101600a2e8071018209400f0073b587102020e10608082aa04400e20610180074032011005001bb51abcba0555ba21c406081c005c028bf61c406081c005dcfc3880e106082800f8069014e362e8830416202e0164a00d003701800a4022007ed455503501980c802200500180096a0aaa0ae04e00b803955023c03e01d808003e016008802c009c406082bc13e09de203fc1c20c104cc801a80cc06401100400140060025e010007903b01840aa038e203c4182091d621c40be05e00fa07903081538810007c83040fb7401b00c1050027812803700bea02f81780a004f827413408e04670837c18209fe106082dc13e0960475d00e202400c2021d620fe03881bc0c91c030816c07602d00e8047880c10568246fc071018202c0145d204f0270120061010f101fe0f9060f102020fe07803800fa020e2038413a099ba01c400f0070021c80cf05f02bc1540a60425d00e2027403c010,0x14081388134912f2127f1226120e11aa1178111f108510390ffa0f960f270ed00e6c0e220dcb0d720d4f0d030caa0c6b0c210bbd0b7e0b320ae60a9a0a4e0a0209820950090408c5085f081307bc074906fd067d064006030593053c050c04a60469040303930364031b02dc029d0246021601d7018b015b010400d40095003f0000)))) else (if page < 23 then (if page < 21 then (0x2fd03c41820b101600a2e807101c205500adc0100071036019c0c2030008f1023805b0100074022005e201fc0fa07903601a0071c40be01f40f20610148076000fa07403580ec06002d014f102f811c04001f40d805c01000778810007f839019e09fe820f807001e00c17e0ba012808c02a013003801b80c004c020008802b880f106082bf8811c010007c03a01400671025205501c00900400190045fa0e2030413802c00e00435885e010007903881a00c205a01b80a6e8071018201e00c5d02aa046013809801c008002c0110056da34383741b40d604e8158099d80c005a02a010007c03a005e2018404201fe2036c1b00b805002741330007d03a01c40d806802e0140078030ba01c404880700317403880e10480086fc02a0130090004d001800a404c02000c805402200eba457f07c02600f0018bf455507c02b00f002cba455507002400c0010ba455507c02700f001cba055507e03c00f8070d5e5d02aa83800c1740aaa0fc07c01f00f17804001fc0f206501b80a6e815541f00e003c0183b51abcba455504c0062e80304134099016804401b7e02300a804e026012003800b6f03501820b704f82441092807602d014807402200e005e082bc10a03fba011804e026007002900b0046f007903b01c40c2058014fe03801a80cc06082f014009d04a02323805c01e008003a013eac6af039f1005a013008f6b0e2038418209d0105c02dc08003f01c40d806a034019806002e9401e40ce03701800a4049c08dda5d00e200840231902e81540780380124b00d803b01800bc05a00ced473f07801c3880c10585d00e204b823c030017809804001f0088012e9030414209000e00600217804001e40d006102a80e38808003f81c40bc02f016807c0237804001e40e605801c70235783800be05400fdd02aa801f5785e02500fc07c02000f806a03200dc060029,0x155a150e14cf146b141413bd136613031292124812091162113210db1077101e0f9e0f5f0edf0e790e180de80d910d140cd50c960c570be80b9c0b500b040ab80a6c0a2d09e1098a093e08f20899083307dd077b074c06e6068f061205c805a305730527049c044503f903af0358032603030276021d01c60155010b00bf009a0000) else (if page < 22 then (0x38810107c83a41820a904a7100fe07103380a4048016e2038010007103000bc03fc20c105d82bc13e084e203fc1e20e40708353880f906c830413a0998c00dc03e01900880165803b01680a402200bbf41c406080b0050010c6c1c406080b80580289401e40e2030014808e3803b00f8074022005ed409c03e81840ba056d5e0e003e81740ac01de2047803e01d008801e5807d03880b4054029c105f02ec1520a0048c001820be05e02e012320030008403c0180087101fe0c104f8276e807101c2021008e6832414009d04cf101980c104f8276aa827012001c00871018209f04ce5c0e2024404fda8d5e17e04001fc0c805402780f80777804001e40ec06102480a7b5169c38817e08f02000fe054010007fb51abcba0110070012406002d010007c023da8d5e5d00e204782300e0010007c032011e203fc1e20e4070833eaa04780bc03b01b808003e01100276b0e203840f0020e7e1c407f03f01c207e03c00839f15579f169fa09abc1e0070ed46af2e9155413c01eaaa0980480060021c08d5e17808e02000f207103381840760370100077b51abc25807203881a80cc03c01800b40192c03881ac0760300168032e815541fc0f803f01e2aa04400e204901800bc04001d008802ae8155400b55023c11c01f00ec06e02000f807402200aba0555005f101fe0ee06a034019e0c90470213b585e01fc0f804001d00d0037d5e0fe07002b80be05402780bae815540e7c4070833c13e091bf02000fe079038816c07c03b01b80bef008003c81c40aa04901c4e80d605b01f00f007602f00d4b00fa07101d80bc05a005d5e5d02aa83c00e1d80c005a024010007403200bbf45d12aa04a02300ac05400e006002000c8050014004e203841a80a004f823b8185f01f808003c81b00cc06401e00efb5871026c0fe07c00f804c016afc03700f805c014004,0x152e14d71480142913e01396134c130212b8126c122011d6118c114010f410aa106010170fcd0f830f460f070ecb0e8e0e4f0e1f0ded0d6d0d160c960c090b7c0b320abf0a800a1a0a0209ea09b8096c092d088607f907a2075606d606b1062405ff058e052804c2049d046003e2038b032702d002910230017c013200b2004c0000) else (0x76a35784b025006f03200f007003001680a6f012805b82000f207403400dc06002901275638187100fe07d038818409e030017803b7615503880c101780b40400190088038015c08d5e17804001e40e806102d015006f55022007103080c003e019008802800974038809e04c00b4052022010004400bd002e00e004001c40d806002780a4023d58e0617004001c40cc06402800bc05b55038812e094044005e02901000440198d0aa81c408882b00e202f010007c02355010006102a814007803700e806402355025812803400ec06002d014807403355025c12803280ec06e03001780a402355025003701800a40480110050012aa071025011801800a40400190057400e204b82500e003000bc052011eac7030be01f40e206603080ec03bc08d5e1c40be05e00fa0790308152aa04780b603b01b807c0320110027103081340760300148074032011aa8110038818405202000f80440195f838811e010007c03200e0030013e81d00e206102c0134078020008dc025c07d038819c09e03e0178046000fa07102780f807602f0168046aa04400c204901800b403e011ba05550e204b006002d00e8046aa071023c07f030807c0220048003e81e80e205c01680a805355038812f01800a403a019008f6b0e2033418209d04c82300417c03e81e40e206101e00b403bc409400c005a02900e8064023c08d5e1c408f01840a801f0077022fd071018206001600a0043c40d603e01e00dc05e02d014eb10e201f40f207103701400611802a80dc05202000f8064023ac438817104001f40f2071014e801c00b40540290130074023550388057016807c03a01900a4001c40d004d01e00b4052011e201fc0ca06102a809003e01dd621c408f01840a801f00d005be81e40ca03001680a80520269401e40e203701780a4049c405c02a414009d04c82165007102480e005a029008c6006e02900f8064028011bc02000fa07903b01c40537803c81d80e807103080a78810007f83781ae09f0476b032e828013a09902601238817e03f81e40e206b01f4400a002f016808002200bba41c406082bc13e01c0087101f80f003e01c0042011ba05540e2026003e01d008c7007802d00e80680320119601ac09a03b01800b40231e03f813c07601f00e804788074030815404801f00cf1022208003f81840b601f,0x1a8b19fe197318e6185917d9175916d9165915d9155914d9145913d9135912e612731200118d111a10a710380fc50f520ee30e720e020d9c0d360cd00c6d0c070ba10b3d0ad90a730a0d09ab094508e1087b081907b3075006ec0686062405cd0576051f04c80471041a03c3036a031302bc0263020c01b3015c010500ae00570000))) else (if page < 25 then (if page < 24 then (0x357871010007d03c81840aa02000f8077ab1c0cbf45d12aa071015808003f81f40e803001680a403e01900b6b10e205e00fa079030815007c02a00ff0235787102fc11e04001fc0a802000fdd02aa07102fe0e104e80f8070030008dd02aa071025e0e104e80f8070030008dd02aa071025209c04c00a404001d00d0044015c40bc02000fa079034019406002d014eaf2aa07102f00e407002000fa07903000c005e0290130074023740aa81c4096838413a03e01c00c002355010007d030813405a029010007c0237e0388178054026012008003c81d00c203001480900410007d03a018409a03001680900237e02300a804c02400f206101b808003fc403e81e40c202d014807c03a011d621c40bc01f40f2076035818407c01fd621c40bc02000fa07903b01840a002000fd540e205f410007903080c005a019008d540e2014006002f0168080032011007002b8808003e81d00d805c01800bc05a00caa805001f00dc06002f01500a404c02000e804401d7e038807d02e014009e03001780a404c02000e80440119e0cd05f02ec14009f04ef02357871010007f03081680a002000f80675887102c208003f81c40a0030017d540e205fc0e206101800b404001d008f0235795502c206101f00ec03e01d008d7e2aa07100a003001780740320140088013811abc38808003081780a80500100074032014ed46af0e202000fe07a03901c40bc05001800bc05bc08d5e1c40bc02000f207103080a403e019e8070235787102f008003e81e40c203e010007c033c08d5e5d02aa07101c008003c81c40c2030016807c032012008f0235795501c008003c81c40c204d01d80c005a02000f8047811abc2c00e004001e40c204d010007c02355038812c02800c005a029013008003e011e806ed2aa07102fa02f01680478806c034017807c03001680a404001f00e802f811abcaa81c404001fc0e206101800b404001f00e8046aa071025811c01800b404001d007801b811abcaa81c407002000f207103080f805a02000f8074023da8d5e17004001e40e4071037014006002d8003c81c40ca05001e00c005a00ce201e40e206501780b4029c08d5e1c40bf02000fe06e0308152e8071025803001680a403a011004dd00e204a423c03e01800b404001f00e804401574038811f01800b405202600e80474485801c00cc04001e40e202000fc001fe0d406782ec16e0afd5e1c40be05e01f80f807801c00c3c407f03f01f00e003c01800412808c02dc0ee03701800a4040019008eec0bf05e00fe0790308158076037b802000f20710360124060011aa8110038818406002d010006402200ed5c1c4077033c15e09d04c81c40a2011dd855408f04600f205601d80dc04001f00c8046e915541c009c0300073b51748aaa09c00e7102c013a04001840b605001f00a8041740aa81c408f0470230110070827407c0380180046fc12e05d82dc10007f02780ec06e030017803bb51abc10007f03881900bc05001d80c005e00e,0x21f62176209b201b1f9b1f1b1e9b1e011d831cb51c351bb51b011a911a1119a019201893181317861708166115ad155714ca145713d7135712ca1230118910fc10550f870ec60e390dac0d460cae0bfa0b7a0ab90a2c09bc096508f2087f07e5077206ff06a8063505d1055304e0047c03fc037c02e20296025701d90132009a0000) else (0x1ac43880f0040dd02aa07102fa0e104e80f8070030008eb10e205c410007d03c81c758871023c11c030807c03a016d620f803081680b3c403581840b602a00f80678807f03c81c40d602d00d71010007f03c81c40b602f01500775887102f00ff04001f40f207103280b404001f008f1023e08003e81c40ca030016eb134487102e00ff04001e40e206503000c005bac438812d03e81e40e2064eac7030e204b41fe0ee06f02000fa079038819758871023208003e81c40cc030016dc010007903881940c203001680478817c09602000fa07103280c005bac438817e0be03c010007f03e81bb5887102e00f004001fc0fa06401800b4052024e061c40b882000fa07103200bc05bc403c81c40dc02f01680a6000fe07603881b80d606801f00ec06002de201d009e03801780b4052014e201d0070029012008003e019002f02357955038807d03a00e005a024010007c03a019c685540e200bc05a029010007c03b55038802f01680a404001f00ceb12e8071023c09e04c01f40f2061010004758871023e07d03c81c00c374038812908f00c005a029010007c03a011fa04d01d80c005a029010007c03b55038811101800a40400190056b10e203e010007d03200c005a029d621c407e03e01c007d03c819006002d014f100e802d0148074032011d621c404001f40f206101800a4040019008d540e204b80e802f01500a4028011e204a40b8030016809004001d0064700fa04d01d807c03a011e200bc03e01d00c8044011740aa81c404e026009e02f014808003a011aa81c408f81d8070030016808003e01d008d540e204b025002d01480440097e0aa81c409604a01580a8048004400955038805002680c005a029010007c022004e203d015a099042d540e204bc0bc030014809804001f008eb107e03e01c0081aa812c09400ec06e03001680a4022004bc02000fe07903a019c070029d6211e02a013c076037010007c023da8cba57f0e2027409804800c5882a00e002e0140043e41c20c105f02ec13bf20e106082f817809fe006682f81700ae04e018003fc00cd05f02e0138060017807e000c105f02f016e0a08003841820be05e02e013f00070830417c0bb04cf0028413e06000e0062000c105f02f01700a0e803e01e00ec070032012007c03a01900b003bb587101fc08003e81e409e02f0130067b587102760fe03e81e404c01f,0x1b111adf1a5f1a0619a01961190a18b31842179b1737169d164415aa153714c6145513e2134812d5127e11f41190111f107810050f9f0f120eb90e2c0dbd0d570ce40c570c000b730b000a8f0a3809e1095408c7086107e1075407170697065805d805740501049b0452040903c0035d02fa02b00259020f01c6017c00e600660000)) else (if page < 26 then (0xe806ed0e2038415a07d03c81c005e021d621c407801f40f007101780a4043c406c028013207f03d01c40ce03e014f101c0071017808403fc407f83e01900ad04e8264109c407f838413bc407c81f4041c407f82b414009e03c0183880f906402b414009d04c8213038810007f83901bc0afb703b80f806e03001780a804001f00d0047880ff07b835013e08ee204d01d80c005e02d010007c0238d0aa80ae038813c07c03b01680800320118003081780b005001f008003e01a00b5540e204441fe0cf04f821004001d00c804400b74038807102680c005e02000f8074023e40e206701f00dc06403001780a802d7e03880af02800c005a02000f807402200eeac7032aa05c40e203c01d80dc06002d014dd02aa071013007f03080c005a029010007c023740aa81c404e00c005a0290100064023740aa81c4030813c06002d014808003a011aa8085038818407603701800b405202000f8047811abcaa81c403080c005a0290100074033c409482000f206802c008003355038817809482000f2071032812405a029c685540e202b8158068014807c03bc409682000f20710148090042019e806ed0e202000fe071032013c05a02900ff100fa07903080c00520240100064023c403c819c07c030014809002d55038806c028013c06002d014808002355038817101800b405201100270235782000fa07103081780a804d01f00f0076038010007c032016d5e1c40b883f01f008003e01c40c802d014f6a35787100fa07203881b80d006402800b4053c403e81e40c202000e8067a01c08d0e1c407f03e019c08003e81c40a804f01680a404201d00a740376871010007d03c819006002d014f6b0e203f01f008003880a4048014aa81c4094814006001f00c8046aa015c07c03701900c0052026010007c032016008d5405b82000f207403400f806e030014809804001f00e806802a011e806ed097019009e03e01800bc0520260075540e204bc0b8030014808003a019aa81c409701c40dc06802e00c005e029013008003a019e206102480c005202600e8067811abcaa807d03c817807c03b01b80c005202000f806402c01100700375783e00e206a03480a6fc071015009802800c004001d008803801155022005001800a404001d008803bac19a0bb0568290119c407f83901bc0d0067832417808f045813b5887101e007f03e81b80a0030014f5638185c417608003e81c409e03b01b80c005e011d621c404001f40f207103080c005e011e2037819a0a004f82741197c04001f40f207103580ef5887102fa08003f81c40c802fe203e41aa0ad042eb10e205c41e007f03e81bb880e1067828013e084,0x1e3c1dbc1d491ccb1c811c1d1bed1bbd1b661b021afa1ab01a2619dc196d18e0186317c9174916cd164015b315191499140c137212e5128111f411811110108310050fa10f210ebb0de00d530cb90c620b870b070a940a2e098708ac081f07ac06f8069605ae056204d504620419038e031b027401f4019d014600e000a3004a0000) else (0x3769abcd0e1c407c03801820ac05081f40e206001c00dc05c02c014808003e011cba1c407e028013c07d03880b003fac0cba5540e205c414009d04c81c40d0061014808003e011d0e1c407002b00fa07101700b004201fe2038015807d03880b805801f0086b10e201f40e2061014807f2e87101f80e104f01f40e202c00fdd004e02600d003801800a404c016008f101e00e101700b0042011e203f01e00e105600b8058010c6c5f905880b8058010cba1c407e027805fc401780b405201f00c8047a01bb43880f007082800fa07001780b7880fc07082b014207c016007c023c407082b00e002c010807c023c407002b00e002c010807ee81698aa81c407c838403e011ed46af0e205f823c08003f81e40e203e010007f880ff07e03840f801c00c74037687100f207101780b4053a1c3880fc07081f00e206f017f6a3579554388028008702357871010007d03c81840b005402800838808003e81d00d806101780b403a011d5e1c407001f40f207103000bc05a011d5e1c404001f40f206c03501980c806101f008003e0198003fc19e0cd064831416fac438807d03c81c40c202d01000675887100fa079038818405e02d00ef101920a904e82678808003e81b00c205500f80674419743880a9050027413207d03c81c40d8011d621c407001f40f20710178047b487101c207d03c01c405e028010f101fe0ac04f027013008003000b004001ecba1c407e02b413dc407e027012008003f81f00dc061017809804001f0027101f80f807a838015a09d04c8250119c407e03801920a404e8264118085e203d41b009d04cf6a35787102fc07f03c81c40aa03ed0e1c407e038415a09e03e01c405e02900273f0e203f01c207c03880bc058021d5e1c407e038415a09e03e81e40e202f014808003e011f907283841920b8e046af2aa071010007f030814005202000f807402374038810007e038415c07c017007c023abcba05540e203f01c208003e01e40e202900f8074023c08d5e5540e202000fa06102800a404001f00e8046fc174015009c04c02400f207101c00c005202600b00475787102fa0ad04f01f40e006101780a4041da8d5e5540e202000fa07102800bc052019008803fb51abcaa81c4038814005e02901000740235500a003801800bc052026010007402200fed46af0e201f40e206101780a403e011e2032415a09d04c82138816104001f40c202f010007c03a00ed5e1c407001f40f207101780a404001fe061c403e81e40e206401780a7880e105680b804374838809e04801c00c2021,0x1d0e1c0c1b991ad81a5819e7198e191b189b184417e01794175516fe167e160d15a9155214ec145213fb1395132f12e3125611d8115810a4104d0fda0f670f2a0ec60e2c0dc60d530cc80c890bd70b590ae80aab0a3809ab09380884084807a10721066d05c60512048503de035102c4024401fa017c00fc009600590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1726 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7548 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x200000000000000080000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000100000100000002000010020000000020020001000000000180520180020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7549 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7549 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7549 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7549 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7549 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7549 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7549 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7549 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7549 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7549 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7549 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7549 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7549 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7549 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7549 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7549 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7549 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7549 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7549 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7549 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7549 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7549 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7549 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7549 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7549 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7549 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 62, refAt (1664+i.val)<7549 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1726) : refAt i<7549 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7549, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1726) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7549, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1726
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x329823980ca602fe0329805f80ca61432032983f680ca60fb20329810680ca6092a0329824980ca609220329819480cae0596032b848a80cae000a032b865580cae0d86032b85e880cae00ae05f08194c33b4065304830194c121c065307d90194c1234065306070194c02fc065304cd0194c18840653095d0194c262c065304730194c05fc06530d1f0194c0c24065304f70194c25f406530d770194c1d8406ed0325867680c961a660325801e80c961422032586b280c9606ea032580db80c9604ce0325824180c96090e0325824680c9603720325848280c96065e0325849a80c9606ae0325830380c9609ee0325824480c96090a0325824080c96136e0325812b80c9607060325805f80c96099a0325850c80c960922032581fb80c960fda032583ec80c9613b20325824a80c960212032580c380c961416032585e180c96140a0325816580c96019a0325818480c9602820325802280c96058e0325810980c9601920325841a80c9619da0325821780c9609ee0325824180c96090e032584cf80c96162a0325822d80c9601ee0bba8163c33b4058f01870163c1fb4058f09d90163c124c058f04910163c28a4058f009906704050619da014182488050607ee014184ec80506030e01418084805061416014182fd805060b5e014180a0828a2019b01870066c02fc019b0bcb0066c113c019b04590066c03340bf5025786768095e068e025783e48095e0922025781fb8095e0fda025782468095e0c0e025783ec8095e099a025783108095e12ba025785088095e041a0257824b8095e087e025782498095e087a025784ec8095e09ca025786ac8095e1abe0257824d8095e180e025784dc8095e045a025783f58095e0d2e0257868d8095e1476025782138095e0612025783bb8095e0c72025785fb81ac2007b0ced001ec3594007b0d33001ec2844007b020d001ec1254007b003d012bc1f3404af0329012bc0cb404af09b7012bc12cc04af01b9012bc24d404af01b7012bc25bc04af0481012bc26ec04af0325012bc095c058f04850163c1224058f04f70163c31fc058f06070163c0b1c0657032b01e7c02fc079f037101e7c2514079f0c9101e7c18d4079f065901e7c0414079f011501e7c059c10a10371867680dc609ee0371850880dc6041a037184ec80dc609220371808480dc616620371835080dc60cce08508163c33b4058f0d650163c2844058f07cd0163c26dc058f04810163c1214058f04890163c13dc058f06070163c34cc058f03290163c06e4058f0c7f0163c06dc058f02570163c1394058f04970163c0864058f0d6b0163c270c058f0a1f0163c2174058f0c0b069a400f619da003d86b2800f61a66003d8241800f6090e003d8508800f6007a02c784dd80b1e058e037181e780dc614fe037182dc80dc6036a037081e7c33b4079f0a1101e7c1334079f062101e7c08a4079f03cf02bfc356c0aff0cf302bfc0dcc0aff035502bfc26ec0aff04b302bfc27d40aff07c902bfc11d40aff052502bfc19440aff05cb02bfc15fc0b5b05ad041a40dce19da037381b981f860372086c82d6c33b40b5b0cf302d6c28440b5b020d02d6c27640b5b018302d6c032c0b5b0c3b02d6c22bc0b5b048902d6c2e6c0b5b048502d6c29a40b5b0481025a415fe19da057f8508815fe0452057f81e7815fe06aa057f84dd815fe0966057f84fa815fe0f92057f823a815fe0a4a057f8328815fe1ab6057f8679815fe13b2057f806b815fe0016057f85cd815fe14ea057f853480dca001707ed0005c1254001704910005c05640017015b0005c1c640017000b055140d5619da035581b780d560372037e8163c33b4058f09bb0163c12cc058f04830163c121c058f02290163c27d4058f07c90163c11d4058f0a110163c1494058f06510163c0f3c058f0d5b0163c33cc058f065f0163c1fb4058f04cd0163c1884058f04970163c10fc058f04930163c10f4058f09d90163c1394058f04950163c301c058f07f30163c2774058f022d0163c1f84058f0ab50163c1fdc058f03710163c21b4058f0b9b0163c2f04058f09350163c0564058f015b0163c0594058f02c701aac0d540aff081302bfc2eec0aff057f02d6c2c540f950525867681496036e052580e280dc2079f0ced01e7c26ec079f04b301e7c0864079f022501e7c3574079f09dd01e7c06ac079f01a901e7c2c2c0f9502298676808a6137602298259808a6151a02298534820ba044b0ced0112c35a4044b09a503ee400f619da003d83f6800f61aca003d8699800f60906003d8508800f6041a003d84ec800f609ca003d849d800f6092a003d8249800f60922003d8110800f61ade003d86b9800f61aea003d832f800f619e6003d86bc800f6039a003d801e8089615da0225824080896090a022582448089609ee0225863f808960c8a022583d9808960c0e0225805f80896128a022585ef80896166a022582118089610f602258112808a601320229810f808a6102e02298292808a60bfe0229863b808a6045203cf806881b02007b0ced001ec2844007b01cd001ec35d4007b0cf3001ec197c007b0d73001ec07cc007b0221001ec1fb4007b0487001ec1334007b0621001ec0f3c007b020d001ec125c007b0495001ec124c007b0491001ec081c007b052f001ec35ec007b0185001ec02fc007b0d71001ec1224007b0485001ec1204007b047d001ec26dc007b0b77001ec2514007b0871001ec291c007b0607001ec3464007b0835001ec2114007b0005001ec17cc007b0919001ec1d6c007b04ad001ec00f40b5b0b9d02d6c1e5c0b5b05ad06bec145c1afb03e103a242dde19da0b7780c282dde09220b7781fb82dde0fda0b77850882dde041a0b7784ec82dde12760b77824a82dde09260b77821182dde02120b77858d82dde0d420b7782c282dde0f320b77850582dde01320b7784b782dde01960b77840b82dde106a0b7785bb835f601ae0d7d83338294a1af70ced06bdc12441af703f706bdc35d41af70cf306bdc35cc1af7048706bdc35ec0999) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3d8248800f6007a010f82468043e06ea010f81978043e0fb2010f83038043e0372010f849a8043e036e010f83f68043e09ee010f84828043e06ae010f81338043e0912010f81fb8043e090a010f82408043e136e010f850c8043e04ae010f81c18043e017e010f81928043e0936010f84c58043e08e6010f80738043e02fe010f868f8043e021e014d841a80536108a014d8002805361956014d85e8805360be2014d82f280536029a016d80b680b2e0eee05488087c33b4021f0d330087c00f4021f04830087c121c021f04cd0087c1234021f06070087c2844021f0d650087c0dd4021f01b70087c099c021f04f70087c1224021f04850087c1204021f09b70087c2864021f07d90087c0cbc021f01b90087c2414021f09350087c0d5c021f02570087c0e0c021f00bf0087c1884021f095d0087c0c94021f049b0087c262c021f04730087c05fc021f0d1f0087c0c24021f00e70087c1fb4021f08f90087c0834021f04950087c1244021f03290087c042c021f09ef0087c2074021f014b0087c186c021f09030087c05a4021f016d0087c043c05970ac30165c2c5405950329867680ca609060329824380ca6007a0329824680ca614220329869980ca61aca032981ba80ca603720329848280ca6065e0329849a80ca606ae032980db80ca604ce0329830380ca609ee0329824480ca6090a0329824080ca6136e0329812b80ca607060329826680ca60c42032984ae80ca6064a0329824d80ca61316) (ReplayFast.packedGroup 1 0xf619da003d86b2800f61a66003d8241800f6090e003d8266800f60c42003d84ae800f61422003d8106800f6092a))))
def a0 : List (Nat × Nat) := [(5,0x2aa07102fa05c010007c03a011), (30,0x65d0e203f013c02c), (102,0x70235795500f2071030817807c03b010007c03a011), (160,0x3811abc38807903881840b4029), (274,0x2e807101f80e105600b8058010), (276,0x1abcaaa1c405601c005c02c), (355,0x7100f207103081780b0050014808003e01a), (426,0x3801620ac038018005c02c), (440,0xeac6b10e202000fa0790388184052011), (441,0x39f83e01620ac03c01c005c02c), (658,0x1620ac04881c005c02c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6730133c31b404cf009905934095e19da025782418095e090e025780878095e092e0257821f8095e09260257821e8095e09ca025780d68095e04ae026781168099e030a0267856e8099e1342027c812bc33b404af01ad012bc0fa404af0483012bc121c04af010f012bc046404af02570133c099c064b065f0192c33cc064b09450192c09f4064b02870192c181c064b09f10192c35c4064b01510192c1224064b024d0192c1214064b04810192c11f4064b04790192c0cac064b023f0192c28340649032b867680cae19e6032b81f480cae0232032b83f680cae1422032b810680cae092a032b824880cae005a032b869e80cae140a032b819580cb60ce2032d819480cb61936032d803c80cb60d3a032d863a80cb6010205b48195c010c065700770195c116c06570085057040ca619da0329824880ca607ee0329850880ca6041a0329824a80ca60aa20329839780ca600de03298387816d2064b04910192c0fdc064b04830192c121c064b093b0192c1254064b03250194c035406530763018440356090600d5824380356021600d5864d80356162a00d5803c80356028e00d5806a82d12064b00b90192c02d416290309867680c260922030981fb80c2602320309850880c26041a0309849d80c26089a0309865a80c26026e0309809c82dfa04cf0ced0133c1f7404cf03e90133c046404cf04cd0133c284404cf020d0133c125404cf04910133c295c04cf06450133c12bc04cf08650133c09f404cf04890133c144c04cf096f0133c262c04cf04850133c27a404cf04810133c051404cf047d0133c11e404cf0a450133c1dc404cf02150133c099c061302490184c0b2c061302390184c00b406130bfd0184c2bf40613042b0184c10a4061308150184c1c24061300790184c1ab40d0902cb867680b2e15ea08828133c33b404cf04950133c051404cf0a570133c0fa404cf04910133c0fdc04cf01190133c1fb404cf0a110133c083404cf095f0133c00fc04cf08610133c2b9404cf06890133c10a404cf00330133c2bf41029025786768095e035a025781f48095e0922025781fb8095e0232025783f68095e090e025785088095e12760257824b8095e092a025780db8095e0332025783478095e07260257824c8095e14ae025786b88095e0c0e025782448095e090a025782408095e096a0257823b8095e137e025780a88095e0f96025785288095e005a0257869e8095e140a0257865c8095e0946025784bf8095e0b560257840d8095e02b6070e80a8c33b402a30a5700a8c1fb402a30a1100a8c083402a3049500a8c124402a3003f00a8c035c02a3073300a8c19d402a307f900a8c252c02a30b3b00a8c0f7402a305af00a8c052402a3070f00a8c134402a30159032b4043e19da010f81108043e0fda010f824b8043e087e010f82498043e087a010f82728043e092a010f810c8043e021e015180a680546090201518242805460912015184e580546181e0151856e805460db20151810080546139e0151801f80546101a015186768054609120151827b80546023201518110805461422015181068054613b20151824a8054609220151811380546030201518211805460a220151863d805460f6601518635805461216015184938054600f2075080a6c33b4029b09cd00a6c2844029b04b500a6c2724029b01b703ee4043e19da010f85088043e041a010f824b8043e087e010f82498043e087a010f82728043e092a010f82488043e07ee010f81f48043e035a010f808780536045a014d80bd80536181e014d856e805361342014d8605805360db2014d84a2805360402014d81268053613e2014d811f805360c0e014d85458053607be014d862880536005a014d8338805360a76014d80a88053600a2088c8087c33b4021f01ad0087c0fa4021f04910087c0fdc021f01190087c1334021f06210087c2844021f020d0087c1254021f010f00a6c197c029b0cf300a6c2af4029b087100a6c181c029b079300a6c26ac029b0cf500a6c253c029b023f00a6c0934029b09f100a6c00b4029b073300a6c2a2c029b03df00a6c19c4029b0b2d00a6c14ec029b05af00a6c01440c45010f86768043e035a010f80878053608ee014d81f4805360432014d808c805360442014d83f680536099a014d83108053612ba014d850880536041a014d824b80536087e014d824980536087a014d827280536092a014d810080536180e014d83c98053603da014d84e580536093a014d824c805360912014d80a2805360c0e014d847c80536090a014d833780536029a025782408095e08fa0257825a8095e08f2025780db8095e0de2025783288095e13e2025784c38095e1492025783388095e02da025780828095e1936025783438095e00a6068880d6c33b4035b03e900d6c1244035b03f700d6c0464035b0a1100d6c0834035b09d900d6c24ec035b049500d6c124c035b018100d6c108c035b010900d6c1a84035b0b7d00d6c29cc035b058500d6c29dc035b0bf100d6c04dc035b008700d6c2874035b058702634043e19da010f81108043e1422010f824b8043e092a010f83ee8043e035a010f80db8043e0daa010f83478043e0f26010f81168043e021e025781ce8095e07420257824c8095e12de025783298095e0cbe025786768095e1422025781068095e07d2025783f68095e092a0257808c8095e028a025783378095e137e0257847c8095e092e0257836a8095e045a025783478095e099a025780a68095e14a2025783388095e02da025780828095e1936025783438095e00a6068880b6c33b402db03e900b6c124402db03f700b6c284402db020d00b6c238c02db055100b6c1ddc02db008700b6c057418c1014d867680536092a014d80a28053607d2014d82488053607ee014d808c80536099a014d850880536041a014d84af8053610c2014d8463805360852014d831c81a1a021f0ced0087c2844021f020d0087c2764021f04950087c1244021f04230087c0424021f06a10087c29cc021f0bf10087c2a740c31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf8248802be021e00af812b802be029a00af8240802be090a00af8244802be09ee00af863f802be0c8a00af8303802be14ae00af832f802be19e600af84a2802be07f600af8211802be0e2200af8133802be082600af85f0802be191200af803c802be0a1e00af8405802be13c200af804c802be02b200af80ad802be02ca00af85fd802be07e200af81f6802be18ee00af8351802be173e00af8068802be0b1a00af8107802be09ea00af81fe802be18f200af80578157204cf0ced0133c13dc04cf06070133c295c04cf065f0133c251404cf04230133c124404cf03fb0133c33cc04cf02210133c31fc04cf0a110133c083404cf09d90133c124c04cf09d30133c242c04cf04fd0133c282c04cf) (ReplayFast.packedGroup 2 0x21f0ced0087c0864021f04970087c10fc021f04930087c10f4021f04e50087c0804021f0ad70087c301c021f09c90087c272c021f04810087c1224090900af8676802be044200af83f6802be090600af8243802be142200af8106802be13b200af824a802be0926))))
def a1 : List (Nat × Nat) := [(87,0x65d0e202b00fa07101700b403e010), (106,0xd6065d07c028013a09904001f40e206903080ec05a029), (135,0x7101e00e101700a0042011), (166,0x6360e200b8050010), (168,0x3811abcaa81c404001f40d8061016809003e01d), (182,0x1da8d5e1c404001fc0fa07103400b4052008), (214,0x7100fa07903880b805a029), (307,0x35887100fa071035018405a01f), (357,0x1c407c837013a099), (388,0x3b51abc38808003e81c80e2068032014005a029), (404,0x702357871010007d03601a00c20290120080032008), (405,0xe046af2aa07101c008003e81c40c202d014808003e019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19808c800660fda0019850880066041a0019824a800660a1e0019800c8095e04ce025783888095e17ce025782448095e090a025782408095e1392025783e58095e0336025783e98095e0196025786a38095e0202079880cdc33b4033701a7058a4006619da0019832f800660922001984ec80066030200198211800660a22001980d68006607f60019808c800660fda0019824380066099a0019850880066041a0019824a8006609260019832280066095e0019843280066102a00198244800660a26001984b7800660436001982ba800660ce60019863680066090a001984f4800660132001982838006608b600198236800660902001982a080066042e001982568006613920019800c8066e12d6019b851f8066e09da019b86338259a02f70ced00bdc124402f709d900bdc060402f7042300bdc144402f703fb00bdc284402f7020d00bdc125402f7003f00bdc004402f7076f00bdc202c02f700d700bdc2b9402f7081500bdc04040f3d01338676804ce0922013384ec804ce030201338211804ce0a22013386b2804ce007a013380d6804ce044e01338241804ce090e01338699804ce015e01338029804ce03e60133808c804ce099a01338508804ce041a0133849d804ce092a01338100804ce00ba0133802d804ce004201338401804ce0c8a01338257804ce10ca01338244804ce090a01338240804ce139201338425804ce0f960133869d804ce06b201338099805ee07de017b8542805ee0fe2017b80b3805ee02be017b85c9805ee160e0b148099c33b40267042f0099c121c026708650099c25bc026705c50099c1334026704af0099c1244026709d90099c0604026704230099c1444026703fb0099c0464026707ed0099c28440267020d0099c124c0267043d0099c24ec026704950099c143c026708150099c086c026701010099c15d4026706730099c31b4026709730099c1e640267079f0099c0264026705470099c084c026702170099c1eec02670a550099c220c02670c670099c066c02670629052d4014e19da005381108014e099a005383108014e04320053812b8014e00a601338087804ce0cbe01338679804ce157a01338406804ce10e201338244804ce13560133867a804ce090a01338240804ce1392013384df804ce161607ca8029c33b400a701190029c1fb400a70a110029c083400a704970029c10fc00a704e50029c24ec00a704950029c124c00a704910029c0fdc00a703e90029c014c0267022d0099c05ec026709650099c303c026709a10099c302c026706d90099c2514026704890099c08040267060b0099c1214026704810099c11f4026704790099c1f1c0267032d0099c13bc02670a430099c13cc0267002d0099c0d1c0267013301abc326c06af0cab01abc01e406af014701abc1c8c06af079101abc19bc09d90347867680d1e000a0347824880d1e005a034781f480d1e07ee0347850880d1e041a0347824a80d1e0aa20347846280d1e00de0347803980d1e14ca0347800780d1e0b62034785ac80d1e0f9e0347820482afa065b0ced0196c125c065b043f0196c124c065b04e50196c08b4065b0c0f0196c0804065b03e90196c1fb4065b0a110196c0834065b093b0196c1254065b04910196c00fc065b00110196c1c84065b00830196c021c065b0b090196c2ba4065b07190196c28dc065b0b630196c053c0cdd005386768014e07d2005382488014e07ee005381038014e04320053808c8014e0fda005382668014e0c42005385088014e041a0053849d8014e092a0053802980cb60cbe032d867980cb6157a032d840680cb610e2032d830580cb60912032d84d580cb619ea032d824280cb60902032d823e80cb608f2032d83e380cb6065a034783e580d1e09de0347852180d1e005a0347819780d1e19360347803c80d1e028e0347828780d1e0d3a034783c880d1e0cde034781fa80d1e01020347804382a22065f0ced0197c0014065f03e90197c1244065f03f70197c1fb4065f0a110197c0834065f04970197c1254065f05510197c1cbc065f08c50197c01cc065f00870197c003c065f06cf02d240cb619da032d830380cb60fda032d850880cb6041a032d849d80cb6092a032d824880cb6007e032d839980cb60e42032d804180cb6010a032d80af80cb61612032d839a80cb615d2032d851b80cb60b5e032d828b80cb60066092a8029c33b400a703e90029c046400a704cd0029c188400a7095d0029c284400a7020d0029c125c00a7043f0029c124c00a7043d0029c139400a7093b0029c125400a702010029c301c00a707930029c07b400a7049d0029c126400a701450029c23e400a700530196c05b4065b00290196c008c0ff5005386768014e07d2005383f68014e099a005385088014e041a0053824a8014e020a0053864d8014e0d0e0053802981a2204af0ced012bc088404af07ed012bc284404af020d012bc276404af0495012bc124404af03fb012bc060404af0423012bc06b404af0511012bc043c04af02570196c1224065b04850196c1204065b09c90196c0cb4065f07cb0197c287c065f09bf0197c31f4065f0bed0197c1a6c065f0c61030c40cb619da032d821180cb60302032d851080cb60232032d83f680cb61422032d810680cb613b2032d824a80cb60922032d801f80cb60022032d839980cb60ede032d806780cb6064a032d82d780cb60066032d826581b42064b0ced0192c1394064b04970192c1b5c064b06070192c1f24064b09c30192c11d4064b0c0b0192c20a41615025786768095e0442025780d68095e021e025782488095e13b2025780c08095e0846025782888095e044e0257810c8095e0232025783f68095e1422025781068095e09ca0257849d8095e092e0257824a8095e09260257827b8095e1396025783d98095e18ca025786058095e0db2025786378095e18d2025784858095e150a025785558095e00f2025782878095e02c6025780088095e1292025781078095e0f2a08ec8107c33b4041f02990107c06d40539) (ReplayFast.packedGroup 4 0x19867680066090600198243800661a66001986b280066007a001980578006600a600198510800660232001983f6800661422001981068006613b20019849d80066092a001982488006607f6001980c0800660846001980d6800660a22001980998006602f60019800c8034607c600d181f78034604ae00d1805f803460e2200d180688050e0912014382428050e0902014384e48050e0f96014383e48050e08ea014384148050e0286026780cd8099e0fa6026785df8099e17ba0a8480a1c33b402870a1100a1c08340287049500a1c1d240287001500a1c222c0287093f00a1c057c11a100d1867680346017e00d182488034613b200d180c080346084600d1828880346044e00d1808c803460fda00d1850880346041a00d1849d80346092a00d1827b8034618f600d184858034617be00d184938034610a200d1803c80346028600d185fd8034601a206c0812bc33b404af03ef012bc0fc404af0491012bc276404af0181012bc108c04af0511012bc06b404af0a21012bc046404af04cd012bc284404af020d012bc24ec04af0495012bc191404af04af012bc205404af0489012bc2a1404af0927012bc01e404af080b012bc121404af0157012bc1d4404af000d012bc120404af01fb012bc272404af0a35012bc216404af056d03e94006619da0019824180066090e001980bd800660922001984ec80066030200198211800660a22001980d68006607f6))
def a2 : List (Nat × Nat) := [(12,0x32e87101f809e03e81e40e201f), (41,0x1abc3880fc07082b00fa07101700b403e011), (205,0xd6065d04e8264098048), (263,0x2c413809801700a0038018), (402,0x7032e807101c202000f8074024011), (407,0x2aa071010007d03881a005a029010007c032011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1338508804ce041a01338081804ce187e01338657804ce09120133855a804ce090a013384d2804ce14d201338240804ce0fba0133825a811da02070ced0081c28440207020d0081c27640207010705f8403ae19da00eb8100803ae14ae00eb83f9803ae0fee04ae8057c33b4015f09bb0057c11e4015f07ed0057c1334015f06210057c2844015f020d0057c125c015f043f0057c124c015f043d0057c1394015f095f0057c24ec015f04950057c1244015f02190057c040c015f03fb0057c108c015f00af0075c08b401d701790075c303c01d70add0075c302c01d706d90075c080401d707dd0075c1bc401d706ed0075c23f401d709bd0075c00fc01d7002d0075c0fa401d70c050075c2a2c01d704bb0075c12e401d704bd0075c12dc01d708b90075c207c01d7046d0075c14dc01d7089d0075c134c01d700eb02b24040e19da010385088040e01ee010381008040e129e010386798040e04de010380dc821b201ef0ced007bc125c01ef043f007bc124c01ef043d007bc139401ef0c07007bc1fcc01ef01ed0436402be19da00af84dd802be08f200af83f6802be142200af8106802be13b200af84af802be127600af824a802be092600af8248802be07f600af8211802be004600af8100802be129e00af80d5802be035200af83ee802be0de200af8376802be11fa00af84de802be005a00af8458802be0d3200af83c5802be0d5600af81f4802be0d4200af8539802be180a00af82d7802be151600af8629802be097a00af845c802be0dae09a88011c33b4004702190011c1334004706210011c28440047020d0011c125c0047043f0011c124c0047043d0011c2764004704e50011c124400470c070011c1fcc004707930011c272c00470ab50011c1bd4004704890011c1214004704810011c053400470a3b06574006619da0019801e800661aca001986998006609060019824380066099a0019850880066041a0019849d80066092e0019824a8006609260019808c80066015e0019802980066003200238011803de0cbe00f784a2803de0c0e00f7827b803de095e00f78244803de030a00f7805f803de090a00f78240803de026600f780a1803de139200f783e5803de137e00f7807b8040e085e01038081805ee0406017b81f9805ee07da017b8234805ee0a2e017b8695805ee0426017b85a8805ee0336017b8562805ee00aa017b8079805ee0bea0b3a807bc1fb401ef0495007bc124401ef07d3007bc245401ef0d3d007bc17cc01ef0705007bc16bc01ef0745007bc030401ef03e1007bc156c01ef00f7055f4040e19da010380c28040e0c0e0103827b8040e0232010382418040e090e010385088040e041a010380bd8040e10a20103853d8040e03b60103830c8040e0852010380818079e17ce019a80edc33b403b70a1100edc083403b700bf00edc046403b7018500edc05ec03b7054300edc24ec03b7049500edc278c03b7014700edc01fc03b7015f00edc2d2c03b7070b00cd405ee19da017b8508805ee041a017b849d805ee026a017b809c805ee1696017b83148066a02870ced00a1c120c0287048700a1c13340287065f00a1c25140287060700a1c12bc028700bf00a1c0614028703d300a1c288c02870cf300a1c046402870a1100a1c08340287014300bdc035402f7017b00edc326c03b7085100edc0c2403b7013900edc059c18c1017b8676805ee07d2017b8303805ee09ee017b8244805ee090a017b8240805ee08fa017b823c805ee030a017b8508805ee041a017b824a805ee0922017b8287805ee0d3a017b81fa805ee0856017b8040805ee010a017b803f805ee163a017b8382805ee146e017b855f805ee001e0b54806ac33b401ab0491006ac0fdc01ab00bf006ac061401ab0607006ac13dc01ab0483006ac121c01ab03d3006ac288c01ab0119006ac284401ab020d006ac24ec01ab0495006ac069c01ab00d500bdc2cac02f7085100bdc0c2402f7019b00bdc04dc0c01014386768050e0442014380f98050e1422014381038050e0a5e014381f48050e0922014381fb8050e092a014382438050e02320143832f8050e128a014383038050e099a014382578050e030a0143805f8050e02660143827b8050e0912014382428050e09020143823e8050e08f2014381e98050e1446014386798050e0c42014384388050e041a0143824b8050e087e014382498050e087a0143849d8050e09fe014385218050e199e014381958050e17d6014383b18050e197a014381508050e062e014381848050e095a014380858050e1936014380f38050e104e0143818a8050e00f2014380a38050e0a1e014380ea8050e168a014381118050e153e0143810a8050e0862014380ed8050e0eba05328099c00fc026700110099c1ccc026700d70099c1c1410ad002386768008e03e60023808c8008e090e002382668008e1422002381068008e092e0023821f8008e09260023821e8008e09ca0023849d8008e09fe0023824a8008e04020023802e8008e00b6002386038008e0c8a002382578008e045a002382448008e0a26002383038008e090a002385368008e128a002382408008e0046013384e4804ce1096013383e5804ce15ea013384be804ce059601338217804ce1a5601338251804ce042a0133821d804ce002a013382f4804ce0406013380af8153a00470ced0011c0174004708650011c25bc004704970011c10fc004704e50011c124c0047043d0011c080400470c070011c08b4004704cd0011c12bc004701190011c088400470a110011c08340047093b0011c1254004701330011c00a40047002300a1c1e14028707e300a1c057c0cb101338676804ce07d20133824a804ce028a01338432804ce12de01338266804ce095e013383f6804ce142201338106804ce092201338325804ce01a201338215804ce085201338384804ce102a01338342804ce02e2069c8068c33b401a304910068c0fdc01a301190068c284401a3020d0068c125401a30a730068c1c4c01a307f10068c05740bc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49500edc081c03b7010300edc310403b70caf00edc122403b70ab500edc121403b70a6900edc120403b704b500edc11dc03b70a4d00edc1f2c03b707d300edc245411c901338676804ce099a01338310804ce142201338106804ce13b201338248804ce04020133856b804ce0fe6013383c9804ce137a0133855a804ce0dea0133851d832ba015f0ced0057c1334015f06210057c125c015f043f0057c124c015f043d0057c1394015f00af0099c03ac026701430099c33cc0267017b0099c04cc03b7022d00edc060c03b70add00edc09e403b70a690136405ee19da017b8436805ee134a017b8534809ba02870ced00a1c284402870c1900a1c26f4028701c103ee404ce19da01338113804ce099a) (ReplayFast.packedGroup 2 0x76e19da01db810c8076e144201db84ec8076e092a01db82488076e084601db80998076e13ba01db80d58076e035201db80ed8079e137a01e783e58079e0fa601e781928079e116201e7834c8079e07be01e78355816ba03b70ced00edc124403b703fb00edc089c03b701f300edc133403b70a1100edc083403b7))))
def a3 : List (Nat × Nat) := [(12,0x19743880fc04f01f40e201f), (17,0x1abc3880e105002000fa07903800b805a010), (87,0x6af0e203f00fa07001700b403e010), (104,0x381871010007f03e81d00e407103300b4052008), (106,0x3b519743880f804e82640fa07103080b4052011), (117,0xdda1c407001c004201f), (123,0xe7e1c407082800f0070), (129,0x71010007d03c819405a029), (153,0x1abc3880e104001f40f207001700b4042011), (161,0x1c403800b8050010), (189,0x1cfc3880f803c01c005c010), (237,0x35787101c209e04001f40f207001700b403e011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb82668002e0c42000b85088002e041a000b824b8002e087e000b82728002e0926000b82488002e0032000b80578002e02f2000b80758002e0cbe000b86798002e001600db81168036e184600db86078036e091200db82428036e090200db80a88036e128a00db84388036e10da00db83038036e0c1600db847c8036e14d200db80e18036e120200db82578036e096a00db81f48036e08ee00db84df8036e01b601e781878079e106a01e782fc8079e16e601e780aa8079e112201e785618079e00de0b62806dc33b401b700db00f3c0fa403cf0a1100f3c083403cf049500f3c124403cf003f00f3c004403cf014f00f3c30dc03cf08ad00f3c18cc03cf008300f3c01ac109901518676805460912015182428054609020151824b80546087e015182498054609ca0151811680546181e0151824380546099a0151807580546142201518106805460922015181fd805460846015180c180546095e015184a9805460dae015183fb8054614d2015180e18054612020151825a8054607d20151823b805460f920151823a8054602a201e7841a8079e18a601e7828b8079e02aa01e784488079e11ae01e785a98079e16c601e784478079e00de058880a8c33b402a30a1100a8c083402a3049300a8c10f402a304e500a8c125402a301fd00a8c311402a30c1302514002e19da000b82418002e090e000b82668002e0032000b86998002e1aca000b801e8002e015e000b80bc8002e01d6000b86798002e0cbe000b83108002e1422000b82488002e0016015184a28054610e201518436805460c0e015183058054611f2015183f98054614d2015180e18054609ee015182578054606b60151824480546090a0151824080546096a0151823b80546137e015180a88079e061e01e7841a8079e108a01e782fc8079e16e601e7828b8079e02aa01e785618079e02ae09ec80aac07cc02ab007300aac02141855015186768054607d2015182668054614220151810680546092a0151824880546007e015180088054601ae015180a880556115a0155861b805560c66015580418055600d6084c8005c33b4001704830005c121c001704cd0005c006400170d330005c35940017003d0005c02bc001701790005c03ac00170a110005c076c001709bd0005c002c02ab07cb00aac055403cf07f300f3c29a403cf01c300f3c240403cf01a700f3c0d6403cf048100f3c121403cf048900f3c31241895015586768055609060155824380556099a015580758055619e6015583f6805561422015581068055613b20155834080556156a015583fb80556151a01558257805561782015585cd805560fa6015580aa8079e02ca01e785a58079e1776019a8005c33b4001701db0005c1334001700eb0005c33cc001700af0005c276400170a110005c12540017003f0005c079c00170a690005c070c001709010005c0d640017083f0005c1204001700d70005c2ffc001704850005c002c040709a302444079e19da01e782668079e13b201e783fb8079e095e01e785cd8079e02b208ac80edc33b403b7042300edc133403b700eb00edc33cc03b700af00edc284403b7020d00edc276403b7049500edc124403b703e900edc1a8403b7010300edc29cc03b70c3f00edc32bc03b7081500edc122403b70ab500edc2f8c03b70cc100edc121403b707f300edc29a403b7083500edc120403b704b5023b405e619da01798266805e60c4201798508805e6041a01798272805e612760179824b805e6092a017980f3805e603b601798116805e618160179836c805e602f2020384de8080e0f96020383e98080e16160203801f8080e16120203804182d2202f30ced00bcc125c02f3043f00bcc124c02f304e500bcc08b402f30c0f00bcc080402f306d900bcc302c02f304cd00bcc188402f301e700bcc05e4040704910101c0fec040709bb0101c11e4040707ed0101c28440407020d0101c1254040703e90101c080c042307cb0108c1b84042304770108c00b4042300050108c32fc042302570108c29a4042303130108c12d4042302ff0108c0c34042304810108c1f1c0423096f0108c1214042309b10108c1224042304f70108c1454042302230108c19ec0423021b0108c041c04230ac10108c2bdc042305510108c0c2c042302110133c01cc1839025786768095e07d2025783f68095e1422025781068095e0922025780168095e197e025781fd8095e092e0257821f8095e0926025782728095e181e025781008095e0846025786298095e000a025781038095e03e6025782668095e0c420257824a8095e156a025783fb8095e0dea025782978095e10d2025783198095e0a2e025781118095e09f20257810d8095e020e025786758095e0ffe0257810b8327204470ced0111c0fa4044707ed0111c28440447020d0111c1254044701470111c1a7c0447066f0111c02040447008705b04080e19da020381f48080e092e0203821f8080e0926020382728080e045a020386078080e0402020382118080e13760203823c8080e099a020385088080e041a020382488080e00220203861e8080e0fa60203823b8080e04060223827b8088e0912022382428088e09020223825a8088e03720223855a8088e1062022380a78088e0c66022380a98088e186e0a1a8101c33b4040704230101c30f4040700110101c0fa4040704970101c10fc040704930101c13940407022d0101c303c040702010101c28440407020d0101c1244040707f70101c29a4040702d10101c1f440407096f0101c053c040705150101c054c04070c37050d4053e19da014f80088053e092e014f821f8053e0926014f82728053e045a014f86078053e0402014f83f68053e1422014f81068053e092a014f82488053e0e42014f80418053e010a014f838c8053e1546014f80a7819ba03cf0ced00f3c284403cf049500f3c124403cf00f700f3c080403cf01ab00f3c06a403cf0cf300f3c21b403cf0a6900f3c070c03cf030f00f3c0b4c03cf035b00f3c0fe403cf002d00f3c001411c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9d9006dc108c01b70511006dc02bc01b70a11006dc083401b70495006dc086401b70cf5006dc31ac01b7067b006dc202c01b70011006dc0bd401b709350179402be19da00af8110802be142200af8106802be127600af824a802be092200af800c802be07ee00af81f4802be035a00af83f2802be036e00af8129802be04b600af8377802be045e00af812e802be0f8a00af84b7802be08f200af84d0802be19e600af84c5802be03da00af812c802be11ea00af823e802be045a00af812f802be090200af8242802be091200af827b802be19ae00af83b8802be18ba00af807881d8a00330ced000cc140400330327000cc06dc04a9000b86768002e007a000b86b28002e1a66000b82418002e090e) (ReplayFast.packedGroup 2 0xa8c33b402a301f300a8c080402a3006500a8c03ac02a3093500a8c0a9c02a30ad50179403ae19da00eb8508803ae0a5e00eb8154803ae1a7e02f4806dc33b401b70221006dc089c01b707cd006dc06b401b709c9006dc120401b70485006dc122401b707b3006dc060401b70c7b006dc124401b7))))
def a4 : List (Nat × Nat) := [(5,0xcba1c407e02780fa01f), (12,0x16209e01700a003c010), (87,0xe202780fa07101700b403c010), (109,0x1c407082780fa07903880b805a01e), (117,0x7101e00c905702b013c0900170078038018), (167,0xaa81c404081f40d802d012007c03a011), (168,0x1c407803341920ac04f018405c0280108078038011), (170,0x2fc155038811f05602a0022004), (237,0x35787101f80e004001f40f207001700b405201f), (273,0xaa81c403e81b00d602d014808003e019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb83c98036e135600db867a8036e15ba00db81008036e048200db847e8036e049e00db84f88036e005a00db85458036e0ce200db829d8036e00de05508057c33b4015f01090057c1334015f09d90057c1244015f0a3b0057c1a5c015f06870057c109c0c71000b86768002e007a000b86b28002e1a66000b85088002e001600af80578036e137600db823c8036e01aa00db806d805e601d6017984d0805e619e6017986808118a01d70ced0075c0d0c01d70a69019a4036e19da00db86998036e1aca00db801e8036e001600db80578036e090600db82438036e142200db806d803ae01d6017980c1805e60662017980dc80cf201d70ced0075c120c01d704870075c359401d7003d0075c002c01d70d330075c02bc01d700db0075c108c01d702270075c284401d704510075c1f3401d704770075c083401d709d90075c125401d704910075c1a8401d701030075c29cc01d70c3f0075c229c01d704890075c29a401d704850075c1204096900db86768036e084600db84dd8036e08f200db85088036e01aa00db83778036e08a200db82728036e092e00db806d803ae045a00eb8605803ae0db200eb8374803ae187a06e2806dc33b401b70219006dc108c01b709bb006dc11e401b70a11006dc035401b706ef006dc114401b7020d006dc276401b70495006dc124401b70133006dc1a8401b70103006dc29cc01b709dd006dc229c01b701ab006dc06a401b70a69006dc0aa401b70c3d017a4035619da00d580db80356038a03328057c120c015f04870057c02bc01ab00db006ac03ac01ab0179006ac33b401ab00d500e4c08b40393018500e4c2684067d01798676805e60f9a017984e4805e6090201798242805e609120179827b805e60c8a01798289805e610d6017984d0805e619e601798031805e600ca017980a8805e602da01798154805e6126a02a680b6c33b402db0a1100b6c073402db049300b6c124402db0af500b6c10bc02db01e700b6c34ac02db092d00b6c2bfc02db01c9047d4054619da0151817a80546126a02f2806ac33b401ab0119006ac120c01ab0487006ac284401ab020d006ac24ec01ab0495006ac124401ab03f7006ac0fa401ab0151006ac197c01ab0cf3006ac251401ab033f006ac0d1401ab0323006ac181c01ab00bf006ac13dc01ab0489006ac121401ab0481006ac11f401ab0479006ac2acc01ab07c3006ac1d8c01ab08ef006ac13cc01ab0309006ac035402db0c9b00b6c01e402db014700b6c143c02db069d00b6c2d1402db03f500b6c020402db057104f54054619da015182488054607ee015181038054603e6015181108054609060151824380546142201518106805461276015181008054602a2016d80b6805e6017e01798032805e602f20203806a8080e1316020380f38080e0562020383748080e0dd60203823c8080e0ec60203823e8080e0902020382428080e0912020384ca8324203cf0ced00f3c125c03cf043f00f3c124c03cf043d00f3c124403cf0af500f3c10bc03cf0d2b00f3c24b403cf046900f3c072403cf095700f3c14a403cf044702bd40356093200d5806a80ab202f30ced00bcc124402f303f700bcc088402f30a1100bcc083402f3093b00bcc263402f302f900bcc1f5402f3047900bcc262c02f3076300bcc11f402f302fd00bcc120402f3048500bcc122402f309950648405b619da016d80a8805b6092e016d821f805b609ca016d8249805b6087a016d8100805b6180e016d81f4805b61442016d808c805b6099a016d8508805b6041a016d849d805b6092a016d8248805b6095e016d8432805b60fae016d819f805b608c2016d817b805b612de016d83b8805b6015a016d80a2805b619ae016d810a805b60c7a016d8165805b60556016d8004805b60c96016d8068805b60856016d8214805b60c6a016d826e805b600f2016d8344805b60d5a016d8206823ca02a30ced00a8c125c02a3043f00a8c139402a3049300a8c10f402a3020100a8c301c02a303e900a8c288402a3011900a8c088402a304cd00a8c284402a3020d00a8c125402a3049100a8c018c02a3072100a8c12bc02a3086500a8c1f5c02a3046100a8c05c402a3013900a8c057c02a3096f00a8c1dc402a3063d00a8c1c3402a3065900a8c033c11e500eb8676803ae015e00eb808c803ae044200eb83e6803ae142200eb8106803ae09ca00eb824b803ae02a200eb81f4803ae01d6016d8116805b61342016d8605805b60db2016d8156805b605f2016d859e805b6010e072080a8c33b402a3021900a8c272402a3010f00a8c120402a3080d00a8c1224090900eb8676803ae023200eb8266803ae0c4200eb8508803ae041a00eb81f4803ae01d60151832f8054619e6015184388054613560151867a80546055a0151817c80546167a0151804381c8201d70ced0075c0fa401d702190075c046401d704cd0075c284401d7020d0075c125c01d7043f0075c124c01d7043d0075c139401d704950075c124401d702010075c301c01d704610075c07b401d700ad0075c051401d7086b0075c126401d705130075c03ac02a302f900a8c261c02a302ad00a8c002402a3016d00a8c27bc02a30c9b00a8c041402a3007900a8c143c02a3068900a8c1a1c02a306ad00a8c10ac02a3040f00a8c208c0b5d00eb8676803ae092a00eb80a2803ae092200eb8056803ae07d200eb81fb803ae144200eb808c803ae142200eb8106803ae12be00eb8430803ae0e4200eb8463803ae085200eb80b8803ae02be00eb83bb803ae159600eb82f4803ae019e08f2806dc33b401b700af006dc07cc01b70119006dc088401b707cd006dc284401b7020d006dc276401b70495006dc124401b70181006dc108c01b701ad006dc144401b709c9006dc120401b70485006dc122401b70c7b006dc2e4c01b705d3006dc036c01d706450075c318c01d7067b0075c31a401d7080b0075c2c1c01d700110075c173c01d701510075c350c01d700eb00bcc24d402f305d700bcc0a9c02f302f300bcc1f6c15a9) (ReplayFast.packedGroup 3 0xa1100bcc083402f309d900bcc125402f3049100bcc00fc02f3001100bcc05e402fb03f500bec109402fb08bd00bec299c02fb007900bec01c4140101798676805e60212017981f4805e6142201798106805e613b201798249805e6092201798288805e616fa01798443805e6010e0720806dc124401b703fb006dc123401b70607006dc13dc01b70489006dc121401b70481006dc23e401b704cd006dc188401b7014d006dc042401b700db00bcc05f4015d00db86768036e07d200db82468036e0c0e00db827b8036e091200db82428036e090200db823e8036e08f200db84ae8036e142200db81068036e092e00db821f8036e092600db821e8036e09ca00db824a8036e092200db82398036e0fd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf827b802be091200af8242802be090200af823e802be08f200af847c802be099a00af8310802be12ba00af8508802be041a00af81f4802be021200af8057805f608e6017d83c9805f619ea017d8100805f602f2017d86aa805f61712017d8002805f60aa2017d8037805f600e6017d8665805f6116e017d846b817ba02f30ced00bcc089c02f3) (ReplayFast.packedGroup 0 0x2be19da00af8248802be07f600af8246802be0c0e))))
def a5 : List (Nat × Nat) := [(5,0x65d0e203f013c07d), (87,0x35787101f80e104001f00f207101680a403e011), (106,0x16209e04881c005c01e), (109,0x1abc3880fc07081f00f207101700b403e010), (117,0x7101f009e03c01c005c01e), (168,0x71013c09c01700a003c01c), (182,0x38810107c82b013a099), (188,0x6af0e203f010007c03c81c405a029010007c03a011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9805c80326082200c9820980326155a00c9804180326010a00c980b88032614ce00c9838c80326080e0bf8805cc33b401730493005cc10f401730d21005cc0774017303e9005cc0f4401730487005cc133401730a11005cc083401730491005cc330c01730687005cc1294017304ad005cc085c017301d7005cc18c40173044b005cc129c01730215005cc30dc0b45005d867680176092e005d821f801760926005d821e8017609ca005d81008017600ba00b98603802e603da04ae805ac33b4016b000b005ac120c016b0487005ac1334016b0621005ac2574016b0d65005ac00f4016b00af005ac126c016b098b005ac11cc016b068f005ac1234016b0607005ac13dc016b0489005ac1214016b0481005ac23e4016b048b005ac2844016b020d005ac24ec016b0497005ac124c016b0491005ac0534016b0271005ac1944016b09f1005ac0fdc016b03e9005ac11d4016b00c9005ac12bc016b0a57005ac039c016b0687005ac1044016b0413005ac045c016b0105005ac1d8c016b00b1005ac02e4016b00b500bcc12b402f3049f00bcc18c402f304a900bcc06c402f300f300bcc043402f30c1b00bcc05a402f3067100bcc179402f3006f00bcc01cc02f305e302da405a619da016983f6805a6142201698106805a612760169824a805a6092201698021805a600ee016982bb805a6010a05548079c33b401e7021b0079c039c01e70a570079c0fa401e704910079c0fdc01e707ed0079c284401e7020d0079c2ca401e70bb50079c037c01e7059f0079c01cc01e7016f05634037e19da00df82728037e092200df81028037e00d200df82738260a01930ced0064c00f401930d650064c002c0193048d0064c181c019304f70064c1224019304850064c12040193014d0064c0fa4019304910064c0fdc0193068f0064c27c4019304830064c121c019304cd0064c18840193095d0064c262c019304730064c11f4019304790064c28440193020d0064c13940193095f0064c24ec019304970064c125401930c170064c1b6c0193024f0064c0904019308fd0064c20440193002d0064c2a2c019306710064c14ec019300510064c015c019301690064c12e40193088d0064c101417f100af8676802be0fda00af8246802be0c0e00af827b802be091200af8242802be090200af8241802be090e00af8304802be0c1600af8266802be142200af8106802be13b200af824a802be092200af81fd802be015e00c982578032614ae00c980c38032602fa00c9805f8032601be00c984e480326137e00c983e480326177a00c985d780326177e00c982788032609e600c980cd80326152600c98064803ce158a00f38382803ce01e6044e806fc33b401bf00bf006fc061c01bf0a57006fc124401bf03fb006fc1fb401bf048d006fc181c01bf04f7006fc122401bf0485006fc120401bf047d006fc11e401bf0a11006fc083401bf09d9006fc125401bf03e9006fc042401bf0141006fc05e401bf0bc3006fc282c01bf03ff006fc037c0393004500e4c036c039302c700e4c030c0393021300e4c21540393006b00e4c32fc0393008700e4c07dc03930bb900e4c28dc0393092d05c4405f619da017d8266805f6091a017d8303805f6015e017d8257805f6030e017d852b805f60922017d81fd805f60fda017d827b805f60912017d8242805f60902017d8508805f6041a017d84ec805f6092a017d80a6805f607d2017d8084805f60282017d85e1805f61416017d81ff805f6008a017d806d805f60186017d842a805f60a16017d865f805f600e2017d8109805f603ee017d8557805f6021a017d8496805f60482017d80db80b52021b0ced0086c093c021b01b701884036e19da00db80c38036e14ae00db82488036e07f600db83f68036e142200db81068036e13b200db824a8036e092600db82ba8036e0d7e00db804c8036e00e605f08061c33b401870a110061c0834018704950061c18640187067f0344402be19da00af8246802be0c0e00af827b802be091200af8242802be090200af824b802be087e00af8272802be092600af806d802be015e00c381168030e021a00c386078030e181600c3836c8030e040200c38061805f61392017d84df805f6161607ca8061c33b4018704910061c0fec018707ed0061c1234018706070061c13dc018704890061c1214018704810061c11f4018704790061c28440187020d0061c1254018703e90061c05f4018702a30061c13cc01870b890061c00b4018700050061c32fc018705510061c221c0187006f0061c01cc018700870061c2994018709670061c16c4018708d70061c030c0f9d017d8248805f607f6017d8303805f609ee017d8244805f6090a017d8240805f608fa017d823c805f6092a017d80be80726146e01c9801680726000a08e480bec33b402fb03e900bec124402fb03fb00bec1fb402fb0a1100bec083402fb049500bec124c02fb013f00bec221c02fb072100bec020c02fb008500bec021c02fb0aa300bec2ba402fb055700bec0254135d016b8676805ae092a016b801f805ae07d2016b83f6805ae1422016b8106805ae00f2016b8344805ae14b2016b820f805ae0a2e0a2e809fc33b4027f0495009fc00fc027f03e9009fc1244027f03fb009fc2844027f020d009fc01ac027f013f00b5c168c02d7096100b5c2cbc02d70071032b402be19da00af806d802be092200af81fd802be0fda00af8110802be091a00af8303802be09ee00af8244802be090a00af8240802be099a00af8310802be12ba00af8508802be041a00af84ec802be015e016b84e4805ae021e016b84df805ae02d6017d83e5805f619ea017d85fb805f608e6017d8589805f61a52017d809e805f60c72017d82ba805f60d06061880b5c33b402d7048d00b5c26fc02d7049100b5c0fec02d707ed00b5c133402d7062100b5c257402d70a1100b5c083402d7049500b5c00fc02d7001100b5c2c2c02d709ab00b5c11cc02d7013d00b5c30bc02d70d5700b5c2b8c02d7016b00bec195c0e59) (ReplayFast.packedGroup 3 0x487005cc1234017304cd005cc18840173095d005cc262c01730473005cc181c0173005d005cc0324017304e5005cc125c01730c17005cc1b6c017300b901514032619da00c981f480326092200c981fb803260c0e00c9850880326041a00c98002803260192017982f2805e600e6017980b7805e614ca0bf88064c33b4019303e90064c12440193002d0064c2bf4019308f90064c181c019304cd0064c28440193020d0064c1254019306870064c1864019306390064c1a74019300810599402e619da00b98241802e6090e00b98266802e60c0e00b9802e802e609ee00b98244802e607a600b98511802e611f200b98508802e6041a00b9849d802e6092a00b98248802e6002200b983a1802e6093e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb98240802e608fa00b9823c802e60c1200b9847c802e6142200b98106802e6127600b98248802e6040e00b981fb802e607d200b98297802e6019200b9805c805e6095e01798073805e6017e01798343805e6022e01798082805e60ec6017983fd805e616560179851b805e6105201798008805e60946017984be81b9201730ced005cc120c0173) (ReplayFast.packedGroup 1 0xb98676802e6090600b98243802e6099a00b98246802e60c0e00b9802e802e60c4200b984ae802e6131600b98239802e60d1e00b98110802e609ee00b98244802e6090a))))
def a6 : List (Nat × Nat) := [(46,0x1c08dda1c407c808403e011), (87,0x65d0e203f00f807903880b805a01f), (90,0x32e87101f809e04001c403e010), (92,0x32e87101f80f905602000f807101680a403e011), (97,0x3b51abc38807103301900ac05401f00b404801a), (100,0x3b51abc38808003f81c405a029010007c032011), (109,0xe201e40e2065030816c05201f), (111,0x5540e2039019e0af05500a404e00a), (121,0x76a2d395503880cf05782a810007f03601a00ca06101680a403e01d), (134,0x3f016209c03e00b8038010), (159,0x2aa07100f2071034019c05a029010007c03a011), (180,0x1c4036017805a024010007c03200b), (181,0x155038807103580b405202000f807402200b)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5819c802d613b200b5849d802d6021200b5851d802d6165600b5805a8072603b2033a805cc33b40173003d005cc01740173000b005cc123401730607005cc13dc01730489005cc121401730481005cc11f401730479005cc284401730d65005cc0cdc017301b7005cc1bbc01730011005cc07f4017300af005cc1f34017309c9005cc0fa401730491005cc0fdc01730483005cc121c0173060b005cc083401730495005cc0abc01730b3d005cc001401730a8b005cc190c01730071005cc021c0173074b048e402d619da00b58084802d6044e00b581f4802d6091a00b5847c802d6099a00b58310802d612ba00b58508802d6041a00b584ec802d6092a00b58248802d6135600b580d5802d603be00b58239802d6015a00b583bb802d60d0e00b5809e802d6042e00b5862b802d60a3a00b58500802d6042a0c368057c33b4015f005d0057c002c015f048d0057c181c015f04f70057c1224015f04850057c1204015f047d0057c11e4015f0a110057c3594015f03370057c06dc015f06ef0057c1244015f07cd0057c2724015f03f70057c20f4015f04830057c121c015f03d30057c288c015f003d0057c34cc015f04cd0057c1884015f095d0057c0834015f04970057c10fc015f04930057c10f4015f09d90057c1394015f093b0057c0804015f0c070057c08b4015f00af005ac0bec016b00b5005cc0d040173002b005cc019401730763005cc0abc0173016d005cc126c01730cb7005cc04240173089b005cc2eb401730b2b005cc221c0173041b005cc2b24033500b58676802d600ba00b58005802d6015e00b5817d802d6092e00b5821f802d609ca00b58249802d6087a00b58100802d6180e00b58116802d6091a00b58303802d609ee00b58244802d6090a00b58240802d608fa00b5823c802d6142200b586b2802d6066e00b580db802d60dde00b583e6802d6139200b58241802d6090e00b5847c802d6007a00b58266802d60c4200b584ae802d613b200b5849d802d6092200b580f6802d6137200b583f5802d6130e00b5824d802d6165600b58157802d6147600b5809e802d6067600b582ca802d60d0e00b58290802d603c200b5819c802d6042e00b58109802d603b2051c8057c33b4015f04970057c10fc015f04e50057c124c015f043d0057c0804015f0c070057c08b4015f005d0057c002c015f048d0057c181c015f04f70057c1224015f04850057c1204015f047d0057c11e4015f0a110057c3594015f03370057c06dc015f06ef0057c00f4015f07cd0057c2724015f03e90057c120c015f04870057c1334015f06210057c2574015f020d0057c2764015f093b0057c1254015f04910057c07f4015f00630057c0044015f08110057c12bc015f045f0057c07b4015f09b90057c02b4015f049b0057c28ec015f013d0057c1ddc015f0c570057c1484015f0a010057c1864015f02130057c021c015f0cfb0057c02940aa5005d8676801760016005d8246801760c0e005d827b801760912005d8242801760902005d824180176090e005d830580176007a005d86b2801761a66005d8266801760c42005d84ae80176092e005d821f8017609ca005d824980176015e005d824d801760d1e005d84c58017608e6005d802e802d6045a00b580bf802d6181e00b58257802d6040200b580d5802d6035200b5805a802e6017201c984e480726137e01c983e48356201730ced005cc1a3c01730221005cc120c01730487005cc182c01730607005cc13dc01730489005cc121401730481005cc11f401730479005cc1f1c017308f9005cc133401730a11005cc083401730495005cc124401730207005cc0fdc017303e9005cc14bc017300b900e4c13bc03930b8900e4c00b40393000500e4c2bf40393088700e4c05f40393081d00e4c15440393006f00e4c01cc03930a6500e4c22dc03930639055f405f619da017d8248805f6005a017d81f4805f607ee017d83f6805f61422017d8106805f61276017d824a805f600f2017d80a5805f60d3a017d83c8805f60cde017d804382d8a01730ced005cc1244017303f7005cc181c017304f7005cc122401730485005cc12040173047d005cc11e401730483005cc121c01730493005cc10f401730495005cc004401730743005cc127c01730d21005cc02e402fb0a3700bec00b402fb00050472402e619da00b98243802e6002200b980bc802e6092200b981fb802e60fda00b9847c802e607a200b98303802e609ee00b981e9802e6144600b98266802e6142200b98106802e6127600b9824a802e6092600b9805c805f6094a017d8208805f60826017d8556805f60106017d8043805f615d2017d8551805f61226017d804a826ba02f30ced00bcc0fa402f303d300bcc288c02f30a1100bcc083402f3093b00bcc125402f3049100bcc01cc02f3008500bcc168c02f3069d0556402e619da00b9824a802e6007e00b981f4802e6092200b981fb802e6142200b98106802e6092600b98582802e615c600b98256802e60c6200b98253802e601fa00b98035802e60b4600b98597802e600e20656805ac33b4016b07ed005ac1234016b0607005ac13dc016b0489005ac1214016b0481005ac11f4016b0479005ac2844016b020d005ac1254016b0491005ac0534016b09f1005ac0904016b08fd005ac093c016b03f7005ac0fa4016b002d005ac2a2c016b0671005ac14ec016b0051005ac015c016b006f005ac0204016b092b005ac1c8c1761005d8676801760016005d824180176090e005d8266801760c42005d84ae801761aca005d801e80176015e005d824d801761316005d823980176091a005d83038017609ee005d824480176090a005d8240801760c16005d8699801761422005d810680176092a005d824880176016a005d802e802e60172017984e4805e6137e017983e4805e61ab201798257805e6017e017985d9805e60f96017980b6805e60fa6017985e8805e612860179840d805e616020179802b805e615e60179803b82dd202db0ced00b6c05b40bcd) (ReplayFast.packedGroup 3 0xb9836c802e6182e00b984c3802e6137200b98116802e60fd600b9824d802e6055e00b98595802e6027a00b9851d802e60e7600b9819d802e60a4200b98343802e6067200b980f0802e603b200b98109802e6042e051c805ac33b4016b000b005ac120c016b0487005ac1334016b0621005ac2574016b00b9005ac02d4039306db024d402d619da00b5805c802d612c600b58116802d6001600b58241802d6090e00b58266802d60c4200b584ae802d6135600b58239802d600ba00b5801e802d6091a00b58303802d609ee00b58244802d6090a00b58240802d608fa00b5823c802d6142200b586b2802d6066e00b580db802d60dde00b58248802d6015e00b583e6802d6139200b58008802d60e86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb58005802d6091a00b58303802d609ee00b58244802d6090a00b58240802d608fa00b5823c802d6142200b586b2802d6066e00b580db802d60dde00b583e6802d6139200b58241802d6090e00b5847c802d6007a00b58266802d60c4200b584ae802d6041a00b584ec802d609ca00b5849d802d6092e00b58248802d6016a00b9817d802e60352) (ReplayFast.packedGroup 0 0x2d619da00b58057802d600ba))))
def a7 : List (Nat × Nat) := [(46,0xcba1c407e02780e201f), (87,0xcba1c407e02780e2021), (90,0xcba1c407e038413c071), (182,0x1c407c82b013a099), (188,0x3b51abc38811f03880b405200c), (190,0x2aa07100fe07103601ac05a029010007c032011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b83838056e0a56015b80e68351201bb0ced006ec075401bb0497006ec10fc01bb082b006ec209401bb01af006ec074401bb0581006ec25ac01bb0c9300e94015619da005582488015607ee0055800e8015600ce0055850880156041a0055802d801560eaa005583f68015617ae0055864b8015600aa078e8009c016c0027001d0009c29d4002700dd00094017619da005d823b801760922005d8033801761322005d83ee8017600b6005d81fb80176003a005d850880176041a005d83aa801760062005d80dd8017600ee005d8679801760cbe005d810c801761356005d80d58017600ba015b85548056e13ba015b80008056e19ba03ac8018c33b400630a110018c0834006300730018c0244141d000186768000604320001802d800060356000184ee800060922000181fb80006003a0001803380006142200018106800060eaa0001824a80006007e000183f68000609260001838f800060b82000180ef800060e0e0001831d8000608e200018571800060002003184da800c60062015b80478056e11fe015b809781ea201eb0ced007ac284401eb020d007ac056c01eb016105074004e19da0013802d8004e03fa001382498004e087a001382728004e092a001384338004e1826001381d38004e186a00138009803d6009e00f58038803d6011a0b6c806ec33b401bb0495006ec00fc01bb07ed006ec276401bb0493006ec124401bb0181006ec2bec01bb0b1b006ec29d401bb0099006ec056c0a81005d86768017600ee005d823b801760fba005d802d801760432005d802e80376035609dc803bc11dc00ef07dd003bc293400ef0c3303e94017619da005d82118017608ee005d83ee8017600b6005d867980176092a005d801f8017603fa005d800e801760922005d80338017607ee005d83f6801761422005d81068017613b2005d824b801760926005d80c0801760212005d8288801760d92005d858d801760f3e005d82c2801760132005d84f98017619d2005d82a0801761a2e005d835f80176014a005d804e8017602b6005d838a801761356005d837d8017615060602801ec33b4007b000b001ec11fc007b047b001ec11dc007b07cd001ec172c007b0991001ec1f74007b005b001ec33cc007b065f001ec2844007b01bf001ec1934007b0931001ec1334007b0621001ec00f400bb086d002ec251400bb0871002ec181c00bb09bf002ec343400bb0cf1002ec2c2c00bb01ab0257400f619da003d8266800f60016003d823f800f608f6003d823b800f60f9a003d82e5800f61322003d83ee800f600b6003d8508800f6037e003d8326800f61262003d801e801761a0e005d83fb80176095e005d868a829d2007b0ced001ec002c007b047f001ec11ec007b0477001ec1f34007b05cb001ec2644007b07dd001ec016c007b0a11001ec06fc007b064d001ec24c4007b0219001ec348c007b0a8d001ec2774007b01ab05854002e19da000b85088002e041a000b824a8002e0926000b82488002e0906000b82438002e099a000b83108002e12ba000b86b28002e007a000b800580176091a005d83038017609ee005d824480176090a005d82408017600ba0077836e801de134a007783f9801de14d2007780e1801de038e00778480801de04020077836f801de066e0077825a801de04e2007781fb801de07d20077823b801de1a3a00778257801de016a0077824d801de131600778239801de19aa007780fc801de106a00778057801de00ee00dd832080376018a00dd804a80376012e00dd86178227a018b0ced0062c2844018b020d0062c1244018b0ba10062c311c0b2d00b58676802d608ee00b58100802d60c1600b58508802d6041a00b5824a802d6092200b5805a803160f9600c580d38031617ca00c585b98031600de00c5804083082016b0ced005ac1fb4016b03e9005ac1244016b03f7005ac181c016b0a11005ac0834016b0495005ac02bc016b0077005ac01e4016b0641005ac02d4018b06190062c041c018b05510062c01cc174500b58676802d60fda00b581f4802d6142200b58106802d6092200b58035802d6143600b585d082e8a015f0ced0057c0044015f04950057c00fc015f07ed0057c2844015f020d0057c24ec015f05530057c22fc015f008304094017619da005d800580176091a005d83038017609ee005d824480176090a005d82408017608fa005d823c801760906005d82438017611f2005d801e801761aca005d869980176099a005d83108017612ba005d8508801761276005d82488017600ba00af83e6802be066e00af841e802be139200af80db802be07ee00af81f4802be0dde00af8057802d6016a00c581a080316017e00c580698031605f600c580e480316093600c584c58031602da00c5823980316055e00c580bf803160ec600c583438031601ba00c5831b803160eb600c58062803d6142e00f5807a8156203930ced00e4c01740393000b00e4c120c0393048700e4c00f40393083d00e4c35940393048d00e4c181c039304f700e4c12240393048500e4c1204039307cd00e4c27240393047d00e4c11e403930a1100e4c0cdc039301b700e4c1bbc039300af00e4c02d40393034100e4c034c039302fb00e4c02fc039303e900e4c1244039303f700e4c0834039309d900e4c24ec0393022700e4c04240393018700e4c1ff403930b2b00e4c1d8c039302af00e4c32dc0393019b00e4c226c0393045d00e4c2b240393041b04434034e19da00d3805f8034e07d200d382488034e07ee00d382468034e0c0e00d382668034e0c4200d384ae8034e142200d381068034e127600d380088034e179a00d3805c8034e093600d384c58034e08e600d380bf8034e0ec600d383bb8034e0fc600d385d38034e110e00d3806980726186e05a2805cc33b401730011005cc02fc017303e9005cc123401730607005cc28440173020d005cc27640173093b005cc125401730491005cc089c01730109005cc050401730187005cc2eac017307fb005cc264c01730111005cc01c41401) (ReplayFast.packedGroup 3 0xe584838039601ca015b802c8056e011e015b84598056e0d6a015b81f882d8a01cb0ced0072c016c01cb001d0072c284401cb020d0072c125401cb04910072c283c01cb08f70072c023401cb05a103bc4037619da00dd850880376036600dd80df80376132200dd83ee80376092200dd80338037600b600dd81fb80376003a00dd8106803760eaa00dd807a80376002600dd801880376090e00dd8679803760cbe00dd80fe80376092600dd821e8037609ca00dd866e803760e3e00dd82e6803760b8200dd8608803760c7600dd80c280376017e00dd86848037601ae00dd83598037608b200dd810980376042e00dd8072803760b8e00dd80ea8037600aa00dd85548037601ba015b80c48056e039e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1385088004e0c9a001382e58004e1322001383ee8004e003a001382488004e1262001380338004e07ee001380dd8004e037e001380d98004e0fda001381068004e092a0013801f8004e00b60013832f8004e19e6001383aa8004e007a001382438004e00ee0013807a8004e00620013802e8004e002600dd84a28037601ba00e581dc8039610de) (ReplayFast.packedGroup 0 0x1386768004e00160013823f8004e08f60013823b8004e0f9a))))
def a8 : List (Nat × Nat) := [(0,0x6862aa07102500e106682b413202f014807c03a011), (5,0x32e87101f809e), (9,0x3880fc04f01f405801d), (24,0x5d00e204a405e026010007c022004), (42,0x2aa07100a002f014807c03a011), (59,0x2fc071015009804800bc03e01d), (87,0x3811abcaa81c403080b4054024010007c03a011), (90,0x1da8d5e5f82aa07101500a104f02400f206101680a403e011), (92,0x1abc3880fc03e01e40e206101680a403a011), (98,0xba01c401680a404c02000f8074022008), (105,0x35795503880fc03e01c40c202d014808003a011), (122,0x5d00e205f405e026010007c022004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9490060c18bc0183059b0060c1e6c018306030060c0384018300c102ad403de19da00f78105803de040e00f78104803de092e00f7821f803de092600f7821e803de09ca00f78100803de180e00f783f9803de100200f78116803de0d1e00f68029c33b400a704910029c019c00a704950029c01d400a703e90029c1f3400a707ed0029c284400a7020d0029c139400a704970029c06a400a706d90029c305c00a70cf50029c261c00a707f30029c08b400a700e50029c1f4c00a709150029c016400a704230029c2c9400a706bb0029c014c02270a730089c197c022706f503ce4016619da0059824a8016600ea005982488016607ee0059850880166041a00598436801660792005980a2801660d16005983da801660f3a005983d380166012607ae8029c33b400a704910029c019c00a700e50029c125400a700750029c0fa400a703f70029c284400a7020d0029c276400a7095f0029c24ec00a704230029c2c9400a706bb0029c29cc00a7079d0029c1bd400a70a130029c21fc00a70a830029c00dc097d00338676800ce002600338005800ce08fe0033823d800ce08ee003383e6800ce0066005384fe8014e10ee09cc8019c33b40067000b0019c11fc0067047b0019c11dc006707cd0019c12540067003f0019c004c006707ed0019c28440067020d0019c124c006704910019c0fdc006703e90019c014c006701890019c170c006701b90019c06dc006707dd0019c016c006700110019c33cc0067065d0019c00cc00b30113002cc126400b303b9002cc21bc00b30907002cc035c00b308ad002cc1de400b30c37002cc016402370083008dc17b40237009504264044e19da011380088044e00b6011381f48044e0922011381fb8044e1422011381068044e17c6011384338044e10e6011380c78044e029e011380898046e0236015380a9806be12a201af82ef806be186e01af80358155a031f0ced00c7c108c031f03e900c7c2844031f020d00c7c1254031f049100c7c1aec031f010300c7c29cc0bbd00338676800ce07d200338248800ce07ee0033802d800ce0cba00338679800ce00220033824a800ce007e003383f6800ce142200338106800ce0232003380d6800ce0e420033824c800ce010600338042800ce0c0e00338456800ce15d20033838c800ce095e0033851c800ce0a2e00338067800ce1256003380198178203130ced00c4c014c0313001300c4c0fa40313049100c4c0fdc0313000b00c4c11fc0313047b00c4c11dc031307cd00c4c1fb403130a1100c4c0834031309d900c4c125c0313049500c4c082c0313007500c4c21dc031307dd00c4c0714031306d500c4c1a3c0313022d00c4c14c40313022b00c4c03dc0313065d00c4c313c0313094d00c4c2a64031300d700c4c056c0313086f00c4c25c40313042300c4c040c0313087b00c4c32bc031306b902f04056e092a015b808c8056e0b32015b80418056e02be0a70807bc33b401ef03e9007bc284401ef020d007bc125401ef0491007bc33e401ef0a57007bc0ee401ef0873007bc108c01ef06bb007bc040c01ef0a7302ef4014e19da005382488014e07ee005381038014e0026005380058014e08fe0053823d8014e08ee005383e68014e14220053824a8014e04320053807b8014e02b6005382e18014e036e005383ee8014e00a6018984ee80626035601898526806260fa60189848a8239200a70ced0029c004c00a7000b0029c11fc00a7047b0029c11dc00a70a110029c1f3400a700f70029c056c00a705c30029c06dc00a707dd0029c004400a7020d0029c125400a70c450029c33cc00a7065f0029c0fa400a7003f0029c082400a7093b0029c124400a701190029c06b400a7005300c4c1d0c0313072100c4c121c031305cd00c4c17040313008300c4c0214031301d900c4c2c2403130ae900c4c1c64031307d300c4c0854031309ab00c4c06ac031301df00c4c2aa40313051d00c4c085c157d015b86768056e19e6015b832f8056e0fda015b823d8056e08ee015b85088056e0922015b86278056e10ee015b80338056e1572015b83ee8056e0332015b80e28056e0f26015b807281bd201ef0ced007bc125401ef003f007bc1fb401ef047f007bc11ec01ef0477007bc284401ef020d007bc125c01ef043f007bc124c01ef043d007bc139401ef093b007bc124401ef0201007bc293c01ef0c07007bc1fcc01ef0793007bc06dc01ef068f007bc2b3401ef022d007bc170c01ef00e5007bc056c01ef00f700c4c0f240313014500c4c1db4031307b500c4c1cfc0f39015b86768056e07d2015b81048056e1422015b81068056e092a015b82488056e0846015b835d8056e0206015b85398056e0f3a015b85098056e0dea015b860081d9a01cb093b0072c125401cb04910072c21d401cb07170072c1af401cb06af0072c2cdc01cb08710072c048401cb010503ce4004e19da001380058004e08fe0013823d8004e08ee001383e68004e1422001381068004e0922001382e58004e1262001383268004e0376001384c88004e07ee001380338004e0fba00138009803960f9600e5801e8039601ca015b86798056e01ba015b83e98056e122a015b82d98056e112e015b844a8056e13e6015b85358056e00ae015b80458283a01bb0ced006ec069c01b900e5867680396132200e580058039608fe00e5823d8039608ee00e5824b80396087e00e5810080396109600e582178039600ba00e5806e8039619de00e584be80396031e00e586428289a01bb0ced006ec017401bb042f006ec200c01bb0cf7006ec309c01bb018f06974017619da005d84c8801761422005d80df801760366005d8685801760f72005d80c7834b2007b0ced001ec11dc007b07cd001ec1f74007b001d001ec1244007b0067001ec0fdc007b0a11001ec0834007b0497001ec1254007b0219001ec2b5c007b01a9001ec261c007b09dd001ec2934007b07d3001ec2454007b05b3001ec225c007b09f3001ec29ac007b0941001ec148c007b08eb001ec04bc0ec9) (ReplayFast.packedGroup 3 0xd63041a4030619da00c1824a8030600ea00c182488030600ce00c1850880306041a00c1859280306084600c180558030601ee00c1832f80306041600c181f4803060fda00c184ec80306092e00c180e2803060daa00c1852880306045a00c1801680306189a00c1834c80306129a00c1854c80306160600c1840b8030612e200c186578178201570ced0055c03dc01570cf30055c1244015700670055c1254015700750055c082c015702070055c0824015707ed0055c28440157093b0055c0884015701190055c1c5c015706bd0055c1664015706af0055c2cdc0157052f0055c1264015701210055c04bc015700810055c03ec015700ab0060c057c018301050060c04b401830c9b0060c29440183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d30055c197c015701190055c06b401570aa90055c21c401570c7d0055c2fb40157032f0055c088c01570c610055c03f40f39005386768014e0f96005383e68014e142200538029802ae01ee00ab8679802ae015600c1807d80306038a00c18528803060182011384378313201f70ced007dc082c01f70207007dc082401f707dd007dc200401f7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4910055c0fdc015707ed0055c28440157020d0055c1394015704970055c0864015701a90055c1b6401570c170055c33d4015709870055c293c015709dd0055c08b40157) (ReplayFast.packedGroup 0 0x1570ced0055c1f740157))))))
def a9 : List (Nat × Nat) := [(9,0x1c407e02780fa02c), (25,0x1c407e02780fa01d), (30,0x5f80e2038415009e04e824005e029), (41,0x2e8071013c07d01780b405201c), (44,0xe203f81f00f004001f40f007001780b4052016), (46,0x7101f80e006482b413a099), (85,0xba01c4070827412007d01700b405201f), (110,0x7101f80f807002b413a099), (114,0x3880fe07c01f40e203e01780b4052026), (125,0x2e8071012002f01680a403e01c), (173,0x38808003e81c40b802f01680a404001d), (199,0x7400e2038010007d03c818005a029)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e10055c02ac01ef07d3007bc245401ef0d3d007bc032c01ef08b5007bc205c01ef0a07007bc025c01ef04c9007bc14fc01ef009302c3402ae19da00ab8249802ae087a00ab824b802ae034e00ab869f802ae164200ab8085802ae0c2a00ab8423802ae0c3200ab80c982d0200a70ced0029c33cc00a7065f0029c1f2c00a707cd0029c1fb400a70a110029c083400a704950029c124400a702190029c06a400a706d90029c33d400a709870029c277400a7022d0029c1f4c00a709150029c0fe400a700530055c2aa4015708710055c31f401570bed0055c2fd4015704cf0055c1d040157087903ce4014e19da005383e58014e0db2005381168014e03520053810c8014e13ba0053800e8014e14420053824a8014e00ea005383f68014e1422005381068014e12be005382488014e08460053866d8014e0d9200538029802ae153200ab8550802ae140600ab8414802ae0d4e00ab823a802ae0cd600ab83e4802ae012609d08029c33b400a709d90029c1f2c00a706d90029c08b400a704910029c261c00a707d30029c1a6400a704230029c0fe400a704950029c284400a7020d0029c06a400a702190029c277400a70ce50029c046400a70a210029c01d400a707ed0029c24ec00a704970029c124c00a70c7d0029c2fb400a7062f0029c1b3c00a705610029c137c00a70ce90029c052400a70573026a400a619da00298005800a608fe0029823d800a6004e002984e6800a603e6002982e4800a608ee00298019800a60f9600298249800a6087a00298272800a6092e00298100800a6149e00298425800a6085e00298590800a60df200298423800a6104a0029842f800a60342002983fa800a6031a002984558147a004f0ced0013c002c004f047f0013c11ec004f04770013c00cc004f07cb0013c004c004f02090013c1f34004f0a110013c1254004f04910013c081c004f03e90013c014c004f05c30013c06e4004f01b70013c1f74004f00ab0013c009c00530cf30014c00a401ef00f7008dc1264023703b9008dc21b402370351008dc21bc02370905008dc241c0237011b0096c04b4029f07d300a7c2dcc029f015500a7c2afc029f077900a7c10ac1605012d8676804b60bce012d8085804b6045a0bea808dc33b4023703e9008dc1244023703f7008dc28440237020d008dc125402370b4b008dc01b40237007f008dc180402370605008dc1a7c0f3900f78676803de001600f7823f803de08f600f78009803de006600f7823b803de00a600f782e1803de004e00f78014803de0f9a00f783e5803de142200f780db803de015600f783ee803de037200f781f4803de040e00f78106803de13b200f78211803de00d200f780c1803de0f4600f785f4803de17ce00f780ed8042a00d30ced0034c1fdc00d303e90034c081c00d304770034c1f2c00d302090034c1f3400d307ed0034c284400d3020d0034c257c00d304950034c124400d309dd0034c12bc00d309530034c0d2c00d308450034c20d400d301a70034c1f2400d30b730034c11d400d301550034c145c00d308910034c2d4c00d30b630034c01a401ef006f007bc32a4171900298676800a619e60029832f800a608ee002983e6800a60f9600298029800a61422002980db800a60156002983ee800a61442002980d6800a6093200298014803de017e00f7807b8046e0226011b85548046e1052011b84a38046e0f9204748089c33b4022704770089c1f4c022703e90089c081c022702090089c1f3402270a110089c0834022704910089c27d402270cab0089c1f2402270b730089c1c8c022704750089c05540227051705a9403de19da00f78508803de041a00f78248803de07ee00f780db803de0fba00f7808c803de030a00f78060803de017e00f781e9803de19e600f78510803de037200f783f6803de127600f782f3803de01ee011384c48044e128e011383e48044e08ea011384148044e17d6011383b18044e0216011385118044e193603088085c33b4021701a70085c121c021705cd0085c2b540b8100c1808580306163e00c1809b8214200530ced0014c11dc005300530014c06b400530cf30014c1f34005307cb0014c2844005301b70014c02ac005307dd0014c0fa4005302070014c0824005307ed0014c0834005304970014c10fc005304e50014c1254005304930014c12440053034d0014c28e4005300290060c08b401830c0f0060c179c018308350060c2dcc018301550060c1694018308910060c028c01830b630060c021c15c100298676800a619e60029824c800a60c0e00298257800a6099a00298536800a614720029832f800a607860029808c800a61422002980db800a60fba002983f6800a6005200c183e980306044600c1819780306020a00c1807e8166a005301190014c0fa4005304910014c0fdc0053093b0014c03dc005300c10014c177c0053021b0014c1d8c005309730014c02cc00530b8f02e34009e19da002780058009e08fe0027823d8009e08ee002783e68009e0026002780198009e0f96002780298009e1422002782e18009e036e002780558009e0fba002785108009e0372002781048009e0fda0027824b8009e087e002782498009e087a002782728009e04020027852b8009e1096002786038009e02da002781168009e0a62002781158009e128e002783e48009e08ea002784148009e004e00298439800a6031e09e68013c33b4004f04970013c10fc004f04e50013c124c004f043d0013c0804004f0c070013c08b4004f02090013c05b4004f03e90013c1244004f03f70013c24ec004f01190013c06b4004f04990013c29b4004f06070013c12bc004f04cd0013c0304004f00f70013c177c004f01050013c1d8c004f00290013c009c118900f78676803de07d200f78508803de041a00f7824a803de00f200f780a3803de0d1200f785a2803de03f600f7810a811ba01830ced0060c28440183020d0060c1244018300fd0060c168c018301370060c2dc4018305450060c1134018305c70060c087c171d) (ReplayFast.packedGroup 3 0x12d8676804b6003a012d8104804b61422012d8106804b616d60b90808dc33b402370499008dc181c0237001d008dc08240237047b008dc11dc02370a11008dc083402370afb008dc28e4023704af008dc2dac02370b79008dc2304023701310588403de19da00f78249803de087a00f78272803de092e00f780d3803de085e00f78590803de0df200f78423803de104a00f7842f803de034200f783fa803de031a00f784558147a01570ced0055c1f34015704950055c28440157020d0055c3394015701190055c007401570a210055c01d4015707ed0055c27640157093b0055c124c015704910055c0fec015704230055c0604015705110055c1b2401570afb0055c02fc0157087b0055c1c440157))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4950055c01d40157093b0055c1e4401570cf30055c11ec015704770055c1f340157001d0055c2884015707ed0055c0464015700ab0070c126401c3011b0070c061401c300bf0070c34f401c3076b0070c17cc01c3011f0070c048401c3012d0070c2a6401c30aa10070c280c01c3096d0070c1a9c01c306270070c19ac01c300e100a7c02140fd1) (ReplayFast.packedGroup 0 0x55c33b401570a110055c0834015704910055c0fe40157))))
def a10 : List (Nat × Nat) := [(19,0x1c407e02780fa029), (20,0x1c407e02780fa021), (41,0xba01c407082780fa02f0168080038011), (52,0xbf01c4078038013c079038018005c02d0148080038011), (85,0xc681c407002a413c09d03e81c405e02d010006402c011), (96,0x100071036018409203801800b4052011), (123,0x3880fc07002a413a099), (133,0x6ae04e8264098048), (137,0xbf05540e2027813005001680a4040011), (150,0x18d0aa81c4038818405e02d010007c032011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10503ce4009e19da002781058009e092e0027824a8009e0922002783988009e0212002783f58009e15720cc68000c33b4000300130000c002c0003047f0000c11ec000304770000c1f34000307ed0000c28440003020d0000c125c000304950000c1244000305cb0000c24c40003064d0000c06fc000309910000c019c000307dd0000c0074000300270000c000400530029002bc1b7400af03bb002bc290400af0057002ec0f1c00bb098b002ec0f2c00bb00e7002ec309400bb0899002ec13ec00bb055f002ec028c00bb0129002ec17ac00bb079d002ec01cc16c9005786768015e00160057823f8015e08f60057823b8015e00ba005783e58015e0026005780008015e1422005782e58015e037e005780148015e0776005780138015e1322005783ee8015e0922005784988015e0c9a005780338015e0376005783e68015e041a005781138015e01ba005781738015e149a005785f28015e112e005780658015e0e4e0057802b823a200bb0ced002ec004c00bb048d002ec284400bb000b002ec11fc00bb047b002ec172c00bb01bf002ec00a400bb0907002ec241400bb0477002ec290400bb0001002ec0eec00bb06dd002ec009c00bb07cd002ec193400bb0991002ec1f7400bb001d002ec124400bb0931002ec019c00bb03f7002ec083400bb0495002ec07f400bb003f002ec1d5400bb0055002ec00c400bb00bb002ec02dc00bb03a5002ec173400bb0025002ec00f400bb03c7002ec262c00bb063f002ec0f2c00bb00e7002ec34c400bb0c25002ec1dcc00bb0b6502ed4009619da0025800e800960fda0025850880096041a0025824a800960922002580778009601da002584f28009611ce0025801282502007b0ced001ec2844007b020d001ec1244007b0067001ec1bfc007b03f7001ec1fb4007b09d9001ec1254007b0493001ec2154007b079d001ec01f4007b0899001ec33a4007b0c25001ec269c0ef100298676800a6000200298013800a600160029823f800a608f60029823b800a60b96002984c8800a60fba00298508800a6037600298326800a61262002983e6800a60052003d83e5800f6007a005d805f8017600a6005d80d38017600ba00a7806e8029e19da00a786778029e15ea00a786958309a00a70ced0029c11dc00a707dd0029c007400a704910029c019c00a70a110029c083400a70a4d0029c1f4c00a70a4b03b2400f619da003d8014800f60002003d8013800f60016003d823f800f608f6003d823b800f60b96003d84c8800f60fba003d8508800f60c9a003d8498800f60026003d8246800f60f9a003d8106800f6092e003d821f800f609ca003d8249800f60922003d81df800f615f6003d84b6800f6045a003d8607800f6108a003d841a800f60e6e003d84f9800f6172e003d804582d7a00530ced0014c009c0053000b0014c11fc0053047b0014c11dc005307cd0014c28440053064d0014c172c005309910014c1f740053001d0014c1244005309310014c019c005303f70014c004c0053048d0014c0834005301fd0014c1d5400530cdd0014c00c400530029001ec02fc007b0055001ec2ae4007b0033001ec2574007b0a3d001ec262c007b0473001ec0494007b017f0698400ce19da0033805f800ce00aa00338248800ce07ee00338033800ce12260033800e800ce142200338106800ce0eaa0033824a800ce007e003383f6800ce13b20033849d800ce092600338084800ce164600338575800ce1112003381f8800ce07e6003380c3800ce163200338466800ce10aa00338674800ce00fa09b28014c33b4005300010014c28440053000b0014c11fc0053047b0014c172c005301b30014c004c005304770014c1f34005304930014c10f4005304e50014c304c07510001867680006004e000180058000608fe0001823d8000608ee000183e680006142200018326800060b96000184c8800060fba0001800e800060922000184988000600ce000181fb8000603760001800980006041a0001824b80006092a0001810c80006007a000183e58000600ee000183aa800060db6000180d5800060062000184ee8000619ba000186938000600520001839880006147a0001800080eaa00530ced0014c002c0053047f0014c11ec00530a110014c24c4005305cb0014c1934005304910014c0fdc005304770014c2644005307dd0014c1f340053001d0014c009c005300670014c0834005301bb0014c00f4005307cb0014c1d54005300130014c0864005300770014c06ac005309dd0014c349c00530cdd0014c00c4005309ab0014c1bdc005303af0014c2ae40001002786768009e00160027823f8009e08f60027823b8009e0b96002784c88009e0fba002785088009e037e002783268009e0026002783e68009e161a00278527833e200270ced0009c002c0027047f0009c11ec002704770009c1f34002707ed0009c28440027020d0009c257c0027093b0009c1254002704910009c004c004f00330013c1f2c004f00270014c27f4005309cd0014c1724005300750014c28840053001d0014c070c005300290029c33cc00a700530053c03dc014f07d30053c2454014f03f90053c1e44014f00ab0053c0384014f00a7007ac126401eb086d007ac21bc01eb0907007ac2de401eb0891007ac230401eb000d007ac010c01eb058b007ac021401eb009d007ac135c01eb041d007ac1c040f3900a786768029e092200a781fc8029e003a00a783f68029e142200a781068029e13b200a7849d8029e092e00a7824a8029e092600a782118029e030600a7843d8029e019600a7845a8029e102e00a785038029e012e00a786748029e0a7e00a7807a8029e014e011b80218046e0116011b83328046e0b1209748070c33b401c307f70070c124401c303f90070c007401c304950070c01d401c307ed0070c284401c3020d0070c257c01c304af0070c219c01c308730070c2de401c308910070c230401c3000d0070c010c01c3058b0070c021401c3009d0070c135c01c3041d0070c1c040bbd) (ReplayFast.packedGroup 3 0x7930014c07b4005309cd0014c0fa400530b370014c009c00530a510014c00b400530029002bc0f3400af049b002bc049400af068d002bc257400af0695002bc045c0f3900298676800a6127600298248800a6166e002981f4800a6092a0029803a800a6092e0029821f800a609ca00298249800a6087a00298100800a6180e00298116800a6142200298106800a612be00298398800a6198a0029866d800a60fd60029826781e72004f0ced0013c002c004f047f0013c11ec004f04770013c1f34004f07ed0013c24ec004f04910013c0004004f0b370013c0fa4004f01ed0013c082c004f022d0013c0824004f00130013c009c00530a3d0014c0f340053049b0014c331c0053068d0014c25740053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d836e800b60776002d8586800b60f26002d80f6800b6139a002d81e5800b6119e03c68014c33b4005304970014c10fc005304e50014c124c0053043d0014c080400530c070014c08b4005300010014c004c0053000b0014c11fc0053047b0014c11dc005307cd0014c1fb40053093b0014c1254005304910014c33e400530a4f0014c2b5c0053) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x298249800a6087a00298100800a6180e00298116800a60fe600298005800a608fe0029823d800a608ee002983e6800a614ae00298009800a6142200298106800a60052) (ReplayFast.packedGroup 0 0x298676800a6092e0029821f800a609ca))))))
def a11 : List (Nat × Nat) := [(0,0xe203f013c02c), (9,0xe203f013c07d), (18,0x710250081030814405e029010007c03a011), (19,0x38810107f03f01c209e03880bc05201d), (20,0x1c407e027805e021), (25,0x3b50710250079038818405e029010007c03a011), (30,0xe7c6ec2aa071025008003c818405e029010007c034011), (41,0xbf01c4054026012005001780a404001f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43823b8010e14220043800e8010e0b86004380db8010e0fba004385108010e13fa004380038010e0026004383e68010e041a0043849d8010e092a0043801f8010e0022004380218015e1692005784148015e0106005780438015e08ea005782d38015e0f92005783e98015e15d60057836d828f200870ced0021c00040087000b0021c11fc0087047b0021c11dc00870a110021c0074008705c30021c06dc008707dd0021c0044008701fd0021c27f4008703e90021c001c008700130021c1f34008707ed0021c08340087093b0021c125c008704950021c124400870b0b0021c334c008706db0021c26ac008709630021c08b4008700290021c010c00af03cd002bc126c00af095d002bc188400af0057002dc154c00b70721002dc2e9400b700a5002dc045c00b7064b03ce4015e0106005780428015e02e2005785338015e0e4a005784658015e14fa05e08021c33b4008700290021c08b4008704950021c00fc008702190021c1244008703f70021c1fb400870a110021c0834008709d90021c257c0087093b0021c124c008701090021c04fc008700210021c1fac0087079d0021c15d4008704250021c1e2c008700970653400a619da002981f4800a6142200298106800a6092a00298248800a600f20029834e800a602d60029852c800a6010e0b628010c33b4004301090010c04fc004309d90010c1244004303f70010c1614004309f50010c0044004307430010c12540043003f0010c28440043020d0010c04f400430a3b0010c31cc004306970010c30bc004305210010c1314004304270010c1c940a71001d867680076000e001d8000800760026001d8246800760016001d823f8007608f6001d823b800760f9a001d83f6800761422001d81068007612be001d849d80076092a001d82488007600ea001d8010800760052001d80f980076003a0043843b8010e0f960043807d8010e0b92004380e18010e0dba004385208010e120e004380228010e01ee004381738010e122a004381fc8010e16f2004384488010e1182004380068010e0086005782c58015e010a0057804e8015e09ae0057820e8015e0aa6005781f781e72008b0ced0022c0864008b01a904ee400a619da00298010800a6000e00298000800a6002600298005800a608fe0029823d800a608ee002983e6800a61422002983ee800a6139a002980e2800a6148200298627800a6189a0a508010c33b4004304950010c0004004300750010c082c004300070010c0824004300130010c1234004306070010c002c0043047f0010c11ec004304770010c1f34004307ed0010c28440043020d0010c1244004302210010c0084005301f30014c28840053001d0014c21dc0053052f0014c1f2c005300290022c03dc008b07d30022c2454008b03f90022c00b4008b08410022c2a64008b08290022c11d4008b07c90022c0f94008b04190022c2744008b09330022c1b34008b008b0022c023c008b0045002bc1fa400af0415002bc105c00af040b002bc1c0c0c05002d8676800b6003a002d8104800b61422002d8106800b616d6002d8096800b615f6002d8257800b616f2002d8460800b602620b108014c33b40053000b0014c11fc0053047b0014c11dc005307cd0014c0004005300210014c21dc005307cb0014c1254005300750014c004c00530a110014c0834005304e50014c125c005304910014c276c00530c170014c33d4005307d30014c2454005303f90014c00b400530a3d0014c0f340053068b0014400b619da002d8005800b608fe002d823d800b608ee002d83e6800b60002002d8010800b610ee002d83e5800b60db2002d8116800b60922002d84ed800b6122a002d83e9800b619ea002d8510800b6092a002d803a800b6000e002d8009800b6091a002d83f6800b61422002d8106800b613b2002d84af800b619b6002d8014800b61572002d8414800b60dee002d823a800b61412002d84a1800b6121a002d807481f3a00530ced0014c12440053000b0014c11fc0053047b0014c11dc005300210014c0004005309db0014c1f4c005303f90014c1f34005308770014c1f2c00530cf50014c0074005304950014c01d4005300130014c1fb400530a110014c083400530bed0014c2fd4005304cf0014c1aa40053053d0014c1e7400530125037b4008619da002180038008600020021800980086091a002180058008608fe0021823d8008608ee002183e680086092e0021824a800860fba002184e6800860daa0021834780086159a002181168008600420029857d800a6004e0029851e800a6189e0029862682942004f0ced0013c0fa4004f04910013c0fdc004f04950013c01d4004f07ed0013c2764004f01090013c3164004f0b230013c282c004f05850013c021c004f009f0013c02a4004f00f90013c25b4004f05690013c22ec004f0d530013c04ac004f0b8702f04008619da002180058008608fe0021823d8008608ee002183ee800860d1e0021824b80086092a0021836a800861422002180cc80086139a0021800380086000200218009800860f9a00218248800860f26002180138008614a2002186268008615720021851e800860e6206f68003c33b4000f00010003c0824000f00130003c1234000f06070003c002c000f047f0003c11ec000f04770003c1f34000f07ed0003c2844000f020d0003c125c000f043f0003c124c000f043d0003c2764000f04e50003c24ec000f04950003c1244000f02010003c295c000f0c070003c1fcc000f022d0003c00a4000f05c30003c27f4000f01b70003c0fdc000f03e90003c1f74000f0a4f0003c212c000f005b0003c0084000f0a190003c2c34000f034f0003c0efc000f08410003c1f2c000f04cd0003c1f24000f096d0003c05b4000f04750003c0f04000f08030003c0424000f022b0003c2cac000f010b0003c001c005b00bd0016c2c7c005b0cc90016c1d3c005b006d0016c04dc005b00870016c152c005b07ab0016c1a74005b000f0016c1a44005b04d90016c2a04197d) (ReplayFast.packedGroup 3 0x4383ee8010e1442004382488010e13fa004381fb8010e126a004380038010e0026004383e68010e0fda004384ec8010e09ca004384af8010e092e0043824a8010e0086005783e58015e0db20057860b8015e130e005781168015e0fa60057848a8015e00ae005b855c8016e1532005b85528016e1542005b851e8016e0fd6005b84ff8016e027a005b851d8016e02de005b804f8016e1222005b82828026a00af0ced002bc11dc00af0987002bc1f4c00af0491002bc0fdc00af0209002bc1f3400af07ed002bc284400af020d002bc125400af09f5002bc2fb400af0b73002bc2bc400af0155002bc30b400af0c43002bc01c400af006f05c24010e19da004380008010e00160043823f8010e08f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b824a8016e007e005b82488016e07ee005b83f68016e1422005b81068016e13b2005b84af8016e1276005b82498016e0aea005b82128016e0f16005b804b8329a00af09f5002bc177c00af04d9002bc02fc00af0b55002bc04d40f55004386768010e0002004380058010e08fe0043823d8010e08ee004385088010e003a004382e18010e036e) (ReplayFast.packedGroup 0 0x5b86768016e0212))))
def a12 : List (Nat × Nat) := [(3,0xe203f013c021), (14,0xe203f013c02f), (16,0xaa81c404001fc0f207103000b405202000f8074030011), (19,0x3b50710100079038818405e02d014809804001f), (20,0xaa81c403881ac05a029010007c03a011), (22,0x38118d0aa81c407001c405e02d010007c032011), (33,0x1c407e038413c071), (34,0x3880e104e81c0040011), (43,0x1d00aa80e004001f80f207203881a80cc06402700c005c029010007c02200c), (45,0x155038808003c81c40ca029010007c03a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d81f4802760412009d83f6802761422009d8106802761276009d824b80276092a009d82488027615e2009d82c9802760aa6009d85408027616c6009d80aa802760fce009d803780276146a0be4801fc33b4007f0495001fc01e4007f03e9001fc1fb4007f0a11001fc0834007f093b001fc1244007f003f004ec0044013b0a59004ec1d5c013b0553004ec22fc013b0517004ec107c013b0083004ec28bc1545009b86768026e07d2009b83e68026e0fda009b85088026e041a009b82488026e00d6009b807f8026e1436009b865f8026e014e009b80398026e00da009b848a8026e1772009b86238026e1696009b805b8026e021607ca8021c33b4008702190021c0114008709dd0021c1f2c008701ab05854003e19da000f80008003e0016000f823f8003e08f6000f823b8003e1422000f800e8003e0b86000f80db8003e0fba000f85108003e0922000f84fe8003e07ee000f849a8003e000e000f81048003e0026000f82468003e0f9a000f81068003e13b2000f80218003e0136000f83e58003e001e009d8420802761532009d8552802761542009d84148027612da009d823a802760f92009d820a8027607ce009d820c802760c4a009d84a38027606a6009d80bf802761286009d804e8027e147a009f80b68027e149a009f83e98027e0a12009f8037816da013b017f004ec0424013b0a0b004ec1bf40bc1000f86768003e0016000f823f8003e08f6000f823b8003e1422000f800e8003e0b86000f80db8003e0fba000f80008003e13fa000f81f48003e126a000f80038003e0412000f83e68003e0fda000f81068003e1276000f824b8003e092a000f82488003e001e009d808b80276020a009d80538027615e2009d826d8027612ce009d80518027602aa009d8283813b2001f0ced0007c02a4001f000b0007c11fc001f047b0007c11dc001f0a110007c0074001f05c30007c06dc001f07dd0007c0004001f09fd0007c0fa4001f00070007c1f34001f020d0007c1254001f04910007c027c001f069d0007c01fc001f00870007c0274001f0b550007c0034001f000f05b14027619da009d8000802760152009d804f802760222009d804e802ae001600ab823f802ae08f600ab823b802ae013600ab83e5802ae008600ab8508802ae003a00ab82e1802ae036e00ab83ee802ae13fa00ab8003802ae041200ab8009802ae0f9a00ab81e0802ae121200ab80b6802ae00ba00ab80be81f4a01530ced0054c02740153000b0054c11fc0153047b0054c11dc0153009b0054c1f2c015300430054c28440153001d0054c170c015301b70054c1f74015300010054c27f4015303e90054c001c015302090054c004c015307cd0054c0834015304910054c03f40153006b0054c029c01530bb90054c02fc015303c10054c262c0153016d0054c0f1401530915057e4027e19da009f804e8027e0016009f823f8027e08f6009f823b8027e0136009f83e58027e0086009f85088027e003a009f82e18027e036e009f83ee8027e13fa009f80038027e0002009f81048027e0026009f83e68027e041a009f83ce8027e011e009f84ae8027e00ba009f824d8027e02da0cd4804ec33b4013b000b004ec11fc013b047b004ec11dc013b0a11004ec0074013b05c3004ec06dc013b07dd004ec0004013b09fd004ec0fa4013b0491004ec0fdc013b0007004ec1f34013b07ed004ec0834013b093b004ec125c013b0495004ec0424013b009f004ec029c013b0af1004ec1a74013b0641004ec0274015305510054c045c015304db0054c01cc015309670054c028c0153050702764029e19da00a782488029e07ee00a783f68029e142200a781068029e092a00a782498029e010a00a780438029e0aa200a782ab8029e000600a783208029e012a09ae804fc33b4013f000b004fc11fc013f047b004fc11dc013f009b004fc1f2c013f0043004fc2844013f001d004fc170c013f01b7004fc1f74013f0001004fc27f4013f03e9004fc001c013f0013004fc1f34013f07ed004fc0834013f0491004fc01ac013f05a3004fc32fc013f0087004fc07dc013f0915004fc2ee4013f092d004fc15f4013f00bf004fc02f4013f018b01d14027619da009d80058027608fe009d800e8027613fa009d80848027608f6009d823b802760136009d83e5802760086009d8508802760b86009d80db802760fba009d82488027607ee009d8003802760002009d800980276091a009d83e680276041a009d849d802760c32009d804780276017e009d80c3802760226009d8595802760216009d858f8027600da0b4a804dc33b401370043004dc00040137000b004dc11fc0137047b004dc11dc01370a11004dc0074013705c3004dc06dc013707dd004dc288401370013004dc1234013707cd004dc1fb40137020d004dc125401370491004dc00fc0137009b004ec2104013b0a99004ec2d24013b0aa5004ec2a84013b0a03004ec25b4013b0083004ec0214013b04eb004ec264c013b094b03134026e19da009b80058026e08fe009b823d8026e08ee009b83e68026e0002009b80038026e003a009b84fe8026e1422009b82e18026e036e009b83ee8026e00fa009b80218026e07d2009b82488026e07ee009b80098026e0fda009b81068026e092a009b82498026e0052009b800d8026e011e009b808b8026e020a009b83908026e0106009b80428026e010e009b85748026e1546009b82ab8026e012a09ae800dc33b400370477000dc2844003701b7000dc1f7400370011000dc0834003700bf000dc2d5400370cd9000dc013c0037007f000dc006c1761008f82468023e077e008f84b68177a00fb0ced003ec0fa400fb0a11003ec083400fb0491003ec01ac00fb05a3003ec2e84188d005d86768017612ba005d837b801761316049a802bc33b400af0109002bc04fc00af0029002bc004400af0491002bc0fdc00af0a11002bc083400af09d9002bc125400af0585002bc25b400af005b002bc177c00af04f9002bc015c00bb0bcd002ec1bf41729) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3823f8000e003a000382e18000e03720003823d8000e08ee000383e68000e000e000380db8000e0fba000385208000e0086000381dd8000e091a000384828000e0dba0003849a8000e13fa000380008000e0412000381068000e09220003800a8000e078e000384c58000e07960003866a8000e02da000383e58000e007e000383ce8000e00d6000380628000e17420003800182d1a002b0ced000ac2adc002b0475000ac11dc002b07dd000ac1f34002b0a11000ac0834002b0495000ac1244002b009b000ac1e74002b0079000ac00fc002b07cb000ac0274002b0081000ac01fc002b0be5000ac2d2c002b010b000ac02dc002b0015004fc14d4013f000306144027619da009d823b802760fba) (ReplayFast.packedGroup 2 0xac33b4002b0477000ac1f74002b03e9000ac1244002b03f7000ac2844002b020d000ac24ec002b0495000ac041c002b00a7000ac2bc4002b0641000ac1544002b006f000ac01cc002b006d000ac2f94002b0c47000ac2d2c002b07cb000ac042c002b011d038e4000e19da000380098000e001e000385088000e0016))))
def a13 : List (Nat × Nat) := [(1,0xe203f013c064), (7,0xe203f013c071), (10,0x6ae2fc15503880a804801e40ca06101680a404001f), (13,0x17e0aa81c405781c40c202d014808003e01d), (31,0x5540e201ac05a029010007c03a011), (33,0x2e815503880e1038008003e011), (43,0x1da8aa81c407002000f207102700b805a029010007c03a011), (46,0xe7e1c407e01f80f8078), (62,0xba01c4038819c05a029010007c03a011), (71,0x3f01c007c03501980c8060), (83,0x5540e204b40d0029012008003e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41867680106092e0041821f8010609ca0041824980106087a00418603801060fe6004184e580106045a0041850880106041a004180dd80106048a004184bb8010615a60041856c80106033e00418130801060322004181318010609d2004180588010601c6004185e780106042a07a0800ec33b4003b0233000ec06ec0469000786768001e159e000780ff8001e130208368001c33b4000702010001c000400070acf0001c2844000700070001c11dc0007047b0001c11fc000704830001c121c000704cd0001c188400070003000ec1234003b0607000ec13dc003b0489000ec1214003b0481000ec11f4003b09b7000ec11e4003b04b3000ec0054003b0d25000ec2644003b07ef02574000e19da000380038000e0922000381fb8000e092e0003821f8000e09ca000382498000e087a000381008000e180e000381168000e0fe6000380008000e1422000381068000e13b20003849d8000e092a0003800180076002a001d823e800760902001d8242800760912001d84e5800760072001d82ea8007600ce001d867e80076003a00418363801060212004180a48298200730ced001cc2844007301b7001cc26b4007301b301234007619da001d827b800760402001d83f9800761a0a0cfc800ac33b4002b07f3000ac125c002b043f000ac1394002b0493000ac10f4002b0c07000ac0004002b04ff000ac12cc002b0a63000ac1874002b0ad3000ac2b64002b0979000ac067c002b0613000ac1834002b0191000ac24a4002b0531000ac10e4002b0c8b000ac2674002b019d000ac07a4002b0c95000ac1a4c002b01cb000ac10b41091000386768000e08ee000381008000e0fe60003824b8000e087e000382728000e09260003821e8000e180e000385678000e142200038001800560016001586b380056090200158242800560912001584e58005600c20015800980056046a001580d9808da00170ced0005c0fac001704290005c0414001704910005c0fdc001704970005c10fc001704e50005c124c0017043d0005c080400170c070005c08b400170a110005c08340017095f0005c24ec001700670005c1c6c001706cb0005c05740017004d04034000e19da0003823b8000e08f60003823f8000e0906000382438000e159e000385088000e0006000b80308002e00160015800980056046a001580d9808da00270ced0009c06f4002701b701614002e19da000b80308002e092e000b821f8002e09ca000b82498002e087a000b81008002e180e000b81168002e0fe6000b80058004e0dda0013823c8004e08fa001382408004e090a001382448004e09ee00138682833f200170ced0005c216c001709d90005c28440017093b0005c1254001704910005c06f40017068f0005c0b2400170a750005c1a8400170d050005c0504001701630005c22940017004105484000e19da0003823b8000e08f60003823f8000e0906000382438000e099a0003824b8000e087e000382728000e09260003821e8000e0402000386038000e045a000383f98000e159e000385088000e092a000382488000e1396000382448000e090a000382408000e08fa000384db8000e08f2000382598000e10b6000380338000e1322000383768000e0006000b80058004e095e001384328004e0c0e001384b78004e128a001382718004e028a001383238004e15ca001380078004e102a001383348004e02c2087c8007c33b4001f04970007c10fc001f04e50007c124c001f043d0007c0804001f0c070007c08b4001f0a110007c0834001f04910007c19dc001f003503254002e19da000b82488002e00ce000b842d8002e099a000b83108002e092e000b821f8002e09ca000b82498002e087a000b86038002e045a000b824a8002e0f7a000b84298002e182a000b85438002e10e2000b83ba8002e0932000b80f88002e028a000b83038002e0cf2000b83238002e02e6000b80b08002e11be000b837d8002e0c56000b82d78002e019e05268003c33b4000f02010003c1fcc000f04970003c10fc000f04e50003c124c000f043d0003c301c000f00010003c2b3c000f01ff0003c2844000f0a5f0003c2614000f09810003c20dc000f07dd0003c272c000f01bd0003c1224000f05cb0003c1214000f047b0003c1204000f047f0003c359c000f04830003c121c000f04cd0003c1884000f00070005c34940705000786768001e0922000780338001e07be000781fb8001e1422000781068001e12be0007849d8001e000e000b80828002e0852000b81f581b2a000f0ced0003c2844000f01bd0003c172c000f047b0003c11fc000f04830003c121c000f04cd0003c1244000f00670003c216c000f068f0003c125c000f043f0003c1394000f04930003c10f4000f02010003c301c000f022d0003c0834000f04950003c000c000f03810003c1264000f07bd0003c2a5c000f08530003c23e4000f0a870003c0df4000f03890003c07c4000f0ca50003c0514000f01730003c0584000f06fb05654000e19da000382488000e00ce000381fb8000e092e0003821f8000e09ca000382498000e087a000381008000e180e000381168000e1422000381068000e13b20003824a8000e0846000380848000e1a0a000382a68000e0bde0003801c8000e0ad6000380ae8148a00030ced0000c28440003020d0000c125c000304950000c124c000304910000c002c0003047f0000c11ec000304770000c1f34000300130000c1234000300010001c0824000700070001c0074000705c30001c27f4000701b90001c24d4000701b70001c0fdc000707dd0001c003c000706dd0001c2904000709050001c010c000703bb0001c000c002b021b000ac1044002b0413000ac005400e703c70039c262c00e703cb0039c335400e7016d0039c1f2c00e70cd10039c0ed400e7006b0039c180400e703a50039c18c400e705bf0039c06c400e7006d0039c020c00e700850039c2ba4168d006d824a801b615e2006d806f8213200d70ced0035c284400d7020d0035c01cc188d) (ReplayFast.packedGroup 3 0x41842d80106166e004180338010600160041838b801060d5e004180728010601fa004184298166a00070ced0001c125c0007043f0001c1394000704930001c10f4000702010001c301c0007022d0001c1fcc000700010001c2b3c00070a110001c0834000704950001c1244000700030020c2bbc0083047d0020c1204008304850020c1224008304f70020c19b4008309cb0020c181c0083048d0020c001c008309c70020c2754008305d50020c216c0083001d0020c0fe4008300610020c010400e702470039c2b4c00e70ad90039c2f4c00e702690039c099400e701450039c2dec00e700b10039c228c00e700e30039c07c400e701750039c246c00e701f70039c049400e709030039c224c0ccd))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b70020c0fa4008304910020c0fdc008304970020c10fc008304e50020c124c0083043d0020c080400830c070020c08b40083095f0020c1254008300410039c170c00e701ad0039c11fc00e703930039c0e7400e704830039c2a5c00e708530039c25b400e7038f0039c0e8400e70cb10039c0514118d004186768010612760041824a801060922) (ReplayFast.packedGroup 0 0x830ced0020c181c0083068f0020c28440083))))
def a14 : List (Nat × Nat) := [(0,0x7101f809e), (1,0x3880fc03880b0042010), (3,0xba01c404f8184042010), (5,0xe201f40e206501780a404201d), (7,0x1c403f81e80e206701f00a4042019), (9,0x16209804880b8058018), (10,0x2fd17443880fc05000b0038010), (14,0x2c413009001600a0030010), (28,0x3880af04f80b0038010), (32,0x3b5071013e09103e81c40c002d014808403a014), (53,0x5d00e204a405a029010007c03a011), (54,0x155038812c094039019e0af05500b4052011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61005dc02dc01770233005dc06d4046d00b78676802de142200b78272802de092e00b780db802de15be02b88025c33b4009709cd0025c11ec0097047f0025c120c009704870025c1334009706210025c257400970acf0025c21d4009700b70025c011c00970d370025c2514009706070025c12bc009700610025c08fc0097098b01214011e19da0047808c8011e159e004782118011e009600478023802ee0fde00bb86a0802ee08f200bb8244802ee08fa00bb82428120200970ced0025c125c0097043f0025c1394009704930025c10f4009702010025c301c0097022d0025c28440097020d0025c01340097004b05ec402de19da00b784e6802de08f600b7823f802de090600b78243802de040200b78567802de09ca00b7824b802de15be00b78347802de016e00bb8003802ee00c200bb8258802ee057a00bb823e802ee1a8200bb8240802ee09120484805bc33b4016f068f005bc125c016f04e5005bc0804016f0adf005bc1334016f0621005bc2574016f07f3005bc10fc016f0493005bc10f4016f0c07005bc07fc016f09cb005bc1224016f0485005bc1204016f047d005bc12c4016f0a5f005bc0f7c016f0047005bc34dc06c5004786768011e10ea0047824a8011e00ea0047842d8011e0232004782668011e092e0047821f8011e09ca004782498011e087a004781008011e180e004781168011e1422004781068011e13b2004782488011e0846004785d48011e0a220047804e8011e095e0047840a8011e124e004784058011e008e0750804ec33b4013b085b004ec125c013b043f004ec1394013b0493004ec10f4013b0c07004ec08b4013b0a11004ec0834013b0495004ec1ef4013b0853004ec2a1c013b048f004ec07c4013b06c9030c4010619da00418001801060412004181008010600020041850880106040e004180208027608ee009d823d8027608fe009d824180276090e009d826680276013a00b7805b802ee091a00bb847c802ee015200bb8086802ee135a00bb84bd82002016f0ced005bc0fa4016f0491005bc0fdc016f0207005bc0824016f0497005bc10fc016f04e5005bc124c016f043d005bc0804016f0c07005bc08b4016f07f3005bc2844016f020d005bc24ec016f0495005bc0214016f01ad005bc02ac016f0801005bc26b4016f0b0f005bc092c016f024d005bc2b44016f0479005bc25bc016f0c15005bc262c016f047d005bc0924016f0251005bc1204016f0485005bc1224016f04f7005bc1dc4016f0cd7005bc03c4016f0763062e402ae19da00ab8508802ae036e00ab8347802ae12f6030e804ec33b4013b0041004ec11dc013b047b004ec11fc013b0483004ec121c013b04cd004ec1884013b095d004ec000c013b0497004ec10fc013b04e5004ec124c013b043d004ec0804013b0c07004ec08b4013b0001004ec2b3c013b09d9004ec2844013b0491004ec02740157048d0055c181c015708f90055c13dc015704890055c1214015704810055c11f4015704790055c02a4015704b50055c06dc015702410055c1fbc015704af0055c1ef401570c150055c1fac01570a870055c126c0157090d0055c065c01570a3b0055c196c0d0d00a98676802a60c4200a984ae802a6040e00a98104802a6041600a986a9802a6100200a983478126a013b0ced004ec0104013b0477004ec11ec013b047f004ec120c013b0487004ec000c013b0497004ec10fc013b04e5004ec124c013b043d004ec0804013b0c07004ec08b4013b0001004ec2b3c013b0085004ec06b4013b009d0054c035c015300610054c027c0153023d0054c1fbc01530ab10054c25bc015304790054c1dc40153047d0054c13dc015304810054c12240909009f86768027e1422009f80db8027e0d1e02d2804ec33b4013b0003004ec0104013b0477004ec11ec013b047f004ec120c013b0487004ec0214013b01ad004ec0464013b01fd004ec1334013b03e9004ec1244013b03f7004ec125c013b043f004ec1394013b0493004ec10f4013b0201004ec301c013b022d004ec1fcc013b0001004ec2b3c013b0a11004ec0834013b095f004ec1254013b09cb004ec1224013b0485004ec1204013b047d004ec12d4013b0479004ec06dc013b06ed004ec23f4013b009b004ec12bc013b0865004ec2914013b027d004ec144c013b096f004ec262c013b09e9004ec1dc4013b00ad004ec0514013b0049004ec2184013b000f004ec1a24013b042902704026e19da009b82438026e010a009b80d68026e099a009b83108026e07d2009b82488026e07ee009b824b8026e087e009b82728026e0926009b821e8026e0402009b86038026e045a009b80008026e12be009b824a8026e0f7a009b84298026e182a009b85438026e195a009b84388026e032e009b83038026e11f2009b80a28026e095a009b8463832c2010b0ced0042c1334010b08750042c1c5c010b07470042c251411f100418676801060006004181f480106092e0041821f8010609ca0041824980106087a0041810080106180e00418116801060fe6004180008010603fe0041850880106041a004184ec80106092a004182488010614be004184c2801060fba004180038010607be004180db801060d1e004184e580106195a0041830380106008200858039802160b86008581ca8021608a60085822a802160dbe008581cf8021608fe0085854b80216015a00858486802160f8200858084802161476008586628021612da00858241802160cb6008585b380216090e008580b781e0a00e70ced0039c124400e703f70039c284400e7020d0039c125400e700670039c01cc010b04cf0042c021c0b3900738676801ce10b60073849d801ce09220073859b801ce0d1e007381f4801ce000200738039802160936008581e08021612ba00858429802160f3a0085834680f3200e70ced0039c216c00e7093b0039c124400e70b370039c0fdc00e700010039c276400e701090039c316400e705850039c049c00e701210039c25b400e706170039c2a5c0bbd) (ReplayFast.packedGroup 4 0xee19da003b8000800ee0082003b8001800ee0096003b80ff800ee130a003b8100800ee10ea003b805d800ee017a003b810c800ee10b6003b824b800ee087e003b8272800ee0926003b821e800ee180e003b8116800ee159e003b8508800ee041a003b84ec800ee092a003b8248800ee044e003b81fd800ee0846003b8401800ee15b2003b8378800ee0462003b823c800ee007600dd845a8037608fa00dd83cc80376012e00dd824080376020200dd824280376091200dd84e9803761246067c805ec33b4017b085b005ec125c017b043f005ec1394017b0493005ec10f4017b0201005ec301c017b022d005ec2b3c017b0a11005ec0834017b09d9005ec1254017b0491005ec2b7c017b068f005ec25ec017b0299005ec12c4017b0305005ec0fe4017b003b005ec11f4017b0423005ec22d4017b0799005ec1204017b0097005ec0404017b0485005ec1224017b09d3005ec248c0cf900bb8676802ee03fe00bb84c2802ee0fe600bb824b802ee087e00bb8272802ee092600bb821e802ee180e00bb8508802ee139600bb8244802ee090a00bb8240802ee08fa00bb823c802ee096200bb80e0802ee0de200bb856c802ee12f202808025c33b4009702010025c1fcc009704970025c10fc009704e50025c124c0097043d0025c301c00970acf0025c28440097004b005dc053401770481005dc121401770489005dc272c0177))
def a15 : List (Nat × Nat) := [(29,0xe203f00fa07903880bc042010), (32,0x3880fc03880a4042010), (35,0x1abc38809f04801f40f207101780b404201d), (37,0x1c404f81f40e202d014008403a010), (57,0x1da83880fc04882000f807103000bc05a029), (66,0x1abc38807d03880bc05a029), (77,0x6b034387101f80e105781f40e202d014808403a014), (78,0x35787101c20a004f81f80fa07403881980c802f), (79,0x38809804881e005c018), (84,0xe806ed0e203f014007c03880bc05a029), (85,0x38809f04881e005c01c), (91,0x71014009804880b8050018), (93,0xe2028013e07e03000a0038010), (94,0x174438809f04881f40e206101780a004201c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4782488011e00ce004780058011e0006004781008011e0002004785678011e044e004780208011e0076004782438011e09060047823f8011e08f60047823b8011e0f6e0047856b8011e15b208028020c33b4008309d90020c125c0083043f0020c1394008304930020c10f4008302010020c301c0083022d0020c1244008303f70020c04240083079f0020c1614008304230020c153400830a110020c08340083095f0020c24ec008304950020c0454008303eb0020c1b1c0083078b0020c1afc008305910020c0524008300370020c100c008303d903954002e19da000b80018002e092e000b821f8002e09ca000b82498002e087a000b81008002e180e000b81168002e0fe6000b80008002e159e000b85088002e041a000b849d8002e092a000b82488002e03fa000b800b8002e00c6000b802f8002e0f6e000b84e58002e08ee000b82448002e08f6000b82428002e08fe000b82408002e0906000b82438002e0016004184db8010613920041825a801060232004181f4801060f0a004180d680106010e004180af8010608ca004182d1801060b06004182f480106015a004180a280106009200418026801060d120041804d8205200170ced0005c2b3c001701fd0005c1edc001704770005c11ec0017047f0005c120c001704870005c125c0017043f0005c1394001704930005c10f4001702010005c301c001707f30005c018c001709cb0005c1224001704850005c12040017047d0005c017c001701f30005c28440017000b0020c24dc008300470020c21d408c9000b86768002e10b6000b85678002e03fa000b83db8002e08ee000b823d8002e08fe000b82418002e090e000b802f8002e00c6000b824b8002e087e000b82728002e0926000b821e8002e0402000b86038002e045a000b85088002e041a000b824a8002e0922000b80058010600760041823280106028a004180208012e0dce004b8025802c60d6e00b1833b802c60c9600b180b7802c602e600b181ed8234a00970ced0025c21940097096f0025c1334009704af0025c002c009704970025c10fc009704e50025c124c0097043d0025c080400970c070025c08b400970a110025c08340097093b0025c1254009704910025c20540097087d0025c1db4009701610025c01240cd10041867680106092a004180a280106024a0041842d80106092e0041821f8010609ca0041824980106087a0041860380106045a00418248801060f7a0041860a80106150e0041824c8010603e200418303801060cf2004180b98010602c20041846f8010610460041837d801060c56004182d780106019e05e8801dc33b4007704cd001dc125c0077043f001dc139400770493001dc10f400770c07001dc08b4007709d9001dc125400770491001dc108c00770731001dc1a8400770d05001dc0274095d000386768000e092e0003821f8000e09ca000382498000e087a000381008000e180e000381168000e0002000380ff8000e1422000381068000e092a000382488000e0006003b8020800ee139a003b823d800ee08fe003b8241800ee090e003b801d8012e091a004b81e98012e0c0e004b85118012e09ee004b82448012e090a004b82408012e08fa004b80a68012e00ea004b8025802c6130a00b18258802c6038200b18127802c615a600b1856c802c612f200b185e9802c6051a00b1813f802c604ea00b18058802f601c600bd85e2802f60ed200bd80a5802f6110e00bd830c802f608d600bd809c8133a00970ced0025c1254009700030025c01040097003b0025c1234009706070025c13dc009704890025c1214009704810025c0534009700750025c216c0097047d0025c11e4009709cd0025c11ec0097047f0025c120c009704870025c1334009706210025c2574009704970025c10fc009704e50025c124c0097043d0025c080400970c070025c08b4009700010025c2b3c00970a110025c0834009709d90025c12440097004b005ec0904017b07ef005ec09fc017b07bd005ec3054017b07eb005ec3544017b0a87005ec126c017b0c71005ec1a94017b01f1005ec17bc017b053d005ec142c017b0173005ec2c4c0c31004b86768012e092a004b80018012e0082004b801d8012e091a004b83038012e09ee004b82448012e090a004b82408012e029a004b803a8012e10b6004b823e8012e139a004b823d8012e08fe004b82418012e090e004b83048012e07a6004b85118012e099a004b824b8012e087e004b82728012e0926004b821e8012e0402004b86038012e045a004b80008012e159e004b85088012e041a004b84ec8012e0922004b856f8012e0d1e004b815f8012e0962004b81b58012e124a004b81ef8012e08ae004b82578012e1752004b80928012e18e2004b84868012e0f7a004b84cd8012e152e004b82d78012e150e004b85188012e06ba004b846e8012e03e2004b80f78012e02e60862801dc33b400770041001dc000c00770497001dc10fc007704e5001dc124c0077043d001dc080400770c07001dc08b4007707f3001dc000400770a11001dc083400770495001dc124400770119001dc012c0077003b005ec0534017b0481005ec1214017b0489005ec272c017b00bb005ec273c017b0ad3005ec26b4017b0ad9005ec2f4c017b0273005ec09ac017b00ad005ec0514017b00b1005ec048c017b00e30481402ee19da00bb8508802ee09ca00bb824b802ee036e00bb856f802ee12f60300801dc33b400770001001dc07fc00770003001dc01040077004b001dc261400770119001dc27340077047b001dc11fc00770483001dc121c00770497001dc10fc007704e5001dc124c0077043d001dc080400770c07001dc08b400770a11001dc083400770495001dc216c00770875001dc02ec007700bd001dc00ec01bb0945006ec181c01bb0d4f006ec13dc01bb0489006ec121401bb0481006ec11f401bb0479006ec1bc401bb0ad3006ec2b6401bb0bd3006ec09dc01bb00b1006ec049c01bb046b006ec1dac01bb0139006ec2a3c0f0d) (ReplayFast.packedGroup 3 0x9b82af8026e0d92009b80488026e07e609fa8026c33b4009b04970026c10fc009b04e50026c2514009b06070026c12bc009b08530026c30540641004b86768012e099a004b81168012e159e004b85088012e041a004b82488012e0dc2004b82328012e12ee004b84bc8012e024a004b816c8012e10ca004b82578012e1142004b80598012e12de004b809d81df200930ced0024c0804009300010024c2b3c009301ff0024c125c0093043f0024c124c0093043d0024c1394009304ff0024c2714009309590024c1edc009304390024c10cc009304350024c0644009309290024c2b640093019f0024c322c0093099d0024c32540093019d0024c1104009306930024c072c0093042d04244011e19da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c7004dc026c016308650058c12bc016308150058c25bc016306670058c21f4016300910058c0584016309fb0058c0fcc0e25009b86768026e0922009b80338026e10b6009b824b8026e087e009b82728026e0926009b821e8026e180e009b81168026e1422009b81068026e092a009b83de8026e182a009b85438026e0932009b80f88026e0c32) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x85b004dc125c0137043f004dc139401370493004dc10f401370201004dc301c0137022d004dc28440137020d004dc24ec01370495004dc049401370145004dc003c0137) (ReplayFast.packedGroup 0 0x4dc33b4013704cd004dc124401370067004dc0fdc0137))))))
def a16 : List (Nat × Nat) := [(1,0x1c407e01c4042010), (5,0x3880fc03e81c404201d), (29,0x1abc3880a004f81f40f2071032018005e029), (32,0x1c403e81e40e2065014809804201c), (35,0x1c407e01f40f207103000bc052021), (36,0x17403880fc0568084038011), (37,0x1abcba41c408082b413e07d03c01c40c002f0148070030011), (38,0x376871013e09c03f01e00c001c), (77,0x6af0e2027c0fe07d03c01c40c002f0148084032011), (93,0x71014009f04880b805001c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b81168012e0fe6004b80008012e159e004b85088012e044e004b80208012e0a62004b82408012e15b2004b82428012e053e004b81078012e0912004b84b780dc2001f0ced0007c00dc001f000b0007c000c001f04970007c10fc001f04e50007c124c001f043d0007c0804001f0c070007c08b4001f07f30007c0004001f0a110007c0834001f04950007c1244001f09cb0007c1224001f04850007c1204001f004b0007c003c009b0ad30026c26b4009b0ad90026c25e4009b0bd30026c12d4009b05c30026c0e5c009b038d0026c1f04009b04770026c11fc009b00ad0026c0514009b00b30026c0124009b04830026c172c009b04870026c0464009b074d0026c240c009b042b054d4003e19da000f824b8003e087e000f82728003e0926000f821e8003e0402000f86038003e0fe6000f84e58003e0912000f82428003e0902000f823e8003e08f2000f81168003e159e000f80ff8003e1422000f81068003e1276000f824a8003e0922000f83e58003e0dc2000f823b8003e136e000f84e48003e0012000f823d8003e096a000f85108003e0232000f81f48003e08fe000f82418003e090e000f82668003e009a000f80568003e028a000f80078026e013600b1818c802c6171600b18257802c612de00b1866b802c60ee200b18068802c60c7a00b18215802c6085200b1840a802c60c6a00b1803c802c60d1200b18356802c6081a08f2804dc33b4013707cb004dc11dc0137047b004dc11fc01370483004dc122401370485004dc12040137047d004dc11e401370497004dc10fc013704e5004dc124c0137043d004dc301c0137022d004dc28440137020d004dc1ef401370c15004dc2be401370a87004dc290c013701ef004dc065c01370cbb004dc18f40959004b86768012e006e004b80018012e0402004b80008012e159e004b81138012e0082004b83db8012e15ae004b856c8200a00830ced0020c2844008309b70020c06b4139100378676800de001600378001800de03e60037824b800de087e00378272800de09260037821e800de040200378603800de045a00378000800de159e0037824a800de10b600378020800de10ea003785a6800de006e004b810c8012e00ca004b84cb8012e08ee004b823d8012e08fe004b82418012e008e004b84a28012e0c0e004b827b8012e0912004b82568012e090a004b82408012e08fa004b823c8012e0dc2004b85e982b4a008f0ced0023c0004008f0acf0023c089c008f0d390023c200c008f04890023c2b64008f04850023c1b84008f04810023c11f408f100378676800de10b60037824b800de087e00378272800de09260037821e800de040200378603800de045a0037824a800de169a00378023800de099a0037843a800de006e004b84a28012e009a004b83038012e12f204ae8023c33b4008f02010023c2b3c008f01ff0023c1394008f04970023c121c008f05c70023c120c008f047f0023c11ec008f04770023c2564008f0bd303db400de19da00378248800de13b20037824b800de087e00378272800de09260037821e800de040200378603800de045a00378211800de0a22003781fd800de0fe6003784e5800de091200378242800de09020037823e800de08f20037843a800de159e003786a4800de12f20037804e800de0dc2003785d4800de02020037801b81e6200830ced0020c0104008f085b0023c002c008f00030023c07cc008f04970023c10fc008f04e50023c124c008f043d0023c0804008f0c070023c08b4008f07f30023c0004008f0acf0023c2844008f020d0023c011c009702190025c00ac009700650025c265c009709370025c11f4009704810025c1214009704890025c13dc0097066d0025c34e4009706070025c2514009701250025c320c009707ad0025c150c0097062d0025c321c009706670025c173c00970c5f0025c05cc00970b4f0025c174400970bd30025c0a64009701bb014d4011e19da004780208011e131e0047823d8011e08fe004782418011e090e004780058011e00060047824b8011e087e004782728011e09260047821e8011e0402004786038011e045a004783f98011e0002004785678011e03fe004785088011e041a0047824a8011e0922004784e58011e0912004782428011e09020047823e8011e126e0047859c8011e12b2004783db8011e15ae004780248011e0a26004785e98011e15b2004784328011e13d2004781bc8011e12de0047800f8011e0166004786478011e127a0047831e8011e11e2004783338011e02e606b68020c33b40083020b0020c002c008300030020c07cc008302010020c1fcc008300010020c2b3c008304970020c10fc008304930020c10f4008304e50020c13fc008302070020c2004008300470020c0194008300410025c33f4009704890025c1214009704810025c11f4009704790025c1b840097061d0025c2b4c00970ad90025c067c009706130025c1834009701910025c24a4009704390025c322c0097099d0025c32540097019d0025c1104009706930025c072c0097042d04244010619da0041800180106008e0041803280106043200418005801060402004180f980106041600418103801061002004180248010608ee0041823d8010608fe0041824180106090e004182488010600ce004181fb80106092e0041821f8010609ca0041824980106087a0041860380106045a0041800080106159e004184ec80106044e00418084801060082004b84018012e1416004b86828012e15b2004b85ad8012e0c12004b82de8012e02ba004b80b08012e1052004b84448234a008f0ced0023c000c008f000b0023c0804008f01f30023c082c008f02070023c2004008f00490023c11dc008f047b0023c11fc008f04830023c121c008f04cd0023c1fcc008f04970023c10fc008f04e50023c124c008f043d0023c301c008f00010023c272c008f04890023c1214008f04810023c11f4008f04790023c011c0097004b004dc026c016309450058c0134016306070058c25e4095d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2010007c301c001f022d0007c0004001f0acf0007c2844001f020d0007c2764001f093b0007c1254001f04910007c07f4001f00170007c018c001f005f0007c1edc001f04f10007c0b84001f02eb0007c11dc001f0ab70007c1ef4001f0c150007c1fac001f0d250007c11ec001f095d0007c2a1c001f049b0007c0494001f00750007c11fc001f01f10007c120c001f07530007c14f4001f04870007c0fcc001f01730007c024c001f05110007c2c4c1559000b86768002e0006000b80f98002e092e000b821f8002e09ca000b82498002e087a000b81008002e180e000b81168002e0fe6000b80008002e159e000b85088002e041a000b824a8002e0922000b80058003e006e000f80078012e0056004b80328012e132e004b823b8012e0096004d80268026e15a6009b84d68026e15b2009b85e98026e096a009b82ea8026e05ae009b81668026e0902009b80568026e028a009b80918026e01c6009b82428026e1206009b82448026e0232009b8648824da009b0ced0026c125c009b043f0026c1394009b04930026c10f4009b0c070026c08b4009b07f30026c2844009b020d0026c24ec009b04910026c1b84009b029d0026c0a3c009b05bd0026c083c009b02a10026c11e4009b01b30026c20a4009b03f70026c262c009b047d0026c1764009b02a50026c1204009b07630026c1214009b04890026c26541921004b86768012e0432004b824b8012e087e004b82728012e0926004b821e8012e180e) (ReplayFast.packedGroup 1 0x1f0ced0007c216c001f000b0007c1234001f00030007c125c001f043f0007c1394001f04930007c10f4001f))))
def a17 : List (Nat × Nat) := [(5,0x1c407e01f40e2021), (7,0x3880fc03880bc04201d), (32,0x18d8ba21c403e81e40e202e), (35,0x7101f80e005001f40f20710178070030011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f30005c1a04001704890005c1214001704810005c11f4001701ff0005c277c001701fd0005c125c0017043f0005c1394001704930005c10f400170c070005c2b3c0017000b0007c017c001f07b70007c0b74001f04670007c0b8c001f04770007c25bc001f047b0007c1284001f047f0007c120c001f04870007c1334001f0cff0007c35840965000b86768002e0402000b83f98002e092e000b821f8002e09ca000b82498002e087a000b86038002e159e000b80058003e08ce000f80078005e04f20017834780ee2001f0ced0007c125c001f043f0007c1394001f04930007c10f4001f02010007c301c001f022d0007c1fcc001f0a110007c1254001f04910007c1ef4001f08530007c3054001f0a870007c0a0c001f01f10007c06f4001f0adf0007c247c001f03650007c22a4001f0035002c4002e19da000b824b8002e087e000b82728002e0926000b821e8002e0402000b86038002e045a000b83f98002e1422000b80058003e10e6000f813c8003e037a000f856f8003e06fe000f80c780d7a00170ced0005c0804001707f30005c1a04001704890005c1214001704810005c11f4001700090005c002c001f07dd0007c1bcc001f04770007c11ec001f047f0007c120c001f04870007c1334001f0cff0007c35840965000b86768002e03fe000b84ef8002e07be000b83de8002e150e000b80f88002e10a6000b82118002e0922000b81fd8002e10b6000b824b8002e087e000b82728002e0926000b821e8002e180e000b81168002e0fe6000b85088002e041a000b824a8002e037a000b856f8002e152e000b83c68002e0016000f803a8003e001e001780a28005e027a001784428005e0ac6001780b9814f2001f03690007c3154076d000b86768002e0d02000b82448002e090a000b82408002e08fa000b85088002e041a000b82488002e15de000b81c28002e06f6000b80338002e119e000b86018284a00130ced0004c0804001307bd0004c2a1c001308530004c108c001304910004c0fec001307f30004c1a04001304890004c1214001304810004c11f4001304970004c10fc001304e50004c124c0013043d0004c301c0013022d0004c2b3c001301ff0004c28440013020d0004c2764001304950004c2b6c0013023b0004c1f4c001302e90004c0acc001302e30004c06f4001309d70004c1e3400130c1f0004c12cc00130a7302614000e19da000380008000e159e000380018002600160009800780026002e000980048007e00ca001f81518007e135a02d48004c33b40013000f0004c002c001300010004c0024003f09ad000fc25e407290009867680026002e0009800780026001600098246800260c0e0009827b800260912000982428002609020009800180026092e0009821f8002609ca0009824980026087a0009810080026180e0009811680026000200098567800261422000981068002613b200098248800260f96000982798002605460009818e800260622000980258002608ee000984db8002613920009855b8002607f2000980048007e0f7a001f857c8007e0212001f823d8007e07d2001f83f58007e0aa2001f85438007e145a001f823f8007e121a001f851d8007e02de001f80cb8007e0906001f832d8007e0ef606b0800bc33b4002f000f000bc002c002f048d000bc181c002f04f7000bc1224002f0485000bc1204002f047d000bc11e4002f0003000bc125c002f043f000bc1394002f0493000bc10f4002f0201000bc301c002f022d000bc0004002f0acf000bc2844002f020d000bc2764002f0491000bc07f4002f0063000bc017c002f07b7000bc13c4002f02e1000bc0adc002f0293000bc0b54002f0477000bc26dc002f09c9000bc2adc002f07bd000bc3054002f0af9000bc1f1c002f047b000bc1fac002f0a87000bc0bb4002f01ef000bc12ac002f047f000bc065c002f0a3b000bc20a4002f0483000bc0b6c002f077b000bc32ec002f00b303d54003e19da000f80058003e091a000f80018003e03e6000f824b8003e087e000f82728003e0926000f821e8003e0402000f86038003e045a000f80008003e159e000f85088003e041a000f824a8003e0922000f80078005e002e001f80158007e00ca001f84cb8007e09e2001f81518007e08ee001f855b8007e15a6001f856c8007e17a6001f823d8007e0dee001f816d8007e08fe001f800f8012601c60049824180126090e004985c080126127a004980bb8012602760b82800bc33b4002f00170024c003c0093085b0024c082c0093000b0024c1234009306070024c000c009304970024c10fc009304e50024c124c0093043d0024c080400930c070024c08b4009300010024c2b3c00930a110024c08340093093b0024c1254009304910024c012c00930ad30024c2b64009309790024c2f4c009303c50024c0d3c009302e10024c12bc009303b30024c1924009303f90024c0024009304cd0024c007c009300b30024c121c009304830024c11fc0093047b0024c11dc009300490026c172c009b06550026c1e24009b09210026c0224009b013b0026c024c009b00a10026c152c009b063d0026c1f7c009b000d0026c0444009b08430026c224c011d004b86768012e0002004b824b8012e087e004b82728012e063e004b860a80c72002f0ced000bc003c002f000b000bc000c002f0201000bc0004002f0acf000bc089c002f0037000bc0a8c002f0065000b400de19da00378000800de15b2003784bc8200a002f0ced000bc003c002f085b000bc002c002f048d000bc181c002f0497000bc10fc002f04e5000bc124c002f043d000bc0804002f0c07000bc08b4002f0001000bc2b3c002f0a11000bc0834002f09d9000bc1254002f0491000bc0c74002f07cb000bc13cc002f02a3000bc1ef4002f0853000bc11dc002f0ab7000bc2a1c002f06f7000bc11ec002f0d25000bc07c4002f0125000bc11fc002f0075000bc14f4002f06a5000bc120c002f0173000bc121c002f0b13000bc2a54002f05ef000bc142c0c31) (ReplayFast.packedGroup 3 0x43d0003c301c000f022d0003c1fcc000f0acf0003c2844000f020d0003c001c00170b0d0005c1b74001702e70005c0a14001700610005c2b7c0017068f0005c0eec001703670005c0f1c001708530005c233c0795000786768001e0402000783f98001e0d02000782448001e090a000782408001e08fa0007823c8001e03fe000784ef8001e092e0007821f8001e09ca000782498001e087a000786038001e045a000785678001e1422000781068001e0016000780318001e000e000f80308003e0fde000f823b8003e13ae000f81718003e037a000f83478003e08f6000f84b78003e0966000f81728003e08fe000f82508003e0206000f82418003e195e000f82668121a00170ced0005c08040017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x984af8002612760009824a8002610a600098681800260012000b86b48002e07be000b80818002e0046000b81f48002e14e6000b82438002e0982000b83ce8002e0906000b837a8002e08fe000b83898002e0b86000b80db82022000f0ced0003c0804000f00010003c07fc000f00030003c277c000f04970003c10fc000f04e50003c124c000f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9810080026180e0009811680026092200098003800260006000980a1800260d42000982118002607ee000980008002603fe000984ef800260fe60009850880026041a) (ReplayFast.packedGroup 0 0x2619da000984ec80026092e0009821f8002609ca0009824980026087a))))))
def a18 : List (Nat × Nat) := [(1,0xe203f00e2021), (3,0xe203f005e021), (4,0xe203f01c207d03c8180042010), (27,0x1c407e03e014009d), (37,0x7101f809c03e01e00c001c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82578003e126e000f86828003e00ce000f810d82fba00130ced0004c0604001304230004c001c001301f30004c216c001300030004c197c001302210004c000400130acf0004c07fc00130a110004c0834001304970004c10fc001304930004c10f4001304e50004c1254001307bd0004c25e400130c0d0004c270c001301a50004c2a1c001309cb0004c181c001301f10004c0024001f0a5f0007c1f2c001f03df0007c1aac001f000f000bc005c003f0487000fc120c003f047f000fc11ec003f0931000fc2884003f0119000fc0044003f0a15000fc020c003f007f000fc024c003f0881048b4005e19da001780d28005e0922001784ec8005e0302001782118005e0a22001781fd8005e013a001782f78005e020207988007c33b4001f01810007c1244001f03fb0007c2844001f020d0007c2764001f04930007c019c001f01090007c2c6c001f009906b64002619da0009824480026090a000982408002608fa0009800080026034a000983de80026150e000980f88002609260009821e80026092e0009821f8002609ca00098606800260006000984e1800260922000984ec80026030200098211800260a220009842d80026041600098679800260cbe00098110800261422000981068002612be0009849d8002609fe0009824a8002608ee0009823d8002608fe0009824180026090e0009804e800260c560009810d800260202000982bc800260da60009809380026095a00098640800260f720009821d8002603ea000985d4800260f1609368003c33b4000f00030003c33cc000f065f0003c0004000f0a110003c1394000f04970003c1254000f04910003c001c001300090007c09f4001f0a6d0007c06f4001f01990007c2b7c001f03810007c0d8c001f01190007c1abc001f06950007c04140efd00098676800260416000985088002609ca0009824b80026092a00098248800260f7a000980d28002610a600098543800260516000980ca80026037a0009856f800260f7e000981c48002606da0009808c81a52000f0ced0003c000c000f00010003c2b3c000f01ff0003c2764000f095f0003c24ec000f04950003c124c000f04910003c108c000f01810003c1444000f00070004c1914001304890004c1214001304810004c11f4001304790004c0024001f094f0007c27dc001f01a30007c1f74001f06f10007c23f4001f027b0007c1a64001f04770007c1aac001f096f0007c11ec001f047f0007c120c001f04870007c1334001f0ae50007c223c001f04af0007c20140cd10009867680026000e00098322800260912000982428002609020009823e8002608f2000982488002613b2000980c08002608460009828880026000600098679800260002000985678002612be0009849d80026092a0009824980026006e000980048003e0d32000f80078005e0fba001783788005e11fa0017813d8005e08ee001783558005e12de0017823d8005e08fe001782418005e090e001782668005e15ca001784478005e095e00178402819a2001f0ced0007c2764001f01810007c1244001f00010007c2b3c001f00070007c0024001f06990007c000c001f0cf30007c00dc001f06450007c1224001f04850007c1204001f047d0007c108c001f05110007c216c001f0a110007c1394001f095f0007c24ec001f04970007c1254001f04930007c06f4001f0adf0007c003c002f0075000bc1c5c002f09cd000bc0c0c002f0361000bc11ec002f03df000bc1ae4002f096f000bc11fc002f0483000bc121c002f04cd000bc2b94002f088f000bc12bc002f080503344003e19da000f80c08003e1422000f81068003e12be000f849d8003e0926000f82488003e14c6000f85778003e0b96000f81ef8003e0f16000f823d8003e0076000f823f8003e090e04828004c33b400130a110004c1394001304970004c08e4001301bd0004c2b7c001302c50004c1c5c0575000786768001e0922000784ec8001e0302000782118001e0a220007842d8001e00060007832f8001e0442000780008001e159e000785088001e041a0007824b8001e087e000782498001e087a000782728001e12be0007849d8001e092a000783de8001e12f2000786068001e1386000780d28001e10a6000785438001e1396000780f88001e0912000783648001e090a000782408001e08fa0007823c8001e000e0009834c800260012000f83ee8003e0ca2000f83788003e11fa000f81448003e08ee000f823a8003e0d56000f84b68003e08f6000f83e78003e08fe000f806c8003e018e000f82418003e100a000f83308121a00130ced0004c0694001307bd0004c2a1c001304910004c2764001301810004c108c001305110004c07fc00130a110004c06f40013078d0004c0274001304870004c120c0013047f0004c11ec001308390004c1c5c0b95000786768001e08460007824a8001e10b6000785088001e041a000780c08001e03e2000783648001e0922000784ec8001e0a22000785678001e09ca0007824b8001e0dda000780de8001e15be000783c68001e114a0007838b80b0200070ced0001c000400070acf0001c07fc00070a110001c0804000707f30001c000c000f09df0003c001c0013000f0004c0024002f0b0d000bc0e6c002f01b701424003e19da000f83408003e0912000f82428003e0902000f823e8003e08f2000f80308003e0fde000f80db80b3a00130ced0004c001c001302010004c1fcc001300030004c1a04001304890004c1214001304810004c0004001301ff0004c277c001301fd0004c125c0013043f0004c1394001304930004c10f400130c070004c08b400130acf0004c2844001300090007c017c001f07b70007c0b74001f04670007c11dc001f09b70007c11ec001f01330007c11fc001f048702414002619da0009800380026000600098100800260fe60009800080026092e0009821f800261422000982728002600160009860a800260012000f81cc8003e036e02828005c33b4001702790005c06dc0721) (ReplayFast.packedGroup 3 0x1f84ec8007e0302001f82488007e0d32001f82118007e0a22001f84af8007e1276001f824a8007e0926001f81ef8007e0d56001f800b8007e131e001f823d8007e08fe001f82418007e090e001f82668007e111e001f83078007e095e001f8402827e2002f0ced000bc0604002f0491000bc0fec002f0a11000bc0834002f09d9000bc124c002f0067000bc0014002f0109000bc2c6c002f0523000bc0264002f006f029d4003e19da000f80048003e0c8a000f82448003e090a000f82408003e08fa000f80c08003e000e000f80008003e159e000f85088003e041a000f84ec8003e0922000f83e98003e008e000f83738003e08ee000f823d8003e08fe000f82418003e090e000f82668003e1a92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x485000bc1204002f047d000bc11e4002f0491000bc2764002f0181000bc108c002f0511000bc0fec002f085b000bc2844002f020d000bc24ec002f0497000bc1254002f001f000bc2e2c002f092f000bc019c002f0005000bc0424002f00170011c1cbc004705230011c0f8400470c890011c02440047082d0011c1d7c004700a503634007e19da) (ReplayFast.packedGroup 0 0xbc33b4002f0645000bc1224002f))))
def a19 : List (Nat × Nat) := [(1,0x7101f8021), (3,0x7101f807d038818005e010), (4,0xe203f01c207d03c81c40c002f), (5,0x3c01c00b1038018005c010), (7,0x1c407e02800fa079038818005e018), (11,0xe2038013807d03c81c40c002f0160080032011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7990015c24e4005701090015c11e4005700230015c11f400570d430015c12040057048902424005e19da001780008005e003e001780d18005e129e001785678005e002e0230800fc33b4003f0491000fc0fec003f0007000fc0614003f0003000fc33cc003f0001000fc07fc003f09d9000fc2844003f0037000fc007c005700cb0015c32cc005707990015c2614005701090015c008c00570d430015c1224005704850015c12040057047d0015c11e4005704b10015c07040de1002386768008e1422002384e38008e048e002380dd80912003f0ced000fc000c003f0cf3000fc00dc003f0001000fc2b3c003f0a11000fc1394003f0497000fc005c003f06e1000fc08c4003f01bd000fc2b7c003f05d9000fc1c5c0bad001786768005e0002001785678005e0fa6001780038005e0006001785088005e12760017824a8005e0012001780078005e0412001786a08005e167e001782448005e02be001782428005e0cd6001782408005e08fa0017823c8005e1032001780e081bb2001f0ced0007c1f4c001f0a110007c271c0039000986768002601ae000982488002613b2000980c2800260846000982888002610f6000981fd800261422000981068002612760009824a800260926000980848002614ea000982c2800261416000980ac8002602ba000980b080026144a00098591800260d7e000985758002610fa000981f8800260d5604c88003c33b4000f085b0003c082c000f00030003c33cc000f00010003c2b3c000f0a110003c0834000f04950003c124c000f04910003c001c001300090007c1264001f06070007c003c002f01a5000bc0734002f01a3000bc1774002f0b99000bc0b7c002f0a6d000bc12bc002f031b000bc0fe4002f04cd000bc121c002f0483000bc11fc002f047b000bc11dc002f0a39000bc005c003f0119000fc01d4003f0ce3000fc0044003f07b1000fc1ce4003f03b1000fc2854003f0a6f000fc020c003f0081000fc110c003f0445000fc2204003f0a5d000fc12a4003f0095033e4005e19da001780048005e0002001780078005e034a001780018005e19e60017824c8005e0c0e001782578005e099a001782438005e09060017823f8005e08f60017823b8005e1472001785678005e05be001780d18005e0636001781ef8005e0922001781fc8005e14da001781de8005e052e001780038005e03e60017842d8005e1422001781068005e092e0017824a8005e0702001784988005e0376001780338005e000a001785a18005e0d6a001785af8005e1886001780388005e00de001785f98005e154e001783118005e14660017839e8005e0146001780178005e0c3e00178200830e2001f0ced0007c000c001f0cf30007c0024001f04990007c181c001f00070007c216c001f065f0007c0004001f0acf0007c2844001f020d0007c125c001f043f0007c124c001f043d0007c1394001f04950007c1244001f0c070007c00dc001f022d0007c1194001f000f000bc2e64002f04af000bc0c6c002f04cd000bc121c002f0483000bc11fc002f047b000bc11dc002f0a39000bc005c003f098f000fc0464003f0075000fc2d34003f0011000fc1ec4003f050d000fc0ec4003f0a15000fc2554003f0083000fc220409cd001786768005e0932001783038005e095e001782668005e090e001782418005e08fe0017823d8005e08ee0017851c8005e006e0017818d8005e07be001785368005e0006001785cc8005e10b6001780008005e159e001785088005e041a0017824a8005e0922001780338005e1862001785a18005e0d6a001781d88005e16be001784aa8005e00de001782b68139a001f0ced0007c0004001f0acf0007c000c001f065f0007c0024001f04970007c10fc001f04e50007c124c001f043d0007c301c001f04650007c33cc001f00370007c001c001f0a110007c0834001f04950007c1ef4001f08530007c2a1c001f0abb0007c0c84001f01f10007c1884001f0ab90007c003c002f0119000bc0044002f0b79000bc2854002f008304404003e19da000f80048003e0006000f832f8003e0002000f84298003e1576000f83108003e099a000f82438003e0906000f823f8003e08f6000f823b8003e156e000f823a8003e1572000f83de8003e150e000f80f88003e19e6000f801b8003e0642000f82488003e159e000f824b8003e087e000f82728003e0926000f821e8003e180e000f82328003e07f2000f80038003e10b6000f85088003e041a000f824a8003e0712000f84988003e0376000f80338003e000a000f83aa8003e1686000f82af8003e1932000f835a8003e025e000f841d835b200130ced0004c001c0013085b0004c000c001300010004c07fc00130a110004c0834001309d90004c257c0013093b0004c1254001304910004c0fec001304230004c0604001305110004c0024001f000f000bc068c002f001f000bc1a64002f00170011c2884004701190011c01d400470d490011c121c004704830011c11fc0047047b0011c11dc004708330011c0f7c004700110011c232400470ba90011c202c0047064f0011c285400470bd90011c0f8c0047015f0011c03640047062f02644007e19da001f83228007e0912001f82428007e0902001f823e8007e0302001f85678007e1422001f81068007e13b2001f82488007e1812001f83e98007e0dce001f823b8007e08f6001f823f8007e0906001f82438007e099a001f86a48007e095e001f849b8007e1a0a001f80338007e04360bee8007c33b4001f00090007c1244001f09d90007c0604001f04230007c1444001f03fb0007c001c001f085b0007c000c001f0cf30007c2844001f020d0007c257c001f093b0007c1254001f00370007c003c003f0699000fc005c003f0a21000fc0464003f0075000fc3524003f0487000fc120c003f047f000fc11ec003f0477000fc1f2c003f03df000fc0044003f08c9000fc2ea4003f080b000fc193c003f0a15000fc2f64003f03e3000fc057c003f00d9000fc18bc0991) (ReplayFast.packedGroup 3 0x47b0015c04640057047f0015c198c005704830015c121c00570d4d0015c316c16dd001f86768007e0002001f80ff8007e1066001f801b81f2a00130ced0004c28440013020d0004c001c001301850004c005c00130c8d0004c1224001304850004c12040013047d0004c11e4001302190004c000c001300010004c2b3c001301ff0004c1f4c00130009000fc1f6c008d000986768002614220009810680026030a00098646800260912000982428002609020009823e800260846000980048007e126e001f808c8352a002f0ced000bc1244002f03fb000bc001c002f0185000bc000c002f0001000bc07fc002f09d9000bc007c002f094f000bc068c002f07dd000bc005c005700cb0015c32cc0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xced0004c001c001301850004c000c00130cf30004c28440013020d0004c27640013093b0004c1244001303fb0004c108c001305110004c005c001300bf0004c3234001304890004c1214001304810004c11f4001300090015c22d4005700cb0015c32cc005704210015c1e640057096f0015c0424005701010015c007c005704770015c24dc0057) (ReplayFast.packedGroup 0 0x13))))
def a20 : List (Nat × Nat) := [(3,0x3880fc03e81c40c002f), (4,0x3880fc03e81e40e202f), (7,0x38809801600a0030010), (15,0x5d00e203f01f001c), (17,0x174438809c01600a0038010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30006c33cc001b02210006c0004001b0acf0006c07fc001b09d90006c1244001b03fb0006c0604001b000d0015c00ac006b00cb001ac32cc006b0799001ac2614006b0109001ac0104006b0481001ac1214006b0489001ac350c006b07b3001ac2b640045002b8676800ae1422002b8009800ae035a002b800b800ae033200b6800bc33b4002f0237000bc24d40465001386768004e00260017811a8005e036602368006c33b4001b00070006c0884001b00010006c2844001b00090006c1224001b04850006c1204001b00410006c0534001b07dd0006c06b4001b01bd0006c06dc001b022501b74002619da0009824b80026087e0009824980026087a000982728002613960009860681912000f0ced0003c000c000f0cf30003c197c000f00010003c2844000f020d0003c24ec000f04950003c1244000f00070004c0614001300090006c1264001b06070006c13dc001b04890006c1214001b04810006c11f4001b04790006c005c001b03f90006c00d4001b00bf0006c00ac001b001f0006c11dc001b047b0006c11fc001b04830006c121c001b04cd0006c23e4001b06210006c21c4001b0ad90006c13cc001b0a430006c00dc001b09370006c0464001b00750006c2edc001b06630006c1c3c001b07cf0006c00bc001b07910006c1844001b0bdb0006c2e44001b000d001dc01fc142900378676800de10b600378508800de041a0037824a800de092200378002800de1a26003783cb800de109e0037803d8310a00570ced0015c00d4005700170015c001c005700030015c28440057020d0015c1254005703df0015c00ac006f0119001bc0044006f0a15001bc020c0acd002b8676800ae002e002b81ef800ae000e002b801a800ae017e002b8001800ae19e6002b8004800ae0932002b8303800ae09ee002b8244800ae090a002b8240800ae08fa002b80c2800ae0cbe002b8000800ae1422002b8106800ae1276002b8248800ae00560037849b800de12620037823d800de08fe00378241800de090e00378266800de0c16003784df800de0c42003783e4800de16d200378438800de08ea003785e3800de1792003782fe800de03de003781ea800de07ae00378256800de19be09c08015c33b4005700070015c035c005700170015c0f7c005700350015c02fc005704910015c0fe4005700030015c33cc005700090015c1264005701850015c197c005700010015c2b3c00570a110015c0834005704950015c124c005702070015c019c005700050015c2d5c0057002b001bc327c006f003b001bc00dc008f04870023c1734008f04830023c1704008f047f0023c11ec008f04770023c3264008f0bd50023c07c4008f0d0f0023c171c008f0a990023c2aa4008f01e30023c25b4008f00490023c0734008f0a6f0023c3514008f04370023c0794008f004d0023c086c008f04490023c011c00a3021d02964013619da004d858b8013609ca004d824b8013619ce004d84b48013603d6051a8024c33b4009301fd0024c000c009300010024c2b3c009304e50024c24ec009304930024c203c009305190024c07ec009301f70024c14dc0093005105154011e19da004782488011e00ce004785088011e041a0047824a8011e0a46004784618011e0f4a004780378011e0c4600478281816da007700fd001dc04840f4900378676800de142200378106800de127600378315800de006e003b8214800ee020a0a52801bc33b4006f08f9001bc1334006f0a11001bc0834006f0495001bc140c006f0619001bc1e04006f016702fb400d619da0035800b800d6000600358679800d600120035824c800d60c0e0035827b800d6091200358242800d609020035823e800d608f200358003800d60cbe00358000800d603fe00358508800d609ca0035824b800d6006a003784c2800de08ee0037823d800de08fe00378241800de090e00378266800de0c4200378438800de15b200378378800de14c6003780cc800de15be0037804280c12006b0ced001ac33cc006b0499001ac181c006b0185001ac216c006b0495001ac035c006b0035001bc0464006f0075001bc056c006f08c9001bc2734006f047b001bc11fc006f0483001bc121c006f0037001dc00ec008f06190023c21e4008f008d0023c058414e1003b8676800ee092a003b803a800ee0232003b806b800ee030a003b842d800ee1422003b8106800ee0926003b8248800ee028e003b82fb800ee0e52003b80ab800ee0cfa003b804a81d62006f093b001bc1254006f04cf001bc057c100d00358676800d60922003581fc800d619e60035824c800d60c0e0035827b800d6091200358242800d609020035823e800d6142200358106800d6127600358577800d600ce00358015800d61322003583ee800d6050e003584f8800d608ee003584b6800d619460035823d800d610fa0035823f800d6090600358243800d6099a0035864d800d6194200358090800d60a0600358330800d602ba059c8015c33b4005704910015c019c005703f90015c33cc005704990015c181c005704f70015c1224005704850015c12040057047d0015c28440057020d0015c24ec005705cb0015c0e1c00570a470015c11ec0057096d0015c328c0057047f0015c21f4005704830015c121c005704cd0015c326c00570ca10015c0484005705030015c19840057015d02ce4005e19da001780018005e19e6001780048005e0932001783038005e09ee001782448005e090a001782408005e08fa0017823c8005e000e001780c28005e0cbe001780008005e159e001785088005e041a001783e98005e056a001781488005e1492001781778005e08ee001783e38005e10520017856c8005e08f6001782778005e08fe001782418005e090e0017800b800ae0ca2002b805f800ae1a22002b849b800ae0232002b8477800ae07e60d4a800bc33b4002f07d3000bc11dc002f047b000bc11fc002f0483000bc121c002f0a11000bc1394002f0497000bc06f4002f0199000bc2b7c002f02c9000bc02140579) (ReplayFast.packedGroup 3 0x26e8023c33b4008f04990023c181c008f04f70023c1224008f04850023c1204008f00350023c0534008f0a110023c0834008f00470024c11dc0093047b0024c12d40093047f0024c06dc009304830024c27c400930ccd02434011e19da0047824c8011e0c0e0047827b8011e0912004782428011e09020047801a8011e029a004785088011e041a004783ee8011e036e004782e18011e052a004781a48011e08fe004783e48011e09060047823a8011e090e004784148333200770ced001dc284400770037001dc06dc0077027d001dc214c051500378676800de07420037842980e4a006b0ced001ac2844006b0d67001ac26dc006b05cb001ac26440fb9002b804f808fa001b0ced0006c001c001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x181001dc1244007703fb001dc28440077020d001dc276400770493001dc042400770b1b001dc025c0077009906b64003619da000d8003800360006000d8679800360cbe000d800080036159e000d8006800ee0932003b8303800ee09ee003b8244800ee090a003b8240800ee08fa003b823c800ee0056003b801d80126008e0049805580126161e) (ReplayFast.packedGroup 0 0x1dc33b40077))))
def a21 : List (Nat × Nat) := [(3,0x1c407e01f40e202f), (4,0x6b10e203c013e060), (6,0x1c407e01f40e2010), (9,0x16209801700b0030010), (11,0x71013009001700a0030010), (21,0x7101f009803c00b8030010), (26,0x6360e200b8058010), (27,0xe203e015c09f03f01e00c002e), (29,0x5d00e2027013007d03c81c4052011), (35,0x1c407c01e00c202e0100074032010), (38,0x7102000ff06f035013e08e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1190008c0044009f04830027c159c009f04870027c013c00c700830031c26fc00c708d504684018600c20063808c8014200c30ced0030c0f7c00c300d70030c02fc00c301850030c181c00c304f70030c122400c304850030c120400c30a110030c083400c3093b0030c125400c304910030c26dc00c3064d0030c11fc00c304830030c121c00c309bf0030c23e400c30b690030c256c00c3056f0030c16bc00c306230030c1aac00c300710030c056400c303f30030c168c00c305f703304017e19da005f805f8017e0932005f83038017e09ee005f82448017e090a005f82408017e08fa005f823c8017e159e005f85088017e041a005f83e98017e056a005f81488017e05a6005f85248017e136e005f84e48017e0f8e005f84d68017e1052005f808c8017e07d2005f8477813ba00830ced0020c2844008300370020c24d4008309ad0020c06cc00830041002fc012400bf0119002fc016400bf0051002fc0c6c00bf085301904016619da005981b18016610a6036c8028c33b400a300110028c284400a3020d0028c24ec00a30b3d0028c021c0f09004986768012607020049842980e2200830ced0020c2b3c008304970020c10fc008304930020c10f4008304e50020c119400830c0d016f400ee19da003b8006800ee000e003b8001800ee19e6003b8110800ee0002003b8567800ee1422003b8106800ee13b2003b849d800ee0922003b8211800ee0302003b8288800ee00760041843d80106017e0041802480106003e00418020801460902005182428014609120051827b801460cda0051863d801460f66005183338014606e2005184288014615b20051808080146041e0051846d801460196005183318014602ca0051846c817fa00930ced0024c00340093003b0024c02fc009304910024c2764009301810024c108c009305110024c001c009300030024c33cc009300010024c2b3c00930a110024c125400930cb30024c035c009307d30024c0104009304810024c1214009304890024c13dc0093066d0024c2d74009303710024c0564009301650024c156400930c770024c264c009309370024c1754009309350024c06cc0b75003b8676800ee0922003b84ec800ee0302003b8211800ee0a22003b81fd800ee001a003b8003800ee0006003b8679800ee0442003b8000800ee159e003b80ff800ee1422003b8106800ee092e003b821f800ee0926003b821e800ee09ca003b84af800ee1276003b824a800ee0012003b8244800ee090a003b8240800ee0082003b852f800ee003e003b80fe800ee07be003b8355800ee0076004984fe8012615da0049823f801260232004980088012609060049840580126090e0049802480146181a005184e1801460c0e0051830c801460bde005180808014607de0051841081b1200930ced0024c0464009309d90024c0604009304910024c1a64009304230024c0fec0093093b0024c243c0093088f0024c2b94009301010024c0fbc009308070024c20840b1d) (ReplayFast.packedGroup 4 0x3068017c33b4005f04910017c2764005f090d0017c1334005f04950017c01d4005f085b0017c2844005f020d0017c0f7c005f0ba90017c140c005f0c710017c14f4005f05af0017c17bc005f008b0017c00bc0b51003b8676800ee000a003b8246800ee1422003b824b800ee092a003b8248800ee0e62003b8008800ee037a003b836a800ee001a003b8116801ca00230ced0008c00040023027f0008c214c0519000d8676800360002000d81c18003610a6038a8003c33b4000f00050003c1234000f06070003c13dc000f04890003c1214000f04810003c11f4000f00010003c2b3c000f0a110003c1394000f04970003c1254000f02410003c1f4c000f01bd0003c0664000f0adf0003c1b54000f04b10003c12cc000f022d00394001619da000580018001600020005850880016041a0005824a8001609220005832f8001619e60005800380016001a0005801d800160932000583038001609ee0005824480016090a00058240800160082000580c28001600be0005800880016003e0005823b80016136e000584e48001608f60005825a800160232000581f480016000a004f823f8013e135a004f82418013e090e004f81948013e1936004f80a38013e14e6004f803c8013e0d3a004f81fa8013e168a004f80408013e0ae20ae68008c33b4002306070008c13dc002304890008c1214002304810008c28440023020d0008c1254002303df0008c0184002309c90008c27f400230aed0008c11fc0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b0020c0d3c008304af0020c210c00830a7902f0400ee19da003b80fb800ee0006003b8000800ee159e003b8508800ee041a003b8249800ee0922003b8429800ee1332003b81a9800ee03e2003b83aa8210a005f0ced0017c0004005f0acf0017c0b84005f085301784001e19da000780028001e091a000783038001e09ee000782448001e090a000782408001e08fa000780018001e00020007824b8001e087e000782498001e087a000782728001e000e002f801d800be139a002f8577800be08f6002f823f800be0906002f8243800be099a002f847c800be0c42002f8257800be0f7a002f8606800be034a002f8543800be045a002f83f5800be03e2002f80178010612f2004181278010615be) (ReplayFast.packedGroup 0 0x77))))
def a22 : List (Nat × Nat) := [(2,0xe203f00fa071), (3,0x7101f8079038818005e010), (6,0x7101f80ac03f01f00c002c), (8,0x7101f809003f01f00c0010), (23,0x3880fc03f01f00c0018), (29,0x381174038811c07e02600fc07c03001580a803801b80a404c02000e805c02200a), (36,0xe203e015809f03f01e00c002c), (40,0x7100d802d0148074032011), (44,0xe203e015009f03f01e00c0028)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1727 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1727 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1727 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1727 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1727 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1727 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1727 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1727 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1727 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1727 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1727 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1727 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1727 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1727 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1727 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1727 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1727 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1727 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1727 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1727 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1727 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1727 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1727 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1727 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1727 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1727 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1727 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1727 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1727 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1727 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1727 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1727 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1727 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1727 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1727 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1727 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1727 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1727 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1727 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1727 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1727 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1727 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1727 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1727 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1727 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1727 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1727 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1727 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1727 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1727 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1727 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1727 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1727 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1727 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1727 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1727 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1727 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1727 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1727 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1727 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1727 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1727 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1727 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1727 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1727 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1727 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1727 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1727 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1727 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1727 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1727 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1727 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1727 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1727 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1727 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1727 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1727 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1727 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1727 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1727 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1727 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1727 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1727 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1727 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1727 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1727 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1727 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1727 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1727 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1727 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1727 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1727 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1727 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1727 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1727 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1727 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1727 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1727 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1727 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1727 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1727 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1727 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1727 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1727 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1727 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1727 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1727 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1727 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1727 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1727 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1727 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1727 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 56, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1727 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<7224) : outRef i%2≠0 → outRef i/2<1727 ∧ newAt (outRef i/2)=i := by
  by_cases he0_56 : i<3584
  · by_cases he0_28 : i<1792
    · by_cases he0_14 : i<896
      · by_cases he0_7 : i<448
        · by_cases he0_3 : i<192
          · by_cases he0_1 : i<64
            · have h := routePg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases he1_2 : i<128
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases he3_5 : i<320
            · by_cases he3_4 : i<256
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
        · by_cases he7_10 : i<640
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
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
      · by_cases he14_21 : i<1344
        · by_cases he14_17 : i<1088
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
        · by_cases he21_24 : i<1536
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
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
    · by_cases he28_42 : i<2688
      · by_cases he28_35 : i<2240
        · by_cases he28_31 : i<1984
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
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
        · by_cases he35_38 : i<2432
          · by_cases he35_36 : i<2304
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
      · by_cases he42_49 : i<3136
        · by_cases he42_45 : i<2880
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
        · by_cases he49_52 : i<3328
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
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
  · by_cases he56_84 : i<5376
    · by_cases he56_70 : i<4480
      · by_cases he56_63 : i<4032
        · by_cases he56_59 : i<3776
          · by_cases he56_57 : i<3648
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
        · by_cases he63_66 : i<4224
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
      · by_cases he70_77 : i<4928
        · by_cases he70_73 : i<4672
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
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
        · by_cases he77_80 : i<5120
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
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
    · by_cases he84_98 : i<6272
      · by_cases he84_91 : i<5824
        · by_cases he84_87 : i<5568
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
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
        · by_cases he91_94 : i<6016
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
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
      · by_cases he98_105 : i<6720
        · by_cases he98_101 : i<6464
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
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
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
        · by_cases he105_109 : i<6976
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
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<7224 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<7224 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<7224 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<7224 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<7224 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<7224 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<7224 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<7224 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<7224 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<7224 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<7224 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<7224 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<7224 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<7224 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<7224 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<7224 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<7224 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<7224 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<7224 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<7224 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<7224 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<7224 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<7224 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<7224 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<7224 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<7224 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 63, newAt (1664+i.val)<7224 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1727) : newAt i<7224 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
