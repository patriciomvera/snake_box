import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x5ece3f182c98616985a52c445d224c057a2fc85ec17ac9532548588171091d87a21d386ea1d286e4a130b282c90b202c72830a0b86e081a05bc80e05b816d202823d0d8c237111c45705484491108441053414c0a882a10db43680d9c2990a582950904256092424202fc0bb050813f else 0x2ffcc004844c0642acc01301d0af42d622a3d64a1f3e04a194bc4a1c3df92ef88a620f875e1be1f647da1fbc826394081f48dc82319686343ca464440206431930f1318acff2887620e87e21eb875a1bd11721f78754f780b6c2d90b60f7187da1e987521bb3ca825b3920e4a05f4e42) else (if page < 3 then 0x588e1973090c2257b4c32308d5ee2cc0b3a2cbd5762ce169826cc9c1546c9bb596551a59c562819e466d19b151419c066f55b550e19d55d819ad512544466e55a556888b61fe10d443d11c84700b9952d061c10352c00ff529e23c88d622b888221187ee1ee87661c0315d0f03214c59 else 0x877d32f4cd2291892a23988c2226885a20187ce1de871968b5a31251491d250494e28689c2260892622f885620087ca1dd871517058b97305d490cd4385600437101c406d028560157f409973b3d00f3f3d255243d10f435c24f463d15723892222e88521ff87c61dc8710d245889627)) else (if page < 6 then (if page < 5 then 0x6441c456439c3d643190b70e59906619af66b918f669f5a776a2587d61e5a7f69e5a7861dd87661d59dc67659aa664999f663d86d61a58ea639544a514d6ea51516eb515d6ed5dd14555bb14585bb97755dda2958a4e273893223b88ca218880e1c88a522928a2224b8906231885e1f4 else 0x4980001496dbba6e75e5d7915e9d6a35df56a2ddf37a7da177a6da157a5d9a76691e18648de226485e166e25b4c6d8db6271ddb366dc1b6f7239b3e6d65c6e6bb5aee6bc5c3f6a11a887045a836a1dc106a09cea6a15c0f739da0367fdceb67f5ce973a19fc667999d6671c3b6669996) else (if page < 7 then 0x7505d4874e9d4474e5d438305ccb7329cc87325cd16f9dbe08235bde822a0b283715af582d6116c1561481c56166c22073828da20829206a52fd4c762c2052507143175c1d737d95fc07be9cdc4b6d2e64b7d2dc4cf133f4ce5cf673d13414ced33e4d0133a4cf5c2b47cd25a497525c else 0x3968e0334d4c342ceca24271082d1ed868111d43890ba026a0624108852218180f20438536044853a13f806e17b807217c85f613484e217884d617784e5fd37f75fd27f71fdf848a16e85b1f747dd9f7b7dd5f7e7d15f0d838e0e58399ede7b960ce7a01e847a1de86773ddcd84cdd3b))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x13e44f613d44f413cc4ee13b44eb13a84e813984ce13344cc13244c513104bf12cc4ae128c4a2128449f127449c126c49a125c4961244487812549b5ecd7b15eb57a25e7978e5e297775d7174a5d057365cad7145bc96c25ab96a15a3d66258d55814f1d37d4a75183439d02b3e20f4a else 0x23448cf22a88a7229489f2274897223488c222c889221888421fc87e21d886921a0867218c85d216884721087131c446fe1ba86e91b646d81af86b61558550153c54e1528546150853c14ec53914d453214bc528149c5261494524148c522148452014245081418505140c50113f04fb) else (if page < 11 then 0x2f54bd22f3cbce2f34bc22ea8ba42e8cba22e80b9f2e6cb862de0b702dbcb6d2db0b682d78b5c2d68b592d5cb522b18abe2ae8ab32ab4aa12a7ca9b2a68a992a60a972a54a942a48a8e2a30a7029aca632974a5428cca2d2420905240c902240490023e08ea23848d923608d623508d2 else 0x4f693d94f593d54f513d04f3d3ce4f313ca4f212ad47091bc420d07941a106541690524145050413904d412d04a3f88fe13f00fbf3ef8fbd3ef0fba3ee4fb83edcfb63e3ced93b4ced03b0cec13abcead3ab0eab3aa8ea83a9ce873a18e833a04e8039fce673674d973658d8f3630d75)) else (if page < 14 then (if page < 13 then 0x268120d1ed0e021ea137c1eb8dfd4a3d19d37e00f403ccdf235487a5038479f038079d1b086b41acc2a90a6c2980a4c13d033c0c102e0168051c0de03140ad8b562d15b6d6d35b495925645553540950153f14fb53e94f853a54e353893fb4fe93f94fdd3f04fa93e94f993de4f753dc else 0x7001dff704dffc705ddfb7ea9c1677e9fa47d3df4d77dd8a277c98a177c1c127039c0b68059f167ad9db675990f63e18eb63a18e361e186c61a18f061c98655c417875dfd77c3e1553d5cf14df5ca1725288d69c1ec965a1cbc7261c947242ca93722ca10114bc8b2640312f026a920f) else (if page < 15 then 0x44ac7c82a4483d0c3ce174a11396333139c44c111b70994305442103841615c841215b861e17378ae07a78aa162858206777fa066856a065855e155858e1588551cfd84ae115714a111843dc1c706e0fd844a10083f1ecc7495ecb7ef1d2c7b21fbb79d1caf7e9dcbc79cdcb579b5f61 else 0x24397195c857045595773014011e54297965e6d7785de93df570dfb94bb5f5f48297b05ea62cf8b2a2c68b162c48b0a2c38b062c08afe2be8af62bc8aea2b78ad62b28abe2ac0d817a500e09574e341b46b418dc82b09e66b4517883460cc82618bf31b89d71f1123a1f45e05700509e)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x5e518ca7839e0a6795ace5f68ce000ccb295f19e06321011d694979340010ec44f5ca5194d11e4d6cf4d0018d3835e09cf5d51a4c5cb50228b2175d26d40051f609e049ac7c72f9d9cf8434d4634f80131e1477d1e093494640f6f37b92044248feb3b90ce350cd2e9201d7835ba15d0 else 0x7cd5f9a5ed994e6c2db0c6c4e010804a0136acdaa86aa58de657ddd48201b1e6961a54777d7d97ab1ea684c50f101a467b4c0031c8b4924f49292626fa450e405006f4e39f524d0928a0fe1016693d7b84b188cc3ac4e8b11992a6414c40d3d213bb5be22cb5320eed21456df4fb13fc) else (if page < 19 then 0x62adfde7f55950701dbf668d9c3476ea0e70789b0d6c8202268e9a34717e023809a1457fcdb0e71558666c6d96177b1a6a69b204765dd97869adfa37e656a2738600f7fca0147fd5ff47199c6381fdc62652821659fdd0182b5d036aadacc781e0e87cc035276f597b65fd94b76e1f31 else 0x672e12766fdc3660a60fa6bb16187f5c19d1f0513c1ce128744987530568b270b59e8e40758df0764003043d58514b13a04d9935a102cccb36ecdd20d0020f082d2804a0528906581994e643ca0f403e5101440444bd61c44e513244cc3c810641ba06542f2077473a07603080c401a0)) else (if page < 22 then (if page < 21 then 0x55995673fb4ee657494354819094543164039cce745a401f30b8874874b89d458e924b1ee61200c660b4507c38c68dd4903728e152504e0b1d6d32e36e09190bc079204c82867b64156647546567d1288697a13b65a196b645dcb767c8c917f2dbab7fb942850a5e487ea5e1363519c7 else 0x68edef93988e781ccd891299039b5c78f8d0828121260e2d0075cf9a709c05e17dc3045bd873901f4609157002f01a9c760e65bf874dcdb40ad40d21cd17818b4c56e5bcd63b7e283f0578819f5a0c3f177a87d326fdb0f0f98c8c76dc1576cbd63c590d03d3fb0ee5424d434542d5d1) else (if page < 23 then 0x1dac426044c99e1590c9d1da83ce0a5c0db0ae0dd949480fb6901b2916855e372d9a66625c0d46fa0dc970c97704c6c0e86c98e195bdc41430b0adf08d62cc36d473569947c95c7ccdd4d581cb0f1ca9c4c60eee394ce523e085585b98233179dddd7b3d89830ace615bf82326425ca6 else 0x186dd7662584d030a867e6825f72309c151383942f3be8925658dec95009e702455e7a5db53f415444b971c1b5d14a44cf129486d7810a3c214906b5dad0887c790ee105895549983f926b440a10947d61f983e74d481f03824c52381868a0d28c4506f02b919942eb2c381172ff831f))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x5e2094c435dc6510f10d80ffdbf03081a5101c8f254ee4e5b6b7dac4796c39a5bf54675bec9582600dbc25d56af1d2cc951ee820336f89ae034411b062c7e407f8f563c541df07bc6103c59a49246c17618d54fe7439a433714dc40ac0efe44c43d4263924c06d52771d153210f78f37 else 0x66640fd0af95594ec1ee0557055969b8eb22440bdf2b4ca9d1a1c3e07c41ed48380d4f3540b4083857c3656215006fd3787f50e1d6b7860d1d517ac3c3912e5e08f240f1475c05dcc1f0f8c9b90f09eb2314cd0c32f615f06c215e4ee13b2305d28265c4397509c32c11d01692701c02) else (if page < 27 then 0x737dbff18ed22d48a5249074cd317781e8a1d3c33476513fd36e922f7f95b755dca11343a122c702010565b1df6658214f3c6d6f47fbc3b4018d83530647447fc03a94274c5e18443db50b80617bfd1ee85740d509c9aad78fd8f767c0afe539d0eb0a74686331dd79590602026d9ffe else 0x7509aa06ed090422450874151cd374518045f108db630d98160d98058351f67660d8031ac9d89842d80783d57ba320993949bd9ea7fb5110802d7f44b8911a06a01983d044127a4931117ecf4725889a50770e117a35bcd10187d215b56c51870d00345d7d33485f945148c6440853e3)) else (if page < 30 then (if page < 29 then 0x1f0cce9430cbfb45f059445800ec3c707cf7968985196007868287c234b8d33347d0983460d1e0290d1a45a8d193459a7651014448601fe83298b0c6d01e4e5f39ae76cdd7c75d91ebf80119b66045c75726804f1a119826e3509501c583e31c84a83a3180061196f58528d3069220c0 else 0xb081cf3ccc1502749cf215cc0e6270cf38272de604905c57723183d49f8bcb2b0c1ab09002c30a81a460390e0d6cb49be55d19f56fdd17b5159b2751210236e45a0d6e6d91c2cdc2b124f8f184914ffb86120415e65c2e5d9d2f34ecdc892f64bd14fcdd165b6a15274fc06401583e2) else (if page < 31 then 0x122d3fe65b9e8269741e64de97d78b24d1d60f11070604f22861405b446404a11e8c5c0fa093f06f841e24dc62925d02361080cba2bfcc4909cc96609c43a2268809549e858a06b90f2100421f0714be838481e00e485683d312f95c0ccc925bc76510b87bd6149efc3c5c1c7048c330 else (if page < 32 then 0x19d1ddc6ad14620c1d5df14a81e1792d0f4305867630e4827454d1587971b0a36356f12ff2027698d9052bf0f27132c6016821c564c19d2d1ebd24e3c84d344f15d2331d17715dbd3f574917015c08d32747465960cc1da15c5a134409a3d04691187acd7bd598c5ed614c5c05da9795 else 0x8b61938461182f267d87b5f7db1022d0a7a75805c22b64ae145adb4e51859c56e31bb80c6918225e97002c50b1f7ad0d1533dcf393cd211a518d46817f450d40b902d))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x5bdd4c2ce48065d306956eb46331504ff3354236067d904307883d807a09c859187d48d809c96821850810a05b4128969809024b065cc1c123203d336d38071a498d5d8566c47645396d886628d8236010fa3600f663600e558906245bfd3de9eda512d0ed00049c211809ab80a0f79 else 0x61398a01a5909632099793204d57501c6134589cea253053a8d823608d823606264a1313e8d338d81141130e3605f306080f0128530fe3600ffce5621f546a7b0d1c93dec6286ae9c778d81db6769a3601ff44023a4dd401831cec0298e5b8d80f3619de36033ec5c162e9d8f1835134) else (if page < 3 then 0x8d823608d819728d823608d823608d8204b25dcab5084d3278d806978d8045f8d823608d823608d8236015a9db98d823608d811c88d823608d823606a4e3608d800ab8d823608d806145334f67021a36080946637d59073049899c7e52205704052819714b28d818456a9dab17a05176 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d8148d8d823608d823608d823608d823608d8236047054658d823608d823608d823608d823608d823608d823608d823608d823606c5e1c58d809a9155a360)) else (if page < 6 then (if page < 5 then 0x8d823603d5636035763608d8236012a23608d823608d823608d81cd18d823608d823608d823608d823608d823608d823608d823608d8236012923608d823608d823608d814048d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d805a58d823608d823608d823608d800348d823608d823608d823608d823608d823608d823608d823608d823608d818a68d8099b8d8027f8d82360) else (if page < 7 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x8d823608d823608d811cb8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360) else (if page < 11 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360127a3608d823608d823608d823608d82360734e3608d823608d823608d823608d823608d82360)) else (if page < 14 then (if page < 13 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360) else (if page < 15 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360) else (if page < 19 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360)) else (if page < 22 then (if page < 21 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360) else (if page < 23 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360) else (if page < 27 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360)) else (if page < 30 then (if page < 29 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360) else (if page < 31 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else (if page < 32 then 0x8d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360 else 0x8d823608d8236047623608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d823608d82360))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x6e029013801f701780a404f84082021008e1020808403384042019008c101080640238408202100ee101080740238404201d00cc201d00c80470810404201fc202100f80460808403e011c202100f80660808403e0198403e019008c201f00e8046100f80740331f08ec7c2331f088c742331d088db01d807c0376c03e01b005f601f00d802ed807403600bec03a01b005db00f8074037d807c03a01b8c8446b80dc03e017dc03e017003d701b806402f5c032017003ee01900b801f700f806402f4402200f004d1008803c01b10078034013880bc02200f9e02f00f803ef00f803c00f3c05e011007cf00f804401f7807c02200fbc02200f003fc02200f003de011007802fe011007802e680b402200d9a01d0088036d00e804401b6807401a00b9a011006802ed0088034017080640220099202900c8026480a4022009a4032011004d2019004801720110048016900c802400f48044012007,0xacf0aa20a750a470a1909eb09bd098f09610933090608d808aa087c084e082007f307c607990783076d07570741072b06fd06cf06a206740647061905ec05d605a8057b054d051f04f204c504970469043d041003e203b503870359032c02ff02d302a6027a024c021e01f101c401960169013c010e00e000b30086005a002d0000) else (0xfc06e02f00ffe03b017807ff80fc076037fc07603700ffe03b01b80be080fc05e01f8203f01b807e080fc06e02f8203f01d80be7612f9d02e80f403e01e00ec06402abb03d80ec0377607b01d80aeec07602b00ddd81ec07a03bbb01e80ec0377603d01d80aeec07e03d01dcdc25f37094cdc23337088cd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e03200b5b81dc06e017b703b80dc04f6e037013805edc0ee03f01bdb80e406e017e20410188047880c4052011e204101880a7880c405a011e204101880b6080c405a011e20310178047880c405e029c405e029008f101880bc05b2f096cbc2532f08fcbc23b2f08ccbc223780ac04e00f96847e5a119d603b01780afb01780ac017d80b405600bbc05a02b005f602f01680ae5211f94847652119948447881a4062029d20290128027f01b80bc04f9c06e02f013ee02f013801f380dc052027,0xac00a930a660a380a0b09de09b0098209540926091008ac087d084e081f07f007c107920763074d07370721070b06a7064305df05b005810552052304f404c60498046a043c040e03e003b2038403570329031302fd02e702d102bb02a502780262024c021e01f101c40197016a0154013e0128011200e400b60089005b002e0000)) else (if page < 3 then (0x6102f81640a35f084ff02f813c03f7c0b604f00fff02f816c09ffc0c205f00fe102f813c03ffc0c205f027fd02e813403bf40c205d00ee102e813403bf40c205d026e102e816c03bf40c205d02df902c8124033e40c205900cf90308164093e40b205500cf903081640abe40b2057024f903081640af020710308147881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204dc205102681278814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781369e12fa7847e9c06e02f014009e04a023003a9c0ce03701780a004f025003b3c0be04f007e7814409e00fb604f025802ed813c09a04bae04f023801f140aa045002e2815409a045c5024811400b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0070020a0030010004101e00e0060020,0xbab0b7d0b670b390b0b0add0aaf0a810a530a2509f709c9099b096d093f091108e308b508870859082b07fd07ce07a007720744071606e806ba068c065e0630060205d405a60578054a051c04ee04d804c2045e03fa03cb039c036e0340031202e302b4028502560240022a021401fe01e801d201bc01a60190012c00c800640000) else (0xbe8467e81ec0d603bfe07d03d80eef2171bc8506f2137bc84bef212dbc84a6f211fbc8476f2119bc8446040f206902cf903b81d40b3fc0ee06701bf903b815c06fe40ee06701bff03c81dc06f710b0dc429f710a4dc428371097dc42537108fdc423b7108cdc4223c40da069018f103681a40a30207103781a6040fe071037f1037813c05ffc0e206f017ff03881bc09fc40de067017fd036813405bc40da04d016fd03881b405bf40e206d026fd03681ac09bc40da06b016fd03881b40d7e40d2049014f10348124053e40e2069014f903881a4093e40d2065014f10348194053e40e2069032f9034819c053c40d2067014f903881a40cf610a0d8425f61094d8423f6108ed8423361088e102c8144043840ba059028c081840be051,0x8e408ce08a00872085c08460830081a080407ee07d807c207ac079607670739070b06dd06af0681066b0655063f0629061305fd05e705d105bb05a505770549051a04eb04bd048f04610433040503d703a9037b034d031f02f102c3029502670239020b01dd01af018101530125010f00f900e300cd00b700a1008b005d002f0000))) else (if page < 6 then (if page < 5 then (0x6b82dc12e087d705b827c12fae09f04b821f5c16e09904beb826412e087b704c825c10f6e09f04c825ec4142091044d0824411a089cf057827c11f9e09f048823f3c12208f043d882b412208da104e824411b9a0ad04e82373415a08d042d6827411a085cd056824411b9a09d0488236b413a091046e6824411a085ad048823410b3a0910468216b413a08d045d6824411a08be906482a4113620a9048822724152099044e48264122089a904c822410b32091044821724132089043cc8244112087810388184083020790388106040f2071030c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81c40830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e81c6fe179bf85c6fe14fbf8506fe137bf84befe129bf847efe111be85e6fa171be8586fa141be84eefa12fbe84a6fa11d,0xa1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c031d02ee02bf029002610232020301d401a501760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xf705c82dc06f720b704b80dee416e0a701bf882c415a091b105682a4123820b105782a6c415e0ad054f782c415e0abed056829411bda0b10568296b41560a5046d882b41560a5eb05d82bc157760af055822fac1760ad055dd82b415608bbb05782b4157720b10548227a41520a5044dc82c41520a7e705b829c10fce0b7057829edc15e0a7043db82bc1520a7e10608284123820a104c82478414209d048e0828413a091c105082741334209d04c82478414209f048e0828413e091e1050827c1334209f04c82468413e09d048d0827c13a0999f04d825c11f4209f04b823e8413e09b047d0827c136097dd04e825411bba0a104e82377414209d04ad0827412a08ddd04e826c11bba09d04d825674136095046ee828413a09ba104e826c11b4209d04d82568413e09d04ded82ec13608bbb04f826c117b60bb04e826eec13a09b045ed827c13a09bbb04f82741373e09d04d822f64142099044dc8284132089d904c825c113720a104c825e84132097044cc825c12a089,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x7e83741aa09dfd070837413bc20dd0668277f41ba0db04eee836c19a09de106e836c13bc20dd06d8337e41b20c904cf08364192099d906a8324133b20d70648267841b20d704cf883841a2091f10688324123e20e106883274419e0c9048f8834419e0c9e1068833c19bfe0ef06f833f781a00cf065031811c04eef067823c09fde0cf063813fbc19e0c7047f7833c19604fef067832c18fde0d1067813fbc1a20cf047f7834419e0c7ef068833c197b60cf065822fac1b60cf065eb833c1920c7e5062821408bca0d50628117941920c5042f283341920c5c105f02f01700b00500102000c105f02f01700b00207f82fc16e09fff05f82ec13ffe0bf05d82dffc1820bf05de082fc1760affa05f02f01760b2055026af81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05e02ec1640aa04d00ebec17609b01dfd82ec15603bbb055826c077f60bb055826eec1660ab04dfd82fc17603bbf05d826c0777e0bb05580efec17a0bb01dde82ec13603bbd05d82ac077ec0be05c02dc1640a604b7b02f81700b7059025806dee0b704b80dfdc16e0a701bdf82dc14e037,0xd470d180ce90cba0c8b0c5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a860a570a2809f909ca09740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b30684062e05d705a80579054a051b04ec0496044003ea0394033e030f02e002b102820253022401f501c601970168013900e3008d005e002f0000) else (0x14e027a5012d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c3801e1400b0107e83c41c30107e83e41e30107f83841830107f83e41830107f83e41c30107f83f41830107f83f41c3fe0f7077837ffc1f60ef05fff83ec1ee0ef8083fc1de0bf8083fc1ee0ef8083fc1f60effd07a83b41bb0107e83d41bb0107e83d41dbfa0fb0768377f41f60f5076c041fa0fb06eff83ec1b60bbff07d83ac177fa0fb06d82eff41f60eb05dff83f41f60bbf907b83a41b30107c83dc1d3f20f707a83a7dc1ce0d705bff83dc1ae0b7ff07b839c16ff20f706b82dffc1f20f705bc041e20e9058ff83bc19e0afff077839c19ffe0ef075833ffc1e20ef067fe83b41ca0adfd07883b415bfa0ed0758337e41d20c9054f883a41ca0a9f9074839c153e20e907382a6020e106c8287841ba0d9050c041fa0e106efe837419a09d,0xa310a1c0a0709f209dd09c809b3099e09890974095f094a09350920090b08f608e108b108810851082107f107c1079107620733070406d406a406740645061505e505b605870557052804f904ca049b046c043d040d03de03af03800351032202f302c3029402650236020701d801a9017a014b011c00ed00be008e005f002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3c015809003800b00219c0ac0480138058010cc056024009802c0086402b012004801600430015809002000b0021f80a804801f0050010f805402400f00280087802a012007001400438015009003000a0021980a80480130050010c005402400800280087f027812007e00f0043f013c09003e0078021f009e04801e003c010f004f02400e001e00864027812004800f00430013c09002000780215809e04800b003c010f004e02400e001c00860027012004000e0043f813009003f0060021f809804801f0030010f804c02400f001800878026012007000c0043381300900270060021980980480130030010c804c024009001800860026012004000c0042b013009001600600215009804800a00300109c04c02400380180087c02400f0013008714189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902cea8157440a39a04dbf01fde80f6e407362031af017d680b6ac05752029,0xbb60b6d0b240adb0a920a490a0009b7096e092508dc0893084a080107b8076f072606dd0694064b060205b90570052704de0495044c040303ba0371032802df02a3028d02770261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x67030013004e0200063201800980240100031e00ae04c01c005c018cc057026009802e00c6002b81300400170063e015809803c00b0031e00ac04c01c0058018c0056026008002c00c7c02a01300780140062a01300730140063c015009803800a0031c00a804c0180050018c8054026009002800c6002a01300400140062b815009801700a0031580a804c00b0050018c004c0100046018f804f02600f001e00c4f02600e601e00c78027813007000f00632013c09802400780315c09e04c00b803c018a804f026005001e00c78027013007000e0063201380980240070031f00c003c0100027c00c00300100027f00ae03c00b8027f00a803c00a0027e00a803800a0027f009e03c0078027e009e0380078027f009803c00600273c09800f0060027fc0f804801f80f0010fe07802400fc0700087e03c012007c0380043e01e009003c01c0021fc0e004801f80c0010f007002400e00600087e033812007c0270043f019809003e0130021f00cc04801e0098010f006602400e004c0087e032012007c0240043c01900900380120021980c80480130090010fe06002400fc0400087e030012007c0200043e018009003c0100021800900398100021e00c004801c0080010e006002400c004000867030012004e0200043301800900260100021900c00480120080010fc05702400f802e0087c02b81200780170043c015c09003800b8021c00ae048018005c010cc057024009802e0086002b81200400170043f015809003e00b0021f00ac04801e0058010,0x1197114e110510bc1073102a0fe10f980f4f0f060eca0e810e380def0da60d5d0d140cd80c8f0c530c0a0bc10b780b2f0ae60a9d0a610a2509e909ad0971093508f908bd0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 11 then (0xfc07c02780f807800f7c02780f007300f7f03c013c07e038007bf01e009e03e01c003df00f004f01e00e001ef007002780e006000f78032013c070024007bf818009e03f010003df80c004f01f008001ef806002780f004000f78030013c070020007b8018009e030010003d900c004f012008001ec805b027809003600f6002b813c040017007bf015809e03e00b003df00ac04f01e005801ef005602780e002c00f7002b013c060016007b0015809e02000b003df80a804f01f005001ef805402780f002800f7802a013c070014007b8015009e03000a003d980a804f013005001eae054027805c02800f7c03c01380780380073f81c009c03f0180039e00e004e01c00c001cf006702700e004e00e7803301380700260073c019009c03801200399c0c804e013809001cfe06002700fc04000e7e030013807c0200073e018009c03c01000398009c0398100039e00c004e01c008001ce006002700c004000e67030013804e02000732018009c0240100039f00ba04e01e007401cf005d02700e003a00e7802b813807001700730015c09c02000b8039e00ac04e01c005801cc0056027008002c00e7802a01380700140073c013c09c03800780398009e04e010003c01cfc07c02600f807800c7c02600f007300c7f03c013007e0380063f01e009803e01c0031f00f004c01e00e0018f004c01cc0e0018f007002600e006000c7c03301300780260063c01900980380120031fc0c004c01f8080018fc06002600f804000c7c03001300780200063c01800980380100031c00c004c0180080018,0x120c11c31187113e10f510ac1063101a0fd10f880f3f0ef60ead0e640e1b0dd20d890d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094208f908b00867081e07d507990750070706be0675062c05e3059a0551050804bf0476042d03e4039b035f031602cd0284024801ff01b6016d012400db009200490000) else (0x1e00ce06001c009c040e006703000c004e0207e033018007c0260103e01980c003c0130081e00cc06001c0098040fe06403000fc0480207e032018007c0240103e01900c003c0120081e00c806001c0090040e006403000c004802066032018004c0240103c01900ba0380120075e00cc05b01c0098036f006402d80e004801b7c03c015c07803800bbc01c00ae038018005df80cc05701f009802ef006602b80e004c01766032015c04c02400bbf81800ae03f010005df80c005701f008002ef806002b80f004001778030015c07002000bb801800ae030010005d980c0057013008002ec806002b80900400177e03c015807c03800b3e01e00ac03c01c00599c0c8056013809002ccc06402b00980480167f030015807e02000b3f01800ac03e0100059f00c005601e008002cf006002b00e004001670030015806002000b3381800ac0270100059980c0056013008002cc806002b00900400166002b815804001700b3f01e00a803e01c0051f00e005401e00c0028f007002a00e006001478033015007002600a3801980a80300130051f80c005401f0080028f806002a00f00400146002a00e604001478030015007002000a3801800a80300100051980c00540130080028c806002a00900400147e02b815007c01700a3e015c0a803c00b8051c00ae054018005c028cc05702a009802e0146402b815004801700a30015c0a802000b8051800ac0540100058028fe06601f8098023f806401e0090023f006401c0090023f806001e0080023e00600180080023f805701e005c023,0x11e5119c1153110a10c11078102f0fe60f9d0f540f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08c5087c083307ea07a10758070f06c6067d063405eb05a20559051004c7048b044203f903b00367031e02d5028c024301fa01b10168012c00f000b40078003c0000))) else (if page < 14 then (if page < 13 then (0x7203700cc101c80dfa8057a8096500af501efa015f404be80e7b01b80cf280b404b6809400b4809400b680a404b3808ea807402bd00a8016a806402b900a8017a01900aec0277009d40275803c01758034017b006802fc01a00bf004801e2803400b2802400ba009002cc00f600798016c00bc00bd00e5bc58e07f80f807001f00f0060fc07803800f80700307c03c01c00780380183f01e00ce03e01c009df00f006701e00e004efc07003300f80600267f03c019007e0380123f01e00c803e01c0091fc0e006401f80c0048fc07003200f80600247c03801900780300123c01c00c80380180091f00cc06401e0098048e006603200c004c02467033019004e0260123f81f80c003f01f0081fc0f806001f80f0040fc07c03000f80780207e03000f80730207c03c01800780380103f01c00c003e0180081f00e006001e00c0040f007003000e00600207f033818007e0270103f019c0c003e0138081f00ce06001e009c040,0xb2f0b0f0aee0ada0ac60ab30a9f0a8c0a790a660a460a250a0509e509c509b209910972095109320913090108ef08dd08bd089d087e086008420821080107e307d107c007ae079d078d0775075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01ff01b6016d012400db009200490000) else (0x1e80bc05c02c8148094f5052d28257d417b7a095bd052fa82e6e412b720a5bd05cde82cee4167ca0ad052d6829410bca0a9052d4829410b5a0a9052ea827412baa09904ace826412b5609b045e5823c1173608f045cd82341171e08d045d3825c10f2e08f043d3822410f2e089043c7822410f2a08d042ca822410b1a089042c5821e2c10b0e085fa075032fd03c81d7d81cfb81cf681ac057b40d604bf606d035f7033811fb81bc0cfdc0d2067f605b00dfb02f816ec815402bd40b2055e6013b6013ae013aa013fa03d00efd02080f6080f403b0407a02dfa03d01dfa03b00efa03b016c101e80efc80e4033e4072037,0x785073c0727071206fd06e806d306be06a90694067f066a06550633061105ef05cd05ab0589056705450523050104df04bd049b047904570435041303f103cf03ad038b03760361034c032b030a02f602e202c102a0027f025e023d021c01fb01da01b9019801840170015c01480127010600e500c400a300830063004200210000)) else (if page < 15 then (0x5c00f207103701a00c20500184780bc03e010007c034016d9060027013207802401000399c0c0050827c09c04000e0062000c205c02c014007802000e80500192e03700f806002f015009af007903b01d00e205801c5f80fe07a03b01b80bc03eb001e40e206102f01600a0020bf02000fe07a03b017807d7004001c40d806802800c2e008003881b80d804f02680c37817c0a004f826812dc20c105f02f01700b002071409a049f50728357f41ea0d5fd07a8397e41ea0d5f907a8397f41f20f5fb07783afbc1ce0a7ef073831fa41ce0a7f7074839fbc1d20e7f50728317b41ca0a5ed0728317d41da0e5e90728317d41d20e5ed0748397ac1cfd60e5e7072ee836c137f60dd06dfb837c1afb20d704bfb83641afbe0d906bee835412bb20d504aee83641abb60d7db06aeb8357f417a0adbd05682770417a0adfd05e82eef417609dbd05d82b70417a0bbf905c82a6e4152099f906082e704172099c105c82a6e416e099b905b82a7041720b7,0xb6f0b0b0ab40a5109ee0971091a08c3086c080807b1075a06f606ad06570634061205f005ce05ac058a056805460524050204e004be049c047a04580436041403f203d003ae03990384036f034d032b030902e702c502a30281025f023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0xb5057f04c0063a01c541d40e6035019b961c5c1cc066e2c6ed0720193581a1c19804ceac74107801c2aa022810800a0025540450218014006d1065d0640123b483f01f007c03c76b07c01e3b41cfc1e4072eae0f203971409c040e2830009dc405d710075c405b71006ddac1fc07eed60fc03e714376ed8358eb0344eae343e8832fe8632ee8632fe5e31be5c31ae362fde342fcdfa2e9df82e8da62bfcc024cc9822ec5c21ac341fcff03d1b4811800ced20fe07e01f80f955010c08400300128013606002d8082037018009803e019bf02000fe07a03b013c07d1003881840520200088038011dc0bb05802bc14c08ee606b032018e0868003f01c20de06d03601a80d00664e80f403e01e00ec05401aee05f02c015e0a60476082f81780b804080c7f81e00ef075039819dc507283378a0e5064e7027812008f045021a800c0040010407c0300104780b205701f008003e01ab082000f207602c0080032016c105b810406f1e02f016c07c03b010007c02dea0e805802a414de80c105d82dc148094b802000e2068030813c06002f,0xc800c4e0c020bd00b9e0b6c0b3a0afb0abc0a8a0a4b0a2609f409cf09ac09890973095d09470931090c08e708cf08b7089f0887086f0857083f0827080f07f707df07c707af0797077f0767074f0737072006fc06bd067e060005a9054504fc04c0044f03f803af0366031d02fa02d7028e023701e0017c014d00e900ad00640000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x7141f80f806603200f8078d604f026012e086ee074039c1ae0cf05b829bb41d60be05802bc14d760b705802bc14c08e045f702f815e0aa053023b301380900468228109c00de06002f813e09c04d026012c020aa800a0030012700f403ba00cc050027012208e04502201099e0be05802bc1540a6a003000e204101f00f0070020aa8085005001af01600ad0550290119dac2020c103e01e2e008003881b809e04d01800b6800c0040010407c03b01c00c3c01d00c005c02b81580a90530290061fa0d505e02e01640a404cdc010007103701ac09a030008dc010007103701a009a030be02000fa07403601700792c038819407803001680aa700b8044012008003c0140060027e03901bc0d4066032013805c0229701b807c030017808f8813608f015c070026010007c035d58e2e0e503f81c40dfaa0cd05e028013a08ceac70307201e40e206a034f5638183900e206d03300b7761abfa084041e40c103f01c80e17803e81e40e204900ccc0160088024010006802800c0048003f81e80ec06e01f00e006e032013005bd01b807c03c01d80c005e02a013006be81e80f207603881b00b003c01c4001fc0f407602f00f804001f00d005a800c00400104078037010007fa81b40ce065822bf81f00f7073035aa207203501980c80228781c80d4066032008a1e022009002800c004bc81d007803801900900292903a00f007003201200528207401e00e006402400a7a03a505f02f007c03ce906f60b20196f435105500ab5019382900498d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051930bf4140020cbc63506001032f18d417403abf05a609600b4c107b03d00ec074e046ed0700183581a1c19c04e,0x138f133812fc12a6125d120711be117510f810c610a510350fec0f880f560f0d0ece0e6a0e060d890d330ccf0c780c210bca0b5b0aec0aa20a3109e5099c094308ea08d20879082f07c0073606ba064b05ce056a052e04f204a8045e041403bd0366030f02c402930262023101ff01cd019b01690138010600d400a3006400320000) else (0x8003c41dc0ec06802c2000f907a03a01b00b8c804c02401120860426c02e014009904a02230014209e04e0260121c00a104f0270130090e0060028413c09c0484001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817dbc0be050027c12c08ebe050027c1340960476f028013e09a04b023b1814c096047022010f700b00548298148088e805c02c01520a60527c03c01d20e60720323c01a20ce0660320121d80bc05802b414808cec05e02b41540a40467602f01600ad0550292b01380900468228109e00ed07503901980acf207783a41c80ab8003f41f40ec06e65e31a850018008001f00f0070030aa801f008803c009e00cc06401840a2011bf02000fe076030816c07c03b8e00ec03e01d00c8033a01c0ef008003c81d00e206701bde0100079038819c0b0037e282dc06fb00b8050026412c094b604800d8021d58e0617007202000e206e028012408202daa802f00f803c0090007f03d01c40dc06c03401780a003ee202cf8a0bb01dde010007d03c81d80d0038c002080f807803801800bc054026010003bab1c0c0e206d033011405bea0dc0500274119900a804c022410c084e0066032017406001d66032017409801d00638a0cc06403001500400147141980c805702a005c028c004f024009e040017803f301900c005d0100075c506603201800ae02000ba5c03e01b80c005e02a014803bab1c0c1c807903501a4053c402080ffa01bb40d4066032702358f1018a0459701b807c03701800bc054029b5009c04c0070031c507e03801980c803e01838a0e006603201800600207141f80cc06403000f8040,0x1290124611fc11b3116a112110d8108f10450ffb0fb10f680f1f0ed60e8d0e440dfb0db20d690d200cd70c8e0c450bfc0bc00b830b100ad10a880a2409da09c2096b091408f108a8087907ec07ad0730071a06f706a0061605bd0581053804ef04a6044f03f803a203590302029e0245022201e301cb01a80144010500ae00570000)) else (if page < 19 then (0x3141780b005682a810b0007e83e81e80ec05dc001fa0f407603701776e0a004e826412c088f406e03601aa0c404a6e02f014009d04d02537017809d04d0250119ec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d08c016004001900b0023801800a104e0260121e00e006883381900908083f01f00f00700303701780a004e8250119780a004e826812808cf806002e416c0a804c4041fc0f807803801810107f03f01f00f00604041fc0fc07c03c01c10007e83d01d80dc05e70030014209e04c0243801800a104f0270131880a404a0230110085f006002c415c0a80487402e01520a60520223d01d80e80728310149d80d0066832818808cec06e034019a0c40467603701a00cd0650313601a00c90630310111d00d00648318188088ec06e03341940c40464001f20f607a03a0171f20f607a03a01b00b8be02000fa07a0360173e81bc0dc06d8328135fe0fa07b03b81bc0befd07d03d01d80dc05e4001fe0fa07b03b817d0007e83e81e80ec05e4001fa0fa07a0370179f00e006c83581a8098f806c83581a80c804c7c03801b20d606a0323801b20d606a0320131700a004c82581280889401a00600290130022f008003c81d80d0058e006e83681a80cc04e7e03801ba0da06a0333f01c00dd06a0330139bc0be04f826812c08ebe05802bc1540a60477702f81600af055029a000f107703b01d00d0f107703b01d00d00584b00d803001680a80190007083781b80d80507403601a00c90620223a01b00d00648318111b00b804c82581280888003841bc0d80680282000f107603a01a00b0,0x1256120d11c31179113010e7109e1055100c0fc20f780f2e0ee50e9c0e520e090dc00d770d2d0ce30c990c4f0c060bbd0b740b2b0ae20a990a500a0709be0975092c08e308990850080607bd0774072b06e10697064d060405bb0572052904e00496044c040303ba0371032802df0296024c020301b9016f012600dd0094004a0000) else (0xea05d02b815608afe07e03ec1d40dada04f027013608ad605b0278130097d404e026012a084fc07c03d41c80d4df04c025c11fc4067813e000ff07e83d01b80bbc0028010407c03c01c00c004001100600230010007903b016008203e01e00800320168003c41dc0e8068030015c0a804800c23004901c008003201600a5e010007903b01c40ca038b802000e206c034013c06118030815c06e02000c8052300370100064028011003df010007d03a016c07601d9701b807c0300178098017fe0ec075833c1940bb0555f00fa07a03a01c40c202dcf064829812c08e044021e3005801c006402c014004420090028008002400c00487013803c010007802800d5e03f01800be05a02b013aa006002881380980480085f810007f03d01d80dc03ebe02000fa07a03a01b00797c03e81e80e806c02e00f25c06e01f00c005e02600758010006102e01600a00209401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900117803c81d80e806802c00e2f008003c81d00d005801c5e010007903b01d00d003888014004001100700300111002800c002200e0060022fc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260074b80dc03001780a804c00eb801c40dc06c03401400617004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a00323805c01e008003a0140064400a00300100044018008,0x1540150414c8148c1450141413d813a91386133c12b2122811aa115310fc10a5104e0ff70fa00f490ef30e9c0e460def0d980d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))) else (if page < 22 then (if page < 21 then (0x3448330099ab819804cbf00ac0165f805400a357033809d970180040c680b601b63405700bb430320091ac41ac0d402b0152e882b015002c0145fa05602a0058028db20e006d01800b5c409404600b003001480800320089d01ac0b603e01e00ec0178008002c010407803700f80640290007e83d01b60bb04ec780c205701f00dc04001f00d70235781680ac054bc01e40ec074038816006f1802c00dc04001d00c805bf81f00f707303663803c01000740340190064001fa0e106f036019e0cd80030417c0b005001023c03e01b807c034019008803b8417809d04d0250119c406081065007103380dc0600290124b809e03e01800bc054026fa079030812408a01d00cca00e206501c00c00520268e013407802000e80680297c04001f40e807103580ee5004901c00c005202601247809e04101b807c03401988012406002000880380192f03a01700b0055022005232046013005801c008003c7409402a00d003801800b8003c41dc0e806802b65006801800a401e007e805c02c01520a4043ff03f01f00e00408106ec1600ad05202441177804001e40e606801c7283341780ad0550233880ff07d03e41dc0dee705c02c01520a404473832416e0a90520222dc1600a9052026410f0007f83e41aa0b704cdd828013a094048822e800bb04001040760208003fc1fa0e506682efc41ca0bc05682a8123fe0fd07a03841b60bce106082ec15e0a90204001820bb05782a4081d80bb05782b41530007e83e81d80b9e605b02b81500a7e605702a014e086ea05702b015608a,0x11d211ad11881163113e111910f410cf10aa1085104610070fc80f890f180ec10e510e070da30d640d0d0cb60c7a0c230bcc0b820b1e0ad50ab20a5b0a0409af0958090108aa085307fc07a5074e06f706a00656060c05c3057a053104e7049e0454040b03c20379032f02e6029c0252020901c00177012d00f100b40078003c0000) else (0x6d833417609d04a0233e41ce0cf06482dc15f8d8ba20ec05d80b8058028bf45d107602ec15e02c014554009ec032417009904b0217c017a0bb03800b003955022005002680c0040019008803bb51abc0fa071036819b2e03b015203a01700b25003801800a4046008aa804d008803400d6004001f40c20550280080033cf8ddb1801c008003201300463407602ec15202e0167101c20de04f827412dd58e0655409701b80c803e01800bc05200e002554088014009a02f014808002355022005002781140600200088033b51abc0d40660324001840bc05802800e004001900b0052aa044009e04d02280c00520200088012c008003e81840b004d01000463005802480e004001900a00475783c80e406a033019004400a0030012aa00bc02200f0026d83341760a004e82662004f02480c0040019008803b341760a004f8274129f20d5066832413bda8d5e02388014009e030016808002200b880140060020008803800bc08d5e013e046af039f6a381c780bc04f01f008003e016008f6a35781c80d40660326b102d01580a9f20f607403541920b88f016c09e03e01d808003e00ee046af030817c0a804f88013c0600200088030011c08d5e07903081680b31e030816c07c03b010007c01dfe0fd06a83041760b70524780c205b01f00ec04001f00b70235781e40b405900cc001c20de06c034018009e04c02423c07f03080f804001f00d003a000f207603081780aa05001c0083f41c20de06c0340141c409b01d8082029007801f8419e0be04f8258123bb00b405602a6b106b81680a98d816c0ae01b00bae982b005974c150028bf60ae01763706001032f8320091a2419c04e,0x131f12d6128d123411db11c3117a113110be107210260fdc0f9d0f390f210ed70e8b0e410da70d410cce0c8f0c120b920b2e0aca0a4a0a0b09c2095e091508d908b4085007f907d407af0797073306e706b5066c060805bc0565051904b5045f03fb03af033e02da026a022101ca0181014f011d00de00b90094006f004a00250000)) else (if page < 23 then (0x10007d03a016c07602000e80525c07103580f8076030017803b901a80cc0290128048014006fa07903881b80a00490180066000c205802680f003a014008ff03b01c40c205802780f80411c030816c07602000e80523c05e01d808003e01600747807c02000f805801a00b9400e0060029013004400b2c01d80c005a024008802e5807103580ec06002d0125e010007f03c81d00d00379601b008a03c01800b400bb80bc050027413208ce106682f013a094048c4009e04901800bc040019008eb1030817c0a804ff907a039c1920b704cf101fa0f207302c015a08cf405e02e01640ad04c821630038010006402c011002f101f2091e202000fe07103380bc052024f906f035c19e0c905b825b5883c00e1da8d5e07b03301900ac05401dca023803c01c00c00520260100074034005dc05e0274134094048cb80e206b01f00ec06002f0136b103501980c92e03881b807c03701780a401dac40fe05f02a007e3e08003e81b00b803b010007c03b5500520190050027ab9ac758808f58804f880f207603981600ad0466b10e204780c2054010007c034016eac70303e81c40da066e203f81f20f203e8082f808003e81e80c205501e554088014006002f0100074022008f806002f015009804001f00d005801d9783880c004e01000397c04001f40e205b02680ee5c07103700f806e02f01500a71a02b8150037013e362e882b8150037013e3405702b007602bafc0900086b10700182aa00a402200a004d540880140092030016808003e011cd05e02c015a0aa0527c839419a0c9056e6832415a099042f0235781fc0be05400fe3406682ec05c02c01475638181fc0e206f03255400c8044014009f907382f816e0b204b021f880f906b82f814c099,0x13ed138a132612c4126211ff119d114610ef109810410fea0f930f3c0ee50e9c0e530def0db00d670d100cba0c630c400bdc0b860b610afb0a700a2709c30991092d08ee087d083e0826080e07f6079f072c06e00696063f05cc0551050504ae044a040b03bf0380035b033602f70284023b01ff01c30177012b00df00a0004a0000) else (0x1000710370124052026008ff83701b60ca05d827fd01780b2054826410b7403880f204e8078021abc1c007f02f815003fc00ce06401c40a2011bb05802b414809d045fc83d01ce0d806482df811abc0c205f02a007e30025010006401e0079401e40ca030014809bfc1fa0c105b82c00812803400dc05e02d014c600b003700f8074033f20c90548298148088ff075833c19a0bb056e082f815a0990488102000ff07c839416e0a98e017008201d00d0067f41ca0cd06482a79f83f81e007e03874107803000e0040e820f004801c002174813809000e00432416e09f04e8267880f204f82741239781800900200042e9027812001e0085d204c0240030010ba409e04c0078031f20e505802a414d74813c09c00f0072e9027013001c00c5a706602b809802ee7e0fc07801f00e1d041e00ae03800bb880e106082c30010007f03b01b80bc04101f00f0070030c004001b808203e01e00e006002f015003b000d004902080f8078030014809803e019eac7030be05e00fa07903b01c4076038c004001b808203e01800bc04c0200076002000c205e02e014008203e01e0066000e206e036014007c030017809801d0007d03a01c40d603e01d80c005e00eec06801f00dc0640300148098048016f206e03380f806e03201800bc054016f403e01e00ec06002f015009803400e8003e81e80e807103701b00d005001e4a02300b703400dc060029010006401100071032814009a03801800a404de40e204f024810407c03c0178083e81c40dc03e01d80bc05a0290137e03c81c80be05a02c8138032012d003c01c00c005a02a01480980197408003d010407603701800a804110038818406002000880380112e01f00ec06002f01300440174005d820008203e01d80e002310038818406001f00880380196004001f40c205e02c008003bc80b4056011006402a00a0037101c0080038818006002f00fc001f40c205e028007403200c,0x161515bf1576152d14e11495144c140313ba136e132412da1291124711fd11b4116b112210d8108e105210130fd40f950f560f1a0edd0e9e0e5f0e200de10da50d660d270ce80ca90c6a0c3a0bb00b260a9c0a1c099f092208a5082807ac073006b4063705b9054904da046b03fc038d031d02b9025501f1018d012900c700630000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x76b08003e81d80bb03c81d63007902a80dc04001f00ce8706701fc0de064017fc03801b20c804c6b10a703380dc06402f01500a004f024803b5881fc0de064017e801f00dc06002f01500a404800ed706482e016e0a004c825358817c0a804f00fdd82c015a0aa0520232aa013c05e00f00276a35785c010007d03881b80a0030014e3405b02b808203fc680b605702a004fee0e705f02c015e08ed906b82f814009f0477c839418a0b805b02c015c0a98801c4092030010006402200eed46af03f81c40de064e7e0fe07e03c81e0081020f5638183981c8066032702357955038806101800bc05201f00cf02357858010006102f014009a02000ce002000d004101f00f00600290130092f011805b82000f206802c00dc040019d621c40bf02000fe07103301900bdc08d5e118030816806e01f00c8052000fa07403081780b605001d8083811abc23006102d00dc03a01900b7102f011804001e40c202000c8022000f207603a01a00600290130093000f2074034018408203e01e0067801800a404c02000e804401c005aa812801800a404c019005001aaa04600b00370100064014008e202000f207403380f8052016f2071030817809202000c80225c07103380f806e03001780aaec0fe07903880ec06e02f014e0010407c03000e806402c00897816006002901300800320089401c409203801480900237004001c40ce05001780a7c81b80d605d828013a08cd621c4094818403e01a00cca006e0300148090032007b802000e206502680a4023e00c803801a80cc0640247101e40cf06082b413e09dec05682a814009d04d02325006801b80c005e0290124a009203701800bc0520248e00ec04001d00a0044017c403e81e40e202f01680a6e007d03881b80d005001871023c04100f806803200ea081e40aa03c01900900337804001fc0f207402c00de20050016808002200e0045e00f207403881840920388c016006e02000f80640297c04001f40e806102d80ee3c05e02080dc03e0190075c00f2071036013c082029,0x174b16f2169b164f16131586154714d81482144313fa13bb133b12fc12bd1274122b11c81164111810bf10730ff30f730ef60e780e050d920d220caf0c3e0bce0b5e0af00a8a0a2409c0095e08fa0897083407d00779072206cc0673061c05c5056f051804c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x35813c09804b82278a0e5060010000b1e01d80bc04001f00b002f4484001c80cf05801f00e004cc680ae04f010407ffa0f2076839815b5541e00cc0380132e80240021e40ec073037019e0cd0648232aa83001500400145d004c0062e8027803d74013801caaa0c004e0100039fc0fc07c830002374023c09e02b813c07c022010006401dfe0f2077839015fe40ed073033415be40f1077839019f740b4e022ba45a90115d22d3827804401eff07903bc1c80cfbb04f826c10c084f207502f816e0b205802a414c0960447903a81cc0e4ba411004e02600a0041018004401c008e283f01980c804e010407bfe0fd07a03841b80bbbf0128054026012007903880c004dfc0f807b835817c0b0057823ae80270130021008c001f40f205701b8080032014d621c407f03e01e007d9701fc0d603b01b80c005e029b802000e206e0328140061ac40e77004001e40e206e02800c0053780b803e01d808003e01d00a003a000c205e02e014007802000e80680292e03700f806002f014807c00fc08d5e05f02a013c03f1e030813c07c02000f806801d6004001840bc05c02800663c03e010007c02600efc07803b41ce0aca0030008203e01e00dc060020ba40980480184082021d6216007e03e01c00cc0640260100054028013c041ab838a0e588014006001d008803801197c38a0e5c6c5f905b02b808203fba05b02b808203fc6c0b6057010407e01fbc02000fa0790340160071d00b805802b41520888801c40a0029010006402200e80030417c0ad05481023805c010007403400ce283000a200f8c016007002000c805000fac40f205a02c8067d01780b705902b4152094,0x12fa12be1281122a11c411851149110a10e510821043101e0ff90fd40f950f590ed90e9d0e610e250e000ddb0d9c0d600d240ca70c780bf80ba10b580ae50a820a4309e00994093008d908c1085d07ee0771070d06c1065d060605bc0580051c04d00429040403ad0388033c030002b4025d021401b00166011c00ec009500560000)) else (if page < 27 then (0xe203e815e0ad04d7e83e41760b80590290129e00e006402b00a202c008df80fe07a03c81840bc03e01bdf810007f03d01e409e03e01bde00fa07903b01840b00379400dc05e029012004401174813c09c04c0240043d80c105802b41540a4e506282f01600ad0555f416e08003c81d00b003c01b80c804001900a4700c205b01d808003a00ce203041600a0aaa0fc06001f00810007103701a00a003801800a404c0248003f81e40e806e034017807c0378003f41ca0dc06282f2000e106c033c13e091e060f00387102000ff07e83781af4006001fc0f204101d80dc0610007f03d01e40e805e02c00f806ffa0f406c035419a0c904a71409a005c105c02b41520a60444001fa0f407903981760ad052f903a81920b805b82a414c0a40446b10e203fc1fa0e1a082000f207103380dc060029e0607203501980c90007f83f41e80ec06d82f22005002680c005a020008803bb51abcaa812e03901b80c803e01d80c005e00e00279035019e0be050027c132084e200fc03f1802480dc04001f00c8052000fd07a03ac1b80bc88012408202d00e804401d7004001e40e204f02480c005f4006001f40e204101c00c00412c03600f005a02a01200463c05e01b80bc04001f00c803a000ff06082f016e0b0020756381955025c06e03200f806e0300178038009c405f82bfd817c0b7053025806dac0cba1c5072ca02300b701b80c005202000c804400b55022203e01e00dc05e02d0150044015c406f027c1340960477903c417c0b705782a8153c406b82f8132094047821f880fa05f02f011e08be20504100079030815407803801000778a0f007281c0098048a003000c204101f00ec0700309d02e807c03c01d80c801a00bfe07c83d4180011b002000c205e02a8140041c405f827f5883e00c205a02c8153880ff05ff030bc03f01f00f00390124033fe0fc07d03e01ec0e006f033c1800be,0x15a01563150d14b7145313ef1398134112f512ac126311cb117411441105108810180fce0f840f5f0f150eb10e410deb0dc80d7f0d1b0cab0c6c0c080bc90b720b0e0a670a0409e1098a094008e90885082107ca0766070f06750652060905d7055904d9048f043903e20398031a02d0026c020801cc01750152010600e3007d0000) else (0x7903841ba0d604ee802b41520a0048823b880f205782b4123748aaa0f004c01c003155415009801400631b15541e00ae03800baaa830015c0400177c83c81b40d904cf903841b80d806a034013e09daf04f823c109c405802bc14c09f0430212aa830013004000c56824411a086c50548244114089f206a033c17c0a004f82741099e09f0478213c81c20df06a033e000ff072035019e0be05be482a4114089cf048823c1095f8aaa012ff079037c1a809ffd07903841ba0d6cf057823c109e40da06b03522810c084a0030010007f02080ec070020f0068030015c0a8050024411c088d6217806f035018c09603e81e40d005402080e2f014009d04a023c1170007e83dc1e80f206f8350179d58e0617004001f40e206402781240610007f83d81dc0d606a02fbc81bc0d405f02ec14009f0470213f41b60be05d82c813e03ab802000e206b0278134061600a003801800800320140088038011b00a003001680a802200e0060022e008003881b80d8050014cb80ce04f01f00c005e0290077d03b81d80eb067833415574023809e04e02600b804101dff03f01f20f002080c0040011e806ed03881a80d2029e204780c205b00f8066f008003c81d00c205701b80678808003c81a00b00290100064028008b882000f207603400c0052026e907382f816e0b005782ab880c105802465c07101f00bc0540260074001f40e806102d80f807602000f805a3c05b02780f804001f00b00475783800d406603201825c06e01f00bc054026008f00338138090027010404374813c0980480104043d00c805c02c01480980480224109c5072838013c09c0208086000ff07c83d01be0d705c5e010007903981a0083c40a0010407803001076a35781c80e206d03300b78019c0c004f01fc0be040,0x145b141f13d61399134d130e12c21283124711e411b5115e111f10f010b4105110220fe60f8f0f600f310f0c0ed00e940e650e360e140db00d400ca60c5d0bf90b790b220ab20a5c0a050989091a08c3085f080907a3074006f406aa064605c80564050e04de0487040a03a6035a030302ad026101f1019a014300f900af00560000))) else (if page < 30 then (if page < 29 then (0x10007903b01840bc050010006402ddac3880fe07e00838803f017ce80d605b01f00f007602a00fe3405702a0120031f205e027812407c03700f80640237e015809002080c6e8047015a09104680f004001a002de025008003c819c06e030014dd02aa84e823c05b01f00f007602000f805b880f105682a78817808c02000f206803080800337004001c40d806803080c002355038803c00f80740320110027101f40bc05782741170007903401840bc050010006402d74013c0900308086e80278130090010dd004f0260082021cb81c506002e815c0ac04001f40e204101c00c005f7401300900208086e80270130041010f56381955025c0ae04201b80c804f01f00ec06002f0027c8270120041010dd307e03c0170041018dd204f0270120041010dd204e0260120041010ec02e014009904a023c11b97c28208002f015009e041d621c40a083fc1c20800388150083c407f83f41e40f1fd07d03941b80cd05e6b10e20204082020d6216007c02000c205e028008003bc4079030013e099048f101e40ec07202c015a0a9cf06482b414009d04882201096e0af054824411fe40d405d82dc13a099048e783341400910460220109ac438807c03c01c3880f207882bc15bfe0fa07b03c81c80d406782fb601700a004c825011a08abb05b82741320910427101e409f04e8267880f2070827c133740130037011005c014004e203e41e40e106000472412208a044f402ec1700ad05482901238d0afc13609704a016c0ae05402100dc04f02280f807003701800bfc015c090038007c01e004f206a033c17c0b7050027c109f80f907803040820300105d00e203c803c01c00855505702a005c028e203b81600af0470213c81c80cf05f02bc1540a60427032e815541e406a0330193880fd07c83c81c37401380980308087c81ac0cd05d828013a08cf207083741ac0cd,0x155114e114a2147f141b13dc136d132e12bb125711ca119a112910c5105f10150fa50f660f270ee80e410e020dc30d0f0cd30c870c3b0bef0b990b400acd0a900a470a080995094b08f40891085507ff07a9076a072d06ca0674062b05ee05b10558050e04df048903ae035802f5029f0253021401ca0167010e00d10092003c0000) else (0xe201b806002f010007c03200be204f01f00bc05402000880238817803c81c40b004101f00a70008203e018007403200f003f1010007f02780bc04001f00d7101fe0f206f83501700a604df1018004100f80740320118c00dc05202000f806400b7804001e40ec0740308066e007903881b80a0041014c700c205501e008003a01af107582f81760b705782a6f008003f81e40c205501bf101820b80580278138098f206002f816e0a004f82677819e0bb05b828013e084bc01f40f2071033815c071e009e03801a80cc06400f7802700e006a0330190039c400f80740320110070022aa071023c01f00c8044013c408f00bc04001f00c802f8811e010007c03200e005f101fa0ec06e02b413608cc0052026010006402c0058003c81d80ca030014809b8419e0bb04f8258123abc1c007902d01640337c04001f40d605b026f1015e0a90530244117b80cd0568274134094f006002b8150090018ff03f01f008103881077015a0a004e82501237c03e81e40d805b020eaf07e01c40da066016fe83c415a0aa0520247341760b005682901177c0b705782a8152091e203d81700a904f821f4383300fa05d02b00763803b00e806402200b8e01840b603b00e80678812e03881ac05e029bc01f40f206102b80df8812e038819c05e02de203fc1fa0f90797101fe0f907903079f83f81f007e03c7101ec0af054825b9f83e01e00780386002b013803d01ddd02d815c04101ff101e40e104e8267a083e013c07800f55507802780e001eaaa0f006001c0081c4079038413e09dd5e0e00398183ec1ee0ef0724001c20de06c034013bd58e0655409701b80c803e01d80c005e00e0024b80e406e03200f806e03001780b402400e0024780bc037010007c03400e,0x13f81394133212ce126b120711a3114c10f5109e10470ff00f9a0f430eec0e960e400de90d930d3d0ce60c8d0c360bdf0b880b340ade0a950a4909ff09b5096c092308da0891084707fb07b20769072006d6068a064005f605ac0562051804db049e045f042203e303a7036b032e02ef02b002710234020201d3018900ef00570000)) else (if page < 31 then (0x2e9027013009000a8043f01e00e006002040fe040e805802a414c088f907b03d01d00d8054f602c015a0aa0465d008c027013003801000580119781740ac02080f7201500a704c0224109da8e826afba409e04e0260082021d406782ec16e0a004f82138814006002000820309701b809e03e01800bc052007ed66b10e285c01fe0ef05b81c40d406602780c0053e755023c05e01d80dc04001f0070012e007903881b80d8050027813406155029006802c014009e04900880280096a0aaa0900090043000f206803081780a004902080e0060020c680ba05601b807c03b01900c005e01a0076b032e87140fa07903081780a003c00e8067000c205002080f8076038018004401c008eac70309701c40c803e01d80dc06002f007702357955038811c08c018407802900e8066aa04b825006501f00ec06e03001780a40238008003c815c08203e01e00dc040019aa814e06701b80bc050027803801a009eac70309701c40c803b01b80c005e00ed6216004001e40e206102f014009a020f2074034018409a04902080e004001dc004001c40dc04f026810407002d01055408c00c0052026010006402c0140055e02300b704001e40b0037012808003355025008501b80c0052024008802b0817809a03e01d807c03a0110077142820b603c815c08203b01b8066aa071028203c01800bc04001f0027d03c81d80e206e034013c09a03894046006e030014809803e019008e001fc082038016807402200e0046001f40f207602c010407c0380187103701a008203701780a404800eed46af09401c40d403801780a4011d80e005a01f00e806402c0110044001e40e806102e015c06e02000fde025008003c81d80e2030014809be81e40e204901c008003201600479028012406e03000f806402200e9404600600290130080032016008c001e40e206502800f006002d0155f810007f038816c09e03e01deb10e205f02f007d03c81c40c96003c81c40c205b02c01400415008003c81240600290100067e81e409a041016808003a014aa81c409702140dc030017803a8206802480c005202000c805bc81c80cf06082f815e0ad0424001fe0f9079035019e0bb057f1010007f03881ac0bc02f014e102780f806001f00b004401155023803b00e80680320110034001840b605001e007c03a00c,0x1a6a1a1e19c8198c1943190718a11862181917f417a81752170816a415fd15f5158215111491145213c8133b12ae12241197110a107d10000f800f000e800e040d870d070c890c160ba70b360ac30a5409e3097309030894082107b3074306d2066305f40583051304af044903e50382032002ba025601f3018f012b00c900630000) else (if page < 32 then (0x1e00e006703200e00510278047dc1ce0b805802a4149ec0de06c035018c0be05d827c12c08edda0fe07c03c01c0081020c001e40c205002680f004001d00c8050019c50780380198090028813fe01c009004081c4082010ba011805e028013409804600e004001900b00238a0e505e02e01600ad054dd004f027013008002e010407c03c01d80c32f02e815c09e02080fc03f97438a0f0028813c0236c08003c81d80d004101f00f006e0300130082e8027813003700bdfa05602400e2041018ff03c015809003f01040630007c83d81ce0b805802bc153c407e83b01c00c005682841300950487101800810308100047daceac7410e202040fe0619d01f40f405b01f00ec05401fc6e1c50607283141780b00568232e016e0b00548290122087d6217107c02000fe079030814006e02000eeb10e205c410007d03c81c4060029e203f013c07c03c00780210007d03a01c40c205802680f0040011d606682ec14009d045f101c00c10508278138098bf02000fe07603881ac07c03b8003f41d80e606682ec13bc4078038418009f038010002bac42f00f804001d00e206a03200df5785c01f008003881b80da04d01800a72f071018009e04e0240043c407f030013c03fe203d41de0af05682778814002080c0041da8dda0f003876a35783c00e1da81e00c00380103b587101ea0ef05782b413bac438814103e81e40e2064d621c40b881f40f207103265e0600278130090010fe833415a0aa05202774487101f80f807803300dc0640180047880af056828013a099042460070037010007c0320140047020e203c01820ae05081f40f20610170070032011e203c417c0af054822e000fe07a03881b80d805e02800f8061fa0cd05e02741340990465540e204a023003801800a4040019005001ae007903881b80c20490187603941780ba05802b815bd40da067033015c0aa04f026812008c04302132e87141ca0559701b808203e017809803e011e406782f816e0b005782123805c02680ec04001f00e80475887100fc07c03876b0e203c40f8078,0x1785172216d9165c16031579152214cc143213db134e12f512a9121211d31187113110cd104f10050fac0f480f230eda0e840df70d840d2d0cb00c670c100bac0b550af10a7e09fe09a50968091e08e108af087d083e07e5078c073306e7069e061e05c7056304bc047203f5039f031202bb026501ce019c013800e2007e003f0000) else (0xe203fc1e80f007783a81cc0e506f033c1800bc05c82dc1600ae056829012809104501b808003701880673c1920ad053025812208d0447101fe0ef0678300170031ff07e83981ca0bb05c02c815a09c04c0213880ff07803981ca0de067830015c0ad05481b808003100cf282f01700b205802a414808d042ef033c17c0b704f8268114084ed07283201780b705902c015a0a904c0243880ff077833c062018ae054027012007101880738810107d03e01e00e607283241820b005682a413f55038808604201b00b8050026812404001f00e8047811abcaa81c404001e40c205c02800f005e02000f8077588710282079038818409a03c010007c03bfe0ef0678104063d00b005682a4132091e7e0ff07c03c01cc0e505d82b4102041e506482e01600ad054822b880b005682a4148091e2039819a0b00568247811abc0f206e02780f807803701780a804c02000f807403200cff077833c158031e202c01520a404001e40b0041010006758871023207d03c81c40c97401800be05b82700c202100eeb105b81f40f2077038819009203b01b80b403bfa0ec07282e81600ae056dd208003f41c20de06b834017c08e02080872f04001fa0e506a033c1980c806282f817408402080f4043ac438a0c004081c4082029b802000e206e02781240820298003e41ec0e806c6ed07c03c01c0081020f3f07e03e01e0081020f0033819008003881b00d004101f00f0070020008e5e05d02d812003300865e05d02d815c0330175c01f80f8078032015c08003c013c06002e,0x11a8105a0ff70fa00f160e570de70d840cfa0cb00c5a0bb50b0e0a5a09cd0991094808c80872082807de071006d4065605fd059704fd04a7041a03590300029c025f021301c7012300d7008b0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2086 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8920 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000008011846040008001128160100012040000004000000000010082000002000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8921 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8921 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8921 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8921 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8921 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8921 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8921 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8921 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8921 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8921 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8921 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8921 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8921 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8921 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8921 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8921 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8921 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8921 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8921 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8921 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8921 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8921 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8921 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8921 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8921 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8921 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8921 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8921 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8921 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8921 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8921 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8921 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 38, refAt (2048+i.val)<8921 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2086) : refAt i<8921 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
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
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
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
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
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
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8921, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2086) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8921, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2086
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b87308022e0d06008b80b08022e0d6a008b80e28022e15aa008b83398214a005f0f630017c40bc005f0cd30017c4084005f06e70017c1024005f04210017c0d6c005f039d0017c0e6c005f03970017c10ac005f04390017c1f74005f07e10017c22c4005f0d050017c1c4c005f103b0017c0fcc005f10430017c3674005f0d670017c3a84005f07010017c2fa4005f0d2b0017c1e64005f02610017c06b4005f01af0017c2ccc005f08d70017c100c005f02e10017c0514005f02a90017c307c005f025f0017c1bfc005f0dcd0017c1cfc005f0a2b0017c11d4005f002f0045405160fc201458204805160e260145837380516035e0145846b8051605c2014586ce80516028a087280d7c1024035f0d9d00d7c0fcc035f07e100d7c1c4c035f08b100d7c1f74035f042900d7c40f4011501458204805161ace014581fd805160fba0145838080516176e014586ce805160fc201458389805161162014583ef805160dce014581f480516208201458361805161cee0145823a805160116014580b4805160dfe014583e2805160d160145823780516085e014583e58051616fe014581a380516035e0145825a80516096201458252805160952014580a283fda068f07cf01a3c20fc068f0ae501a3c0d1c07ef0b4d01fbc356c07ef0e9b01fbc1fdc07ef080301fbc2a9c16ed034780608164a04c30f630130c2edc04c30d670130c1f8404c307130130c1f7c04c307dd0130c3ad404c30cdd0130c2c4404c30b330130c0c6c04c302630130c0984068f103f07e2406b61ec601ad81cb806b6073a01ad8204806b6208601ad86ce806b60fba01ad8817806b617d201ad8669806b6073601ad8810806b6207601ad81f9806b61d4201ad83f0806b60e2601ad8695806b6078e01ad82cb806b608ea01ad81e4806b61a0a01ad8380806b60f3201ad85db806b6116201ad83ef806b60dce01ad8210806b606b601ad8215806b6087201ad8045806b6085201ad8599806b611ae01ad8201806b605c201ad818d806b6005e01ad860f806b6207e01ad835c806b6067601ad835f806b60d8601ad8501806b60dfe01ad8184806b60e7e01ad83b0806b604fa01ad848c806b61b9e01ad8495806b617fa01ad81a382422005f04090017c3674005f0e770017c1f14005f07cb0017c1f7c005f068b0017c359c005f03fb0017c1f74005f07010017c2edc005f03f30017c22c4005f0ee50017c0fdc005f02a90017c1bfc005f042f0017c11b4005f002f00d6c03040b25002f87b1800be0f9e002f841f800be15ca002f8204800be1ace002f81fd800be176e002f83ed800be169a002f86ad800be1d36002f83fb800be1572002f8401800be02c2002f80d6800be107a002f87cd800be15a2002f8447800be1cf6002f8017811c60322047180428268a08db0e770236c1f1408db07cb0236c1f3c08db083f0236c1f6c08db01af0236c11c408db048b0236c2f4c08db04b50236c12a408db04630236c39ec08db01ad0236c00dc08db0c390447406be163201af83dd806be035e046d85de811b6016a046c8237c3d8c08df04090237c367408df0e770237c1f1408df07cb0237c1f3c08df0d670237c0fec08df0bb70237c196408df01690237c307c08df05990237c2c6408df05ab0237c1eec08df01af0237c2ef408df00b50236405a620720169822d805a60a52016980598148201170f630045c102401170d9d0045c11d40117048f0045c19640117008b00b4c307c02d3103900b4c116c02d3052900b4c02cc0a41008b833d8022e0812008b86ce8022e1cee008b83e28022e0f96008b83e78022e0fbe008b83458022e1ace008b81fd8022e176e008b83ed8022e0cfe008b82cc8022e0b56008b8045805a608e601698236805a608de016980b0805a602d2048780a38121e1382048781058214a011700b50045c022c090f048d0243c1224090f048702d6c05840b5b016902d6c32440b5b020f0429416ae0cba05ab833d816ae0fbe05ab83ed816ae1ab605ab8245816ae096a05ab8258816ae095205ab8231816ae1cf605ab80b4816ae1e4a05ab801b816ae1b320a5a82ccc19640b33040902ccc36740b330e7702ccc1f140b3307cb02ccc1f3c0b33083f02ccc2b940b330d6702ccc0fec0b330bb702ccc1f7c0b3307db02ccc16640b5700b302d5c03040b5705e102d5c356c0b570f9b074d416660cba0599833d81666107e05998572816660d16059982c9816661ab60599874d816660b56059982d6816660aa6059985f78166602d2059980a4816661e4a059986248296a0b2f07dd02cbc1c040b2f07e102cbc1b9c0b2f103702cbc40a40b2f0bf307724123e0812048f86b38123e07f6048f85db8123e1b3a048f83ef8123e0fb6048f83368123e0fba048f873b8123e0f8a048f83e58123e0f9e048f841f8123e15ca048f823a8123e0d16048f82478165e0b2e05998059816660182059982f0816661ab60599874d816660bba059987cd8166602c20b7682cbc164c0b2f0e9b02cbc16ac0b2f05ad02cbc05840b2f06b502cbc05a40b2f0d6b04294164e016e059382c98165e0b2a059780b08165a091f05990247c123c0b63047302d8c11b40b63046f02d8c05840b6306b502d8c05a40b630d6b042941666096a059982588166602c210468247c02d4091f048d0247c1224091f04870247c0584091f01470825411d61cee047583e2811d60f96047583e7811d6107e04758572811d617760475823a8123e016a048f80608123a0b2700b702c9c164c0b33059502ccc165c0b3306b507e4411d60b62047582cc811d6016e04748825c19fc209710470825c02d42097008b0825c26742097048d0825c07e419211047825a8411e0962104782548411e0d6a104780b48411e1ad608528821c3d8c2087103b0821c4084208707e10821c1c4c208707dd0821c1f6c2087102f0821c334c208706e70821c10242087035b0821c0e642087039d0821c0e6c208703970821c10ac208710430823c3b04208f0a270823c411c209706f10825c1bcc2095) (ReplayFast.packedGroup 4 0xae50045c40bc011707e50045c0d54011703510045c0d5c01170c990045c1f1c011707490045c0cf4011707930045c1e540117035b0045c0e6c011703970045c3fbc011703370045c1d94011703350045c0fec011703c70045c022c035b02c900d6c09bc035b02c100d6c2464035b09f700d6c1bfc035b078300d6c0c5c035b0a0500d6c24dc035b08e500d6c373c035b03f100d6c06b4035f087f00d7c2eec035f088500d7c1a0c035f016100d7c0514035f014100d7c33a4035f0ce700d7c05cc035f0659056a406b6193a01ad841f806b615ca01ad80d6806be169a01af86ad806be1d3601af8691806be100601af80b0806be0f8a01af83e0806be14e601af83de806be19d201af8673806be02e601af85f2806be03120b8680d6c3264035b07c700d6c0514035b0ce900d6c339c035b069300d6c06b4035f07c500d7c1f04035f0a7100d7c02d414f101ad8691806b61f1601ad858b806b6151e01ad80a083c02028b07c300a2c1ef4028b080f00a2c02d41025008b87b18022e07f6008b81f98022e087a008b821f8022e067e008b86e68022e0e92008b83a08022e067a008b83c98022e0f2a008b82048022e1fea008b86c68022e10e6008b873b8022e08ea008b81548022e055a008b814f8022e0f8a008b83c18022e126e008b86918022e1f16008b85028022e1b9e008b84468022e169a008b858b8022e193e008b84728022e151e008b855b8022e16ba008b81058022e07e2008b80b28022e0fd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x33f0045c4084011704090045c1d140117039d0045c1c6401170f8f0045c1b9c01170d6f0045c0b8401170dcd0045c3f4c011703e90045c0cb401170c9d0045c20fc0117) (ReplayFast.packedGroup 0 0x1170f630045c0fcc0117002f0045c10f401170cd30045c10fc0117))))
def a0 : List (Nat × Nat) := [(23,0x1c407f83bc19e031), (69,0x1fe0fc07c03bc19e0c105c0200062019), (162,0xc6c5d105702a00e2031), (180,0x3c015c0a804e024006201c), (304,0x7101cc0de06783341820be05802b4148098), (570,0x3f01e00ae05402400f8031), (715,0x1c408083e81f00f007303941920c105802b4152098), (725,0x35787101f00f0070033015c09e04802000fa070010006402a010), (2081,0x3880ff077833c180031)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12783de8049e19d6012786738049e0d26012785298049e0152012780c58049e0eea012784d08049e18ce012786438049e02560127853a8049e1106012787aa8049e04620e3c8091c0ec4140d008b83ee8022e0fc6008b864e8022e0fae008b802d8022e0f82008b85388022e14e6008b83de8022e19d6008b86738022e19d2008b83498022e01fe008b80168022e2046008b84558022e00760d5a802dc327400b7083f002dc2b9400b7043f002dc10f400b7033d002dc1f8c00b70c99002dc1e4c00b70795002dc108400b707c5002dc202c00b70d23002dc3e2c00b7102b002dc332400b7088d002dc2ce400b70b4d002dc040400b701d3002dc07dc00b70dc1002dc371c00b707ef002dc065400b70a7f002dc36e41685004b87b18012e07f6004b83818012e0fba004b84578012e0fc6004b81aa8012e06ae004b821f8012e19a6004b821e8012e067a004b864c8012e0f26004b83ca8012e0e1a004b82058012e0dd2004b83768012e005e004b82108012e06b6004b81ce8012e072e004b821d8012e078e004b81e48012e0646004b81fa8012e0096005b81e98016e0586005b81c38016e0fae005b84b88016e00b6008b83e28022e1016008b86918022e1f16008b86648022e111a008b859c8022e169a008b85368022e0202008b80e98022e03ee008b86e08022e1dbe008b83f78022e1686008b86dc829fa00b707c1002dc29c400b70a73002dc1ef400b70ceb002dc339c00b70fe5002dc33a400b70693002dc294c00b700ff002dc00b400b7005b04ca4012e12a6004b863c83fea005f0f630017c0e74005f0cd30017c0e5c005f04090017c4084005f102f0017c00bc0097043d0025c10fc009707950025c1e4c00970c990025c1f940097033d0025c1d14009707410025c1d240097034d0025c0d5c0097008b0025c225c00970a750025c202c00970d230025c223400970b4d0025c2adc009700b50025c02dc00970bcb0025c40b400970dfd0025c0fec0097004b0091c1fac0247003b0091c22040247071d0091c405c02470fd30091c3fbc024708af0091c0ec4024702590091c1ba402470a070091c24cc024703cb0091c0f4c0247091d0091c36ec12a5004b87b18012e205e004b80178012e0fca004b81ab8012e069a004b81ce8012e19a6004b864c8012e0116004b84058012e072e004b853a8012e1a46004b85a68012e016a004b88108012e0f26004b83ca8012e112e004b805b8012e1796004b86fe8012e0812004b821f8012e0e82004b88168012e0e92004b821e8012e067a004b83878012e18be004b87f78012e117a004b85ee8012e0742004b83758012e0e36004b81e58012e07ae004b81838012e1ef2004b84a98012e04fa0924801dc33f400770793001dc1e5400770897001dc1f9400770a75001dc348c00770b35001dc2cdc00770c99001dc202c007707c1001dc1ef400770cd9001dc1eec00770dd7001dc31ac0077043f001dc1d040077102d001dc33ac00770f8b001dc1f2c0077043d001dc0cfc00770745001dc1b9c0077022f001dc00ec009706ed0025c1c0c00970f8f0025c35b400970fd30025c29cc00970a270025c100c009703e90025c0964009707f30025c339c009706590025c1a4c00970cbf0025c2ac400970eaf0025c049c0097004b0091c28c41305003b835a800ee1932003b8405800ee0f82003b83de800ee087e003b83a0800ee205a003b8675800ee0d06003b853a800ee1a46003b859a800ee166e003b866c800ee0f76003b86eb800ee1f16003b867e800ee087a003b819f800ee0fca003b83c9800ee0f2a003b8373800ee1fde003b8515800ee1c36003b8647800ee11c2003b838d800ee0f56003b844c800ee07ca003b81ff800ee19ce003b832c800ee16fe003b8641800ee1562003b84c5800ee007601238091828ca01170f630045c334c0117002f0045c3264011707c70045c10f40117043f0045c0cfc011707490045c1d14011707950045c40bc011710210045c1b9c011704090045c0e74011703970045c1c6401170d6f0045c3e3c01170fd30045c0b840117032d0045c05b4011701c50045c022c04df026f0154c3fbc055303370154c0aa4058307c50160c348c05830b4d0160c051405830ceb0160c0b34058302c7043940aa60f8202a9873b80aa60f7a02a985ef833aa04df0c990137c1f1c04df07070137c1c2404df0ceb0137c1ef404df01450137c1f0404df0b4d0137c348c0f8901c583858071607b2033480b6c0ec402db03d504be4022e1ec6008b82048022e19a6008b80178022e087e008b83a28022e2042008b81ce8022e0e32008b87c78022e065a008b864e8022e107e008b85728022e205e008b81cb8022e0116016d821d805b6149e016d8645805b602da01c585a6807161ab601c5874d80716177601c5869180716046201c583e280716100601c58167839da02db00b500b6c1f1402db0d2300b6c223402db0ab700b6c1fac02db022f03eb4022e1ec6008b82048022e19a6008b80178022e087e008b83a28022e2042008b81ce8022e0e32008b87c78022e065a008b83738022e1ade008b81708022e1fa6008b864c8022e0f8e008b83c98022e0f2a008b88178022e072e008b8045805b60e0e016d80b68071604b201c5873b807160f8a01c5869180716169a01c580a28071619e201c5806080716016e089c80b6c0fa402db0c9900b6c1f1c02db043d00b6c10fc02db033f00b6c1f9402db079500b6c102402db087300b6c06b402db01af00b6c05b4038b07c500e2c348c038b0f8b00e2c2234038b0b4d00e2c2d74038b0ab700e2c0514038b014100e2c1f5c038b0b810673405b607e6016d864e805b6107e016d8572805b6087a016d83e0805b6016a016d83de805b61d36016d85dd805b619ce016d8702805b602c2016d8521805b602da01c5832c807160d2601c5868980716026a077680d7c3274035f083f00d7c2c5c035f080300d7c348c035f0d5b00d7c1f14016901ad81ed806b6059e0a4e805ac1f04016b0a71005ac02d414f1) (ReplayFast.packedGroup 3 0x3ff0025c0fec009703e90025c100c009707e30025c0d540097070d0025c102c009706f30025c00bc0097035b0025c0e6c009703970025c10ac0097004b002dc0f3c00b703cb002dc0cc400b7097d00454012e1ec6004b83818012e0fba004b821e8012e19a6004b821f8012e067e004b83a28012e0dda004b81ce8012e1f1e004b86b68012e05c2004b86e68012e0e82004b83ca8012e1fa6004b84398012e1bca004b87bd8012e0d9a004b81ff8012e07f6004b81f48012e0806004b83f18012e06aa004b83c98012e0e1a004b82058012e005e004b81ad8012e0736004b81cb8012e0856004b80258016e0246005b83eb8016e0116005b802d8049e1d96012784388049e0f82012785388049e07ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b821f8016e0e8a005b83f18016e0f8a005b853a8016e15da005b88158016e18ce005b83c78016e022a0a448025c3d8c009707030025c1f740097043d0025c334c0097043f0025c0cfc009707450025c1bb40097039d0025c3e3c00970d6d0025c0b8400970dcd0025c1d04009707950025c3f4c009708730025c379400970f7b0025c1b340097) (ReplayFast.packedGroup 0 0x5b83ee8016e115e005b82028016e193a005b841f8016e15ca))))
def a1 : List (Nat × Nat) := [(23,0x7f83bc19e031), (29,0x1c507283001600ae05682a412207d03c81c4080020), (37,0x76b07f83e01de0cf06002e41600ad0548284138079), (45,0x32e03fc1f00f007303941800bb05b02b815a0a901800a804c020), (90,0x63405702a00e2031), (145,0x2000ff07e83b01760b9), (182,0x1fe0fd07a03b01820bb), (214,0x3fc1c20c105f02c0122040), (215,0xe283c01ca0e005702a00c0031), (226,0x3fc1f20c105f02f0160040)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x121807f80486024e0121863e80486024201798053834a2024f0ce90093c03fc024f09f90093c0fc4024f0a8f0093c049c02f30d9700bcc015c1579016587b1805960dd201658376805960662016586de80596056203228093c2cd4024f0b370093c3364024f07bb0093c375c024f0ceb0093c2ce4024f088d0093c27e4024f0ce90093c2a3c024f00ff0093c05e4024f0d2d0093c02ac1a51004787b18011e00960047816c8011e05ba004783818011e0fba004783f18011e06aa004781ab8011e087a004786698011e087e0047819f8011e0e8a004784578011e00b6004786e68011e11ca0047817b8011e069a0047819e8011e1932004783c98011e0f2a004783868011e0816004783778011e0dda004780178011e06b6004781ce8011e0736004781cb8011e0856004781e38011e079e004781dc8011e0762004786e78011e0e5e0047813d8011e153a004787d28011e1fea0047848d8011e008e012781fa8049e06320127846c8049e07d2012780938059614ea0165844b805961102016585e580596110601658691805961136016585a680596131a0165811a80596030e008a8093c1f74024f0c9d0093c20fc024f0ae50093c1f8c024f102b0093c0354024f07c50093c348c024f008b0093c2234024f0b4d0093c064c024f0ab70093c34c40fad00d583ee803560fc600d583e08035614e600d58633803560f7a00d583c78035619d600d5867480356021e0a388023c1c0c008f07dd0023c1f8c008f07950023c3fd4008f070d0023c2554008f0c990023c3e94008f08af0023c1014008f0c9d0023c20fc008f0ae50023c10fc008f07450023c1e4c008f040b0023c1bc4008f06e90023c1bb4008f09750023c0c9c008f04030023c011c01ab102b006ac332401ab0101006ac064c01ab008b006ac1f1401ab0aed006ac1f0401ab0c67006ac2ecc01ab07bd006ac00a419e1008b83c98022e0f2a008b86918022e1f160c9e8023c1f8c008f0c990023c1e4c008f07950023c29d4008f080b0023c2204008f08830023c348c008f0f8b0023c1f04008f0b5d0023c2d34008f0a8f0023c1ef4008f02350023c0594008f0ceb0023c339c008f0ce90023c1964008f06930023c011c1961005b83748016e0dde005b83768016e05c2005b846c8016e0da2005b81908016e079e03268025c3d8c009707030025c1f74009707e30025c0d54009703570025c0d340097043d0025c334c0097043f0025c0cfc009707410025c1d140097033d0025c3264009707930025c1e540097070d0025c102c009706f30025c1bb40097002f0025c0d6c0097039d0025c0e6c009703970025c10ac00970d6d0025c3f4c00970f8f0025c100c009702e10025c0fa400970dcd0025c03d40097004b002dc37f400b70873002dc016c011703f50045c0a3c011703190045c0a9c011702950045c3e94011709330045c373c011700d50045c29d4011708970045c202c01170bcb0045c226c01170a730045c022c024f0fe90093c021c024f098d0093c0294132500d583ee80356193a00d5841f8035615ca00d583f180356205600d5806a8049e0f8a012783e08049e14e6012786338049e0f7a012783c78049e19d6012786748049e021e0a38806ac10fc01ab043d006ac0cf401ab0d23006ac3e2c01ab088d006ac2ce401ab0b4d006ac2a3c01ab0ab7006ac1fac01ab07d7006ac34c401ab01f7006ac082401ab0dc7006ac3aec01ab019505974016e080a005b83ee8016e193a005b841f8016e15ca005b821f8016e0e82005b83a28016e0fc6005b864c8016e0f26005b82008016e0316005b87d28016e024e005b81f28016e1ef6005b81ff8016e00b600d58045803561a4600d5840580356111a00d5859a80356166e00d585a680356205600d5855b8035601aa07ea8025c3d8c00970cd30025c1c0c009707dd0025c10fc009707410025c10f40097033f0025c1d14009706ed0025c0e7400970f8f0025c35b4009702e10025c3734009700f50025c3f4c009703e90025c100c009704050025c32740097083f0025c2b94009707e30025c0d5c00970c990025c1e4c0097070d0025c10040097002f0025c0d6c0097039b0025c0e5c0097042b0025c0fec0097004b0118c09640463029f0118c049c046303e50118c3dec046303ff0118c016c0463008b0118c348c0463080b0118c223404630b350118c2cdc04630b4d0118c40ac04630ab70118c03540fd5012783ee8049e0fc60127864c8049e0f26012783ca8049e024e0231853a808c6112e02318405808c6179602318691808c614e602318045808c6169a0231804383bf2024f018b0093c1014024f07dd0093c3f54024f07c30093c1efc024f0c9d0093c20fc024f0ae50093c10fc024f07450093c1f8c024f102b0093c049c046307bd0118c2bec04630c970118c1e3c046301090118c045404630aa90118c2f240463002d04c94062e066209168093c1f74024f0fd50093c1f8c024f0cf10093c2aa4024f01090093c1e3c024f040f0093c324c024f09170674403d60d9a00f5836383dea01ab07dd006ac3f5401ab07e3006ac10f401ab00f5006ac2bec01ab0a8d006ac33ac01ab0cd9006ac33c401ab07bb006ac3fa401ab0dd7006ac2b6401ab0109006ac0354024f078f0093c1ea4024f040f0093c245c19d100f583ee803d61faa00f583e1803d60f7e00f583f1803d6024e00f583ba803d6134200f58207803d601ea018b80148062e122e0bc88093c1f74024f07e30093c0454024f01d10093c1e3c024f0d330093c103c024f00f50093c03c4024f091702b24022e0f82008b85388022e0f7a008b86788022e1fd2008b80148022e131a008b80528268200970f630025c0fec00970cd30025c1c0c009707dd0025c10fc009707450025c1bb40097039d0025c3e3c00970d6d0025c0b84009704030025c3f4c0097043d0025c0cfc009707410025c1e540097002f0025c0e6c009703970025c21cc00970de50025c3dec009703ff0025c016c00970d230025c223400970ab70025c012c0fd5) (ReplayFast.packedGroup 3 0xf1841f803c615ca00f187ea803c60fc600f1864c803c60f2600f183ca803c6084200f18090803c60f7a00f183e0803c6102a00f183e2803c6101600f18815803c601e2012783c78049e175a012780e98049e010a012786998049e1686012783f78049e1b720a7e8090c223402430ab70090c1fac02430b4d0090c27e4024303f10090c1f7402430c9d0090c20fc02430ae50090c3f54024307e30090c3264024304210090c33c402430ce90090c050c024301210093c29cc024f07c50093c202c024f0f8b0093c40ac024f0c930093c1e3c024f0a8f0093c043c1b2d0121859a80486166e0121866c804860f76012186eb8048619d20121867580486167201218446804860fba0121821f80486087a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf183f1803c60f2600f183ca803c6080200f18078803ce112e00f3857d803ce15da00f38546803ce205600f38678803ce19d200f387c5803ce01e601218637804860f1e0121808782ad201e307dd0078c3f5401e307c30078c1efc01e307e30078c03c4024300290090c00b4179100f18446803c6156e00f183f5803c6169a00f183ee803c6193a) (ReplayFast.packedGroup 1 0xf181f8803c60fba00f18457803c6080a00f1864e803c6107e00f18572803c6087e00f183a2803c61faa))))
def a2 : List (Nat × Nat) := [(35,0x1fe0fb07c03bc19e0c005d82e415a0a9), (37,0xff07c03bc19e0c005c82c015a0a9), (45,0x7f83bc1d80bb05c82b411603a), (69,0x32e87142c00fc07c03941c0098040014009e020), (106,0x18d01800b6057027813008002080c004001a), (120,0x1ac41fe0f807803981ca0c005d82d815c0ad054827813009704801b8060020), (122,0xe805802a412e087), (178,0x3fc1f40de06a02ec17209f04b823810803a), (197,0x3fc1bc0bb04f826812c08e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4783368011e1d0a004787ab8011e01b6004780768011e01d6004783518011e1562004780ef8011e007a00ce8007c3d8c001f07030007c1f74001f07e30007c0d54001f03510007c0d5c001f034d0007c334c001f0c990007c1e4c001f07950007c1c34001f002f0007c1084001f035b0007c0e64001f039d0007c0e5c001f042b0007c012c001f02d90007c0b74001f02f70007c011c001f000f0068c0344024f0a750093c225c024f080b0093c2f2c024f08990093c348c024f07c10093c29cc024f00290093c3fa4024f088d0093c2cd4024f0b370093c2ce4024f0b4d0093c1ef4024f0cd90093c3d1c024f0ceb0093c1eec024f00a50093c2b1c024f0dd70093c2bc40bd500d18381803460fba00d1864c80346081600d1874b8034601a201278093804ae020e012b8347804ae0d0a012b8673804ae1012012b83e081ef2024f07030093c3a5c024f07dd0093c3f54024f07c30093c1efc024f07e30093c3264024f07930093c1e54024f043d0093c1c34024f040b0093c042c024f01190093c049c02570a710095c204c02570a8d0095c400c025701870095c1f14025708090095c1ef4025706470095c348c025706850095c33ac02570cf10095c339c02570b370095c343c025706590095c006402570e210095c279c0bb50127808a8049e0212012783ee8049e087e012783a28049e0dde012783768049e10960127866b8049e024e012b8090804ae0462012b8201804ae07d208d88093c1f74024f0c990093c1e4c024f07950093c1084024f0cf10093c22e4024f0bd10093c1ef4024f068f0093c1f04024f07c50093c2024024f0d230093c2234024f0b350093c2ce4024f0b4d0093c2adc024f0f5b0093c3d1c024f07eb0093c31ac024f0b990093c3544094500d18381803461d2e00d183ee80346193a00d1841f80346087a00d1821f80346067e00d183a2803460fc600d1864c803460e1a00d18205803460dde00d1837680346084200d180938034613fe00d186e68034611b200d184728034607d200d181f880346030e00d180958034604de00d183c780346021200d1808b80346046200d1867880346200a00d1845c803460f7a00d18068809ee010a027b83e0809ee0f8a027b8404809ee1a46027b804e82d0a046300290118409be15ca026f8379809be0dda026f821d809be2016026f8804809be06fa09568118c263404630a370118c050c0463013906894061e1d2e018783ee8061e1faa018783f18061e19320187821e8061e14e2018784098061e151a018783e28061e1012018783de8061e1a46018783428061e19e20187859a8061e166e018786518061e1fd20187866c8061e0212018783dd8061e1bae0ad88095c1f7402570fd50095c1f0c025707bf0095c10fc0257043d0095c0cf4025707e30095c1e4c0257012b00c3c05e4030f09f900c3c1cbc030f0e8700c3c10ec030f078f00c3c0454030f099300c3c0484030f002d05e4405e61ec60179813d805e61252017986ff837ba02570f630095c1f7402570fd50095c1f0c025707bf0095c32740257083f0095c10fc0257043d0095c0cf4025707e30095c3264025707950095c3fd40257100b0095c1e3c025701150095c064c025709930095c04840257002d0095c33c402570bc90095c1ef40257027b0095c1f04025700f30095c373c025707c50095c10d4025702910095c24dc0257037900454049e0e060127874b8049e0fba012787ea8049e0f86012783df8049e193a0127841f8049e087e012783a28049e0fc6012783ca8049e0e1a012783788049e0dde012783768049e04a20127846c8049e08060127836b8049e1496012784b98049e1fea012788058049e0836012783c78049e022a012780c98049e024e012b83de804ae0f82012b8409804ae0f8a012b84c9804ae0242012b8691804ae0256017985e3805e619520b168093c1f8c024f0c990093c33ac024f0cf10093c0484024f0a710093c1f14024f08090093c348c024f0f8b0093c1a14024f0b170093c2d741755012180148264a01e707c10079c205401e70b9104044003e1ec6000f80238003e0096000f817b8003e05ba000f816c8003e0e06000f83ee8003e1faa000f83e18003e0f7e000f83f18003e06aa000f81ab8003e069a000f821e8003e19a6000f821f8003e067e000f819e8003e1932000f83c98003e0e1a000f80178003e06b6000f81cc8003e073a000f81cb8003e07f6000f87d28003e01e6000f8007804861c96012186f180486079601218743804861252012183978048611ca0121847380486051a0dcc8007c0fec001f07030007c1f74001f043f0007c1d14001f07e30007c3264001f07930007c1e54001f070d0007c1bc4001f06ef0007c1bb4001f04210007c29d4001f08970007c202c001f0bcb0007c2264001f0d230007c1f04001f0a730007c00a4001f0fe90007c2234001f0b390007c2d34001f07bd0007c3d1c001f0ceb0007c3304001f00a50007c003c024309ad0090c0fa4024308d90090c2584024306d704ff403ce1faa00f383e1803ce0f7e00f3864c803ce0f2600f383ca803ce01e200f38405803ce179600f38441803ce0f8200f3803b803ce0f7a0cea8078c395c01e30ca10078c1ef401e30b170078c1f0401e30d2303e240356113200d584508035600f208a28023c3d8c008f004b0023c0bdc008f02dd0023c0b64008f07030023c1f74008f07e30023c0d54008f03570023c10f4008f0cd30023c10fc008f033f0023c1d14008f033d0023c3264008f070d0023c00bc008f035b0023c0e74008f039b0023c0e5c008f042b0023c22bc008f005b0023c3734008f08e50023c011c01ab0165006ac3e9401ab0703006ac1f7401ab08af006ac101401ab0c9d006ac20fc01ab0ae5006ac10fc01ab0745006ac1f8c01ab070d006ac1ba401ab06ed006ac03c401ab0d23006ac1f1401ab0a75006ac2bb401ab07c1006ac319c01ab102b006ac1ef401ab078f006ac035401e70cf10079c045401e703f50079c00a401e709930079c100c0641) (ReplayFast.packedGroup 3 0x80b0023c348c008f0f8b0023c1f04008f0a730023c2234008f0b350023c2cdc008f0cb70023c2d34008f07bd0023c29ec008f0ab70023c3364008f0ceb0023c1fac008f07bb0023c375c008f0c6b0023c011c012f08af004bc0344012f0e83004bc103c012f0087004bc03fc012f09a1004bc33a4012f0403004bc025c01d703270075c0a5c0fe500d1855b803460fd600d180e88034603e600d18025803460bd600d18699803461a0600d1821d803460762097c8025c04dc009701b307af4011e0fba0047844b8011e0fc60047859a8011e0f82004783de8011e166e0047866c8011e0f76004786eb8011e18d60047853d8011e1672004784468011e14e60047844c8011e1636004783438011e01ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7dd0068c10f401a30a710068c29cc01a30c670068c025c01a30b650068c22a401a301950068c021401a301dd07f34025e1672009784468025e18d60d288023c1f74008f043d0023c10fc008f033f0023c1d14008f07e30023c3264008f07930023c1e54008f040b0023c1bcc008f06e90023c1bb4008f04210023c29d4008f0cfd0023c225c008f) (ReplayFast.packedGroup 0 0x1a3068d0068c08ec01a30b390068c223401a3))))
def a3 : List (Nat × Nat) := [(7,0x7f83e01de0cf06002e415a0a9), (35,0xff07c03c01ca0c005c82d815c0ac04c01b8080030), (37,0xb801e40e206e027813406002d), (75,0x1ac4aa812e037019009e03e01b80c005e004), (104,0x35898d0aa812e09602d815c07903881b80c804f02080c005a020), (106,0x7003301900c005d0260074021), (120,0x2e907141ca0e004c0240082021), (121,0x1978c6c5f905d02d810007a02080c0054020), (144,0x9701b809e03e01800bc054011), (188,0x1f00e106a034019009f04e826012e087), (311,0x37683e01e00ec05c8274102041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9d013dc20fc04f70ae5013dc10f404f7043f013dc0cfc04f7033d013dc3f5404f707e3013dc1e4c04f70795013dc08c404f70105013dc19c404f70691013dc21fc04f70bbb013dc1f5c04f70ab7013dc223404f70d23013dc1f1404f707c1013dc29c404f70a73013dc319404f70a79013dc068c04f70d63013dc04a41e55018787b18061e115e018781fd8061e1faa018783e18061e0f7e018783f18061e06ae018781a68061e087a018786698061e087e0187819f8061e067a0187864c8061e0f26018783748061e0dda018781ce8061e072e0187845e8061e065e018783828061e1ed6018787d28061e1eda018786e48061e114a018787b88061e0d8e018786928061e079a018781d38061e06460187814a8373a0257002f0095c0d6c025703970095c10ec0257012b00c3c1f6c030f07dd00c3c1f7c030f07e100c3c3ecc030f0d0500c3c0bfc030f070500c3c0bf4030f03fb00c3c23b4030f03b100c3c0c7c030f100900c3c1d9c030f0ae500c3c396c030f083f00c3c1ef4030f07cf00c3c1f04030f07cb03e2404ae1ec6012b821d804ae001e012b8205804ae0de6012b8376804ae005e012b81ad804ae073a012b8669804ae072e012b821e804ae087e012b864e804ae1932012b83f1804ae1faa012b819e804ae0e8a012b819f804ae107e012b81a6804ae06ae012b81aa804ae0f86012b8572804ae2016012b8137804ae0f7e012b8804804ae1a86012b84ab804ae0246012b8503804ae1b9e012b81e7804ae079a012b880a804ae008e012b84af804ae0256018780838061e01de0187870a8061e04fa018781c2825c201df0feb0077c33dc01df0ce90077c202401df07bd0077c03bc1025012b8347804ae0d0a012b8296804ae0476052a8023c0da4008f09710023c0a141205000f87b18003e0816000f80178003e06b6000f81ce8003e19a6000f81cb8003e0856000f83868003e0e06000f83ee8003e087a000f821f8003e0f26000f864e8003e1932000f83f18003e1faa000f819e8003e0e8a000f819f8003e107e000f81a68003e06ae000f83e18003e15ca000f83df8003e001e00478023804ae01a2012b81fd804ae0256018780c3809ee0d1a027b8118809ee020a027b821d809ee2016027b8804809ee04de027b8481809ee140e027b87b6809ee1252027b8397809ee079e08ea8118c3d8c0463040f0118c325404630c970118c324c04630dbd0118c1ef419d1018787b18061e07f6018783ee8061e1faa018783e18061e08160187853d8061e1022018783e08061e192e0187872d8061e1caa018786f18061e04de018781988061e1ee608cc8095c3d8c0257042b0095c0e5c02570cd30095c0e740257002f0095c102c025707030095c003c0257070d0095c011c025700d10095c0fec025707dd0095c3f54025707c30095c32740257083f0095c10f40257043f0095c0cfc025707450095c0cf4025707e30095c3264025706f30095c1bb4025704210095c04540257012b00c3c29ec030f081100c3c1f04030f081300c3c325c030f0e5b00c3c3954030f0ceb00c3c1f14030f084b00c3c378c030f026f00c3c348c030f0cd900c3c0f3c030f03cb00c3c0cc4030f088d00c3c2cd4030f0b3900c3c2d34030f07bb00c3c24bc030f080900c3c375c030f01870118c35441ca5012b87b1804ae03a6012b8215804ae072e012b8669804ae073a012b8017804ae0e1a012b8381804ae001e012b8023804ae0fba012b83f1804ae0f26012b83ca804ae0256023183de808c60f82023183e2808c61a4602318446808c6169a0231855b808c60fd602318025808c6047602318075808c614fe07ee8095c3d8c025702090095c074c0257042b0095c0e5c02570cd30095c0e740257002f0095c102c025707030095c003c0257070d0095c011c025700d10095c0fec025707dd0095c32740257083f0095c2b940257043d0095c10fc0257033f0095c1d140257033d0095c1f8c025707930095c1bcc025706ed0095c396c02570e550095c33ac02570de30095c09bc0257040f0095c0f3c025703cb0095c0cc40257092f0095c04ac046307630118c047c0463085f0118c1794046305e90118c356c04630e9b0118c2eec04630f370118c296c046301b5075d404ae03a6012b83ee804ae0fc6012b83c9804ae0f2a012b8095808c60bb602318800808c60bba023182ef808c6027a0b788095c0454025707dd0095c1f8c025707950095c212c02570cd90095c1eec025701870095c04ac0bcd018783ca8061e14fe018780fb8061e03a6018783c98061e030e02318446808c6196e0231855b808c61a06023183eb808c60fde0e5880c3c1f8c030f079300c3c1e54030f0d2300c3c1fdc030f0e5900c3c29bc030f0d33043f403460fba00d183f180346193a00d183c9803460f2a00d1821f80346087a00d182108034601a2018786918061e0f8a018783e08061e14e2018785398061e18ce018783de8061e14f6018783468061e19460187808a8061e03a6018784258061e19b2018783dd8061e02560187807b8061e0fd60187855b8061e15720187855d8061e1bae018780938061e1aa20187808e8186a02570c9d0095c10fc0257043d0095c108402570d5b0095c2ae402570abb0095c375c025701270095c35440257011d06894049e18d60e82807bc1a3401ef0b99007bc012c01ef07f70537403460fba00d187ea80346111a00d185a680346156e00d183f580346047600d18068803de022a00f783c7803de020200f7864b803de0d1a0a7a8068c08ec01a30b370068c2cd401a307dd0068c3f5401a307c30068c1f8c01a300d1007bc29ec01ef0811007bc204c01ef0815007bc325c01ef0cd9007bc1e3c01ef07bb007bc074c01ef0dd7007bc03ac01ef0097007bc35440b8900d1811d80346166e00d1859a803460fba00d183f1803460d1a00d187a080346020200d1853f80346022600d180e98034601d600d183f7803460f8a00d183e08034601a200f783de803de1bae00f7866c81eea01d7013d0075c06841331) (ReplayFast.packedGroup 3 0x95f0068c0344050b02310142c3254050b005b0142c0a14051302890154c23941b99029187b180a46005e0291809580a461ed2029183f180a4606ae0291821e80a4619a60291821f80a46067e029183a280a46067a029187ea80a461932029183c980a460f2a0291800780a460816029181ad80a46073a029181cb80a460856029181fd80a46030e0291811880a4604f60291808280a4602460291850380a46079e101280c3c3d8c030f03fb00c3c00bc030f0f6900c3c10f4030f0cd300c3c10fc030f033f00c3c0cf4030f0fd500c3c3264030f040b00c3c0e74030f070500c3c061c0523028d0148c396c052300ef0148c1ef40523085d0148c20240f81028d87b180a3606660e14813dc3da404f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b86648016e0fae005b855b8016e111a005b86918016e0f8a005b83e08016e19ee005b853d8016e051e005b802d840fa01a30f630068c1f8c01a303550068c0d5c01a3043d0068c334c01a3043f0068c0cfc01a307450068c0cf401a30fd50068c003c01a3040b0068c00bc01a3035b0068c0e7401a3039b0068c0e5c01a3042b0068c281401a3) (ReplayFast.packedGroup 1 0x16e1ec6005b83428016e0d1a005b83488016e081e005b821e8016e19a6005b821f8016e067e005b83a28016e0f26005b83ca8016e06b6005b81ce8016e0246))))
def a4 : List (Nat × Nat) := [(7,0x3fc1f00ef06783001720a9), (35,0x10007b03841bc0d70680318172099), (45,0x7142000ff077833c1760b905b810407e03d), (104,0xe283fc1f00ef06783001720b602080fc074020), (117,0xb802000f2071037013c092030), (119,0x1978c6c0ba057027808203f), (123,0xd6017006603200f2071037013c08203e01800bc05a020), (147,0x55409701c80dc06402780f806e03001780b4024004), (149,0x14007f83e01de0cf06002e4102041), (195,0x5001fe0ef06783001720b70540200082021), (280,0xc6c0de06a02d815c0a0047021008203f), (317,0x2800fc07c03c01ca0de067830016c0ae054028011c0800370104070030), (326,0x3fc1a80cf05b828013e084), (328,0x28010007f83e01de0cf06002e4082021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bb83d780aee0f6202bb818d80aee100e02bb840e80aee101a02bb840d80aee103208168158c3b4c05630ca70158c375c10dd02a983ef80aa61e3a02a9867880aa6052202a981f580aa61bb202a9860880aa607ea02a9802280aa619ce02a9812982582052302890148c19dc05230a3b0148c26dc052307ef0148c0f940523036106e440a2613ce028984c380a260fde028981f280a2606c20dc88142c30f4050b0f3f0142c19dc1849027b87b1809ee0fb6027b8085809ee1de2027b83de809ee107e027b8572809ee0fbe027b8342809ee0cda027b8448809ee0fc2027b80fb809ee022e027b808a809ee0222027b8210809ee1096027b803e809ee1112027b877f809ee1e6a027b8657809ee19b2027b8069809ee012a027b804e809ee0f76027b8358809ee14f6027b86eb809ee159a027b8815809ee1576027b8737809ee0fd60ab680c3c3d8c030f083f00c3c2b94030f07df00c3c1a14030f07db00c3c19b4030f089100c3c1f84030f01f700c3c045c030f011500c3c0444030f042100c3c1f04030f0a7100c3c2c7c030f07bd00c3c29e4030f084b00c3c1dd4030f09db00c3c33ac030f0cd900c3c3f94030f0ce900c3c2c6c030f009d00c3c3b3c030f07bb00c3c034c030f0f3500c3c32bc030f102b00c3c1ac4030f0dd700c3c2b34030f0abb00c3c39bc030f07eb055b406160fbe018583ed806160cda018583f08061602320185808b80616022a0185808880616021e01858085806160f96018583e2806160f820185853880616163e018583de8061614f201858425806161386018583ba8061613b6018586758061619b2018587f28061619d2018581f58061601ca01858767806160f760185878e8061601a601858424806161e6a01858657806161cda01858678806160d62018586eb80616170a018585718061613ce018581f28061614de018581b08372200f30f63003cc016c00f30209003cc07dc00f301d3003cc045400f3000f003cc102c00f306f1003cc1bbc00f306ed003cc00bc00f30cd3003cc108400f3035b003cc0e7400f3039b003cc0e5c00f3042b003cc0fec00f3012b003cc1c1400f30187003cc1f6c00f307df003cc1f8400f30d05003cc224400f302fd003cc01e4030b07d100c2c1f34030b07c700c2c1f0c030b07bf00c2c09dc030b0e5b00c2c061404f707bd013dc1f2c04f707c503e0409de07f602778475809de0ece02778135809de051e0e4a80c2c1f3c030b083f00c2c2b94030b07d100c2c1f34030b07c700c2c1f0c030b07bf00c2c0fec030b0e5b00c2c3e94030b0f6d00c2c1ef4030b0b1d00c2c203c030b081300c2c1dd4030b040300c2c0254030b009d00c2c039c030b081100c2c40ac030b025900c2c3af4030b08d900c2c288c030b041b00c2c10a4030b039500c2c1fdc030b093900c2c2eec030b085500c2c1f5c030b0f6f06d4401e6112200798682801e60fc2007981fd801e6111a007985a6801e6156e007983f5801e61e2e007983eb801e61a920079858b801e600f600798039801e600f2018580358061604de01858269806161df6018580c283bb204df08eb0137c1d9c04df026b0137c0a3c0885023f87b1808fe099e023f8225808fe179a04d680c3c1c14030f03fb00c3c1084030f043d00c3c10fc030f079500c3c1e4c030f0c9d00c3c1f8c030f0fd500c3c0cf4030f074500c3c0cfc030f083f00c3c1f0c030f028d00c3c1efc030f0e5b00c3c3db4030f07bd00c3c09bc030f07c100c3c1f14030f0d2300c3c2234030f0b4d00c3c2adc030f010103f5404ae03a6012b8210804ae0856012b83ee804ae087a012b821f804ae0f2a012b83c9804ae0fc6012b87ea804ae067a012b819f804ae06ae012b8118804ae01a2012b83e2804ae1a46012b8446804ae169a012b855b804ae0fd6012b811d8040601d6010183f78040614fe010186dc8040610aa010180ca82d0a01a307dd0068c10f401a301170068c045401a301110068c1f0401a30a710068c29cc01a307bd0068c212c01a30e190068c33640f75005b87b18016e001e005b82058016e0de6005b83748016e0dde005b83768016e005e005b81ad8016e0732005b81ce8016e0736005b86698016e072e005b82158016e0256005b87b48016e087a005b821f8016e0f2a005b83c98016e1932005b83f18016e1faa005b819e8016e0e8a005b819f8016e06ae005b81aa8016e00b600d181e580346078e00d180688040607f6010180c380406140a010184af8040604620101813d804061a7a0101842e8040607a601018499804061b16010181bc804061b9e01018080808fe1012023f8451808fe0f82023f8035808fe0f7a0ce88080c0c94020303230080c1b5c020302a70080c373402030a010080c236c020302770080c253c0203023f0472403461ec600d1802d80346079200d181e380346079600d1801780346025600d187b4803460fc600d181aa8034606ae00d1821e8034619a600d1821f80346067e00d183a280346067a00d187ea80346193200d183c980346001e00d18205803460de600d18374803460dda00d181ad80346073a00d181cb803460f1e00d18080803460d2200d183428034601a20285838280a16050a0289819280a2606460289836b80a261b9a0289814480a4619ee029183e280a461a460291844680a46156e029183eb80a4607a60291849980a4618f20291839a80a461b9e0291813f825c2051307050144c3b84051301650144c3fec05130387063c40a161ec60285834280a160d1e0285807780a161ee60285840480a161c2a028587c780a160f82028584a780a160f7a0285815d8339a00b70f63002dc00bc00b7012b002dc3da400b7043d002dc334c00b7043f002dc0cfc00b70745002dc0cf400b70fd5002dc326400b7000f002dc102c00b706ed002dc0e7400b70397002dc0a4400b7078f002dc040400b7040f002dc1a3c00b70685002dc034400b7005b0142c03bc050b0f730142c2024050b0f8f0142c1f04050b094f0142c1ef4050b0ce70142c0aec1c29) (ReplayFast.packedGroup 3 0xed7015dc0f8405770cf1015dc3764051102a9832980aa60cb602a986eb83cd204f70891013dc1f7c04f70685013dc061404f707cf013dc061c04f707c5013dc1f6c04f7066d013dc27c404f70d05013dc1f8404f707dd013dc044c04f70111013dc043c04f7010b013dc1ef404f70a79013dc33ac04f70fe5013dc33a404f70ef1013dc09ec055302a9015dc198c0577007f015dc032c05770cd9015dc1eec057702b1015dc0aec058300090160c232c05830ae306eb40aee07d602bb83de80aee19e202bb814480aee0ca602bb833b80aee0cf602bb832c80aee109e02bb840280aee19ce02bb832880aee16de02bb83dc80aee137602bb83db80aee14f602bb83da80aee04b202bb83d980aee12c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x370148c3e2405230ef10148c32bc052300d30148c0a1405230291015dc1ac405770f5b015dc385c05770441015dc351c1599028983ed80a26021e0289808580a2619d6028987f280a2619d20289866c80a260f760289815480a260576028986eb80a26194e028981f580a26004a02898144833c20577010b015dc261c0577010f015dc3cd40577) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3eb0148c1f7c052307750148c0274052309db0148c1f34052307c70148c1f0c052307bf0148c212c05230cd70148c1f6c0523066d0148c045c052301110148c042c0523) (ReplayFast.packedGroup 0 0x5230f630148c0454052308910148c270c0523))))))
def a5 : List (Nat × Nat) := [(45,0xa003fc1f00ef0678300172041), (60,0x7f83e01de0cf06002e4082021), (104,0x18d02820b605702a010806e02780f8070030), (128,0x35899742e00cc06402000f2071037019009e030), (149,0x5041f00f007783941bc0cf06002d815c0a80500104070030), (194,0x6860e205041e00cf06002b81500a004f02600dc03e01e00e0060020), (195,0xd5e6340e205041fe0f807803981ca0ae054027813006e02080e0060020), (287,0xe2032013004800f0070030010), (311,0x37819e0be05d828013e09804b0070030010), (315,0xba40de06782f817609f04c0258082021), (317,0x34417e038814107f83e01ec0f407803981ca0cf06002f01640ae054029014009e04c025812806e02080e0060020), (322,0x155025011801b80c0052026010006402c00a), (324,0x3441974ba01c40a083c019e0c005702a014009e04c00f807803801800bc044020), (328,0x3579a20cba1c40a083e01e00cf06002b81500a004001b80c804101c00c005e029013008003e019), (340,0xafc1c40a080f006002f010007c032015), (344,0xafc1c408f00f804001f00c803800c004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e381638078e131201e385728078e0cda01e383f08078e021a01e383ba8078e138601e380698078e1f1201e3804e8078e01ca01e380158078e19e201e383be8078e059201e386eb8078e1e6a01e383218078e0c8a01e384628078e103e01e386738078e03c602cd834e80b36059602cd874d80b360fd602cd880580b36170602cd855b82fba05930f630164c1ac40593063d0164c131c059301dd056640b1e1ec602c7842580b1e0cda02c7803e80b1e111202c7865780b1e1de202c7859d80b1e01a602c7804e80b1e1bae02c7835880b1e157602c7856680b1e156e02c780ee81faa030f089100c3c0454030f084b00c3c1f7c030f068500c3c1f6c030f010b00c3c1f04030f0b1f00c3c061c058f07bd0163c1dd4058f09c30163c1f3c058f0ceb0163c3f94058f0ce90163c3364058f04030163c2c6c058f00250163c1eec058f0cf10163c0aa4058f09e70163c261c058f09890163c29bc058f03e50163c105c058f03610163c4124058f08d90163c1d14058f073d048440a461096029183f080a460fbe029183ed80a46107e029183e780a460f96029183e280a460f820291858f80a460f7a0291853c80a4613b6029183ba80a4619d6029187f280a4619d20291866c80a46050a0291807280a460f760291873680a461092029186eb80a460d2a0a90812dc1f7404b707db012dc0bfc04b70d05012dc1f8404b7035b012dc0e7404b70397012dc29c404b707c5012dc1f2c04b707cf012dc20fc04b70ae5012dc096c0523043b0148c4024052303b104764096e1ec6025b81ce8096e14e2025b83e28096e0856025b81cb8096e19a6025b81cd8096e005e025b83768096e0dde025b83748096e0de2025b83798096e0816025b80078096e00b6025b803c8096e0fba025b83ed8096e05fe025b817e8096e0e0a025b80ab8096e1122025b80fb8096e03a6025b808c8096e0222025b80878096e0216025b80868096e0522025b83e88096e0f9a025b83e38096e1026025b83de8096e14f2025b86758096e1fca025b86748096e04b602c782f180b1e099202c782c080b1e19b202c783dd80b1e1bae02c7803f80b1e058e02c983f780b26034a0f0c803fc18fc00ff007f014240b1e0fba02c7838280b1e19d602c7816080b1e19e202c783ed80b1e1de202c7817e80b1e05f602c783ef80b1e081602c7837880b1e0dde02c787c980b1e056202c781f380b1e16de02c781f580b1e1c3a02c7846280b1e13aa02c7867380b1e0f5602c7813280b1e067609508160c1f6c05830ef10160c232c05830f310160c01fc0561025b83e88096e0f9a025b83e38096e1026025b83de8096e19d2025b83ed8096e1fca025b86758096e14f2025b85388096e0f8a025b83e58096e0f9e025b841f8096e0fbe025b83428096e1122025b82108096e1cde025b87a58096e1e26025b863e8096e0fde025b812d80b061ab602c186fa80b06177202c1852d80b06111e02c1853180b06050a02c1803f83e4a04b70f63012dc33ac04b70891012dc1f7404b707db012dc10ac04b701a3012dc3bb404b70efb012dc2e7404b70855012dc266c04b70413012dc105c04b703e5012dc002404b707f7012dc10a404b70cf1012dc0ce404b70943012dc0d0404b7034f012dc252404b70945012dc096c05830e0104a940a460fc20291810480a4603ee029180e980a4608420291844680a46169a0291855b80a460fd60291878b80a460fae029186a480a4607620291858b80a4612a6029180c280a4609c6029180d180a4610aa0291827c80a4607020e4080c2c1f7c030b068500c2c1f6c030b066d00c2c2244030b07dd00c2c07dc030b010f00c2c042c030b0f4b00c2c39a4030b016100c2c068c030b0f3d00c2c1534030b0c0f00c2c369c1561015783ef8055e0d0a015783ed8055e0cda015784488055e0fba015781048055e03ee0157808a8055e021e015780858055e0842015780c28055e0fa2015784468055e169a0157871f8055e156e015783f58055e1e2e015783eb8055e1a920157858b8055e02ae029187a580a461cd2029180b080a460346029180ca80a461e7a029185a180a46181e0291855880a460512029186d380a46168a054c8144c1f7c051306850144c2244051307dd0144c1f6c051300c90144c032c13d50157871f8055e169a015780ab80a2609a60289813d8135202af0b4d00abc074c02af0f9100abc38fc02af07df00abc1a1402af089100abc1f6c02af01f700abc046402af028900abc138c02af0d4700abc068c02af0efb00abc2d0c02af099b00abc056c02af01570148c1abc05230e79055840a26169a0289859c80a26166e0289844680a260fc2028983ef80a260fb60289808a80a26021e0289808680a261ea2028981f580a26004a0289813d80a261512028986fb80a2609ce0289822280a2619ae0289879a80a2606c2028986e480a261c3a0289850b80a26110e0289832f80a26008a028985b980a261a2a0289852e82ac204f707db013dc045404f70d47013dc3aa41685018587b1806161122018583ef806160d0a018580c2809ee0f9e027b80c3809ee0f8a027b841f809ee15ca027b83f0809ee0fb6027b808a809ee0842027b83e6809ee0f8e027b83e1809ee0f7e027b813d80a2610260289842580a2619ae0289814480a46163a0291840780a460eea029184ed80a46012a0291804e80a4601ca0291840880a4620560291814880b06178a02c183ff80b061f1202c1865780b06178e02c1816080b1e1bf202c786eb80b1e0c7a02c7834d80b1e097e02c786a382b32058301110160c043405830f350160c2194058306670160c2d2405830a3b0160c26dc058308870160c1fbc058303e5071b40a460fbe0291844880a46022a029183ba80a46013a029184ed80a461096029183e680a460f8e029183e180a460f7e029183ed80a4602220291808580a46052202c1866a80b060f7602c1815d80b061bae02c1814280b0600720f92815dc3d8c05770641015dc18f40577069b015dc1304057704c3015dc351c1599) (ReplayFast.packedGroup 3 0x51804180146010a00518051801461326005180128014619e2005180be80146008a0051802880b2619ce02c9816580b261d9202c982d780b260fd602c9855b8312a02fb010b00bec0aa402fb098900bec261c02fb09e700bec1f7c02fb011900bec043c02fb077d00bec1e7402fb078d00bec1a8402fb02c900bec375c02fb063d00bec131c02fb09d100bec058402fb017d04e640b260d4202c9835980b260fbe02c983ed80b260cda02c9857b80b261e6a02c985ca80b260c8a02c983f580b26103e02c9834e82d2a014700e50051c028c132901e380858078e022a01e3808b8078e0fb601e383ef8078e112201e380878078e19f601e384258078e19b201e383dd8078e0d0a01e381548078e130e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8500bec028c02fb07c700bec1f3402fb07d100bec223402fb0e3f00bec2d0c02fb0ab700bec39e402fb07eb00bec320c05110051844880146022a00518425801460fbe00518342801460fc2005183ed80146022e00518087801460216005187f28014619d20051866c8014619f6005183dd801460552005184c3801461312005181638014603c6) (ReplayFast.packedGroup 0 0xbec1f6c02fb003700bec1f7c02fb068500bec224402fb07e100bec2c7402fb))))
def a6 : List (Nat × Nat) := [(40,0x6ed357974038814107c03c01500a104f02600fc06e032013808203801800bc040019), (63,0xaa812808c00dc060029010006402c007), (81,0x23c0bb01f00ec05e02b013808003e016), (171,0x38814107f83e01ec0f407803981ca0cf06002f01640ae054029014009e04c025812806e02080e0060020), (190,0x174438813a08f03e01800ae054019008202f013808003e019), (194,0x1ac438814106002b815009e04001e40e206102080b8040019), (195,0x18d038814107f83e01e00e6072833c1780ae054029814809e04c02580dc04101c00c005e020), (301,0x3880ff07c03bc19e0c005c827808202e), (317,0xd621c40a082000f207103200c005e029), (324,0x1c406002000f2058020809c040019), (328,0x1bb038813a09b04b825011e08c02b815009e04c01b807c03c01c00c005e020), (349,0x1abc2820f8078027810006a03200dc060029011007802600a), (352,0x57e2aa071025011e08c00f8060029010007c032011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cd0044c1f1c011308130044c37d4011307bd0044c055c0113008900bec299402fb0c4500bec2a7c02fb05e100bec298c02fb0e8d00bec3e4c02fb003907ba40226023200898044805f61676017d8607805f614c60a5a80abc313c02af0b9d00abc2a7c02af0a63059d4045e0fba011783ed8045e05fa011783f08045e0fbe011780d18045e1cd2011785ce8045e1336011780048045e0852011780d48045e0d5e011783558045e0fae011783ce8045e0246011781fa8045e07a6011780c58045e04d604888028c1f7c00a306850028c224400a30d050028c1f8400a307db0028c082400a301f70028c074c00a301190028c045c00a301150028c044400a304210028c33ac00a307bd0028c1f0400a307c50028c1f2c00a307cf0028c20fc00a30ae50028c078c00a3005100abc1fac02af0e6f00abc055c02fb04fb00bec204c02fb01a300bec1f1c02fb085500bec266c02fb07cd00bec13e402fb07d100bec3c5c02fb0b4300bec1f5c02fb06af00bec1aac02fb0d4900bec0ec402fb079d00bec390402fb03f500bec0e0410e1015787b18055e0fb6015787378055e19d6015783de8055e0f82015783e28055e0f96015783e78055e107e015783ea8055e1122015783ef8055e10960157803e8055e1112015784ed8055e13860157804e8055e02fa015783fe8055e152a015785168055e0d62015780d18055e0fce07f48028c33ac00a307bd0028c1f0400a307c50028c1f2c00a307cf0028c20fc00a307db0028c045400a301110028c2adc00a30fb10028c3dbc00a30ac10028c223400a30ab90028c2aec00a307d10028c1f3400a307c70028c1f0c00a308130028c2c7400a307bf0028c3aa400a30b410028c276c00a30cd70028c2acc00a30da90028c1ffc00a30a470028c28b400a30dd70028c199c10dd002b87b1800ae0fbe002b8342800ae0fba002b8382800ae0fb6002b817e800ae05f6002b817f800ae1122002b8682800ae0fc2002b803c800ae00b6002b80fb800ae03a6002b808c800ae022e002b808a800ae0222002b8087800ae0216002b8007800ae0816002b8379800ae0de2002b8374800ae0dde002b8376800ae005e002b8669800ae0842002b81ad800ae073a002b81cd800ae072e002b8215800ae02ae002b812d800ae0522002b8572800ae030e002b83e2800ae0f96002b83e7800ae0056005180288099603c602658132809c61d36027183f5809c60a3202718277809c61d52027187b7809c615660271803e809c61112027186d4809c61d4a027187c4809c608060271842a809c609ea02718229809c60a1a0271812e8288a04cb0f630132c1f7404cb07050132c33ac04cb07df0132c1a1404cb08910132c1f6c04cb02090132c07dc04cb01d30132c045404cb01130132c044404cb06ef0132c1bb404cb02a90132c37dc04cb04ed0132c203c04cb04eb0132c3cd404cb07e70132c1f0c04cb06390132c18ec04cb07c70132c1f3404cb07d10132c223404cb0f170132c2adc04cb0f510132c1f5c04cb03eb0132c009404cb0d490132c111404cb04e90132c254c04cb0f910132c099404e30a830138c0aec04e30b430138c09c4058f0a6b0163c19a416d1027187b1809c60fba027183ed809c605fa0271817d809c60fc202718377809c60dda0271867a809c616b20271846c809c604e202c7817080b1e13aa07f0815dc3d8c057707db015dc3a9405770c35015dc138405770403015dc33d411b102a9842580aa600fa02a9844480aa6195e02a984ed80aa6013a017c80f1c10ec03c7100900f1c0ec411d9017d87b1805f61cde017d8447805f602fa01e380d18078e0a2201e383f381fd202fb0f6300bec39bc02fb0d8700bec306c02fb06670566401460fbe00518342801461122005183ed80146097a0051826c8014609b60051826e8014609a6005187548014604760051803e801460346005185a08014618a2005187378014613b60051851682dea005707cb0015c1f3c0057010b0015c043c005701110015c0454005701170015c0464005708910015c1f7c005706850015c0a4400570ae50015c27c4005707db0015c074c005704210015c10e4005700510015c00ac02fb017d00f1c1dd403c7088900f1c2c7403c7055300f1c155403c707c700f1c08ec03c7028900f1c1f3403c7016100f1c057403c707d100f1c39140aa1017d8448805f6022a017d8425805f60fbe017d8342805f613e2017d83f0805f60fba017d83ed805f603ee017d80e9805f6022e017d8088805f60216017d8210805f6012a017d804d805f6013a017d80be8078e03c602a985a180aa61dba02a983e880aa6047602a983e680aa60f8e02a983e180aa6163a02a9840780aa6138602a9879180aa6034602a9862880aa6057602a9835880aa6145a0b7a80f1c1f7c03c707db00f1c19b403c7089100f1c021403c701dd00f1c034c03c7003900f1c078c055305530154c08ec055301950154c22fc055308550154c39a4055308ad0154c105c0553054f0154c1544055305570154c0f4c14a101e383ed8078e1cde01e387c98078e04760e9080bec2b9402fb084b00bec108402fb0e9b00bec1fac02fb055f00bec130c02fb0e9300bec155402fb057d00bec2d0402fb0ab300bec40ac02fb0da900bec306c02fb0b9d00bec30ac02fb003500bec192402fb066700bec2094139d002b83e5800ae0f9e002b8448800ae1096002b83ef800ae0d0a002b83ed800ae0cda002b83f0800ae0fba002b8210800ae006e002b876a800ae02fa002b83ba800ae1386002b8069800ae1f12002b8201800ae012a002b804e800ae005601e383588078e03c602a980ee80aa60d4a02a9874d80aa60fd602a9855b80aa6111a02a9855d80aa60fa202a983e680aa60f8e02a983e180aa60f7e02a9840880aa6101e02a9866b80aa6205602a9814280aa6176202a985ce80aa610aa02a987ad80aa60fde02a981f280aa60fee02a988248288a03c70f6300f1c2d0c03c70acd00f1c1f4403c70ef100f1c1f3403c7080f00f1c1f1c0f85) (ReplayFast.packedGroup 4 0x2261ec600898376802260fba008983ed8022605fe0089817e802260e0a008980288022607f2008983ef802260d0a008984488022613e200898682802260fc2008981048022603ee0089808a8022602220089808580226021a00898210802260fd6008980448039e109600e7803e8039e111200e784ed8039e138600e7804e8039e01ce011780728045e07d6011784758045e1a3a0117818f8045e0536011784768045e0876011787378045e1e260117808b80466034601198610804661db60119832c8046617b60119851f80466130a0119877c804660836011981f480466187a01198679804661c8201198677804660fae01198214804660d6a09c6808bc39bc022f0d87008bc2e74022f0a2d008bc209c022f000904e7402260fd6008983ef802260d0a008983ee802260fb60089817e8022605fe00898448802261a0a008983f08022603ee0089808880226021600898538802260f8a008983e5802260f9e0089841f802260faa008985728022603c6008987a5802261cde008980448045e1686011783fe8045e0fa2011785dc8045e0f9a011780d18045e0f8e011787348045e173a011784098045e1b2a011780048045e0f7a01178765833c201130f630044c29c4011307c50044c1f2c011307cf0044c1f74011307050044c1f7c011307db0044c19b4011301f70044c074c011301190044c04440113010b0044c102c011301170044c2d3401130d5b0044c1f440113))
def a7 : List (Nat × Nat) := [(21,0x1c407f83e01de0cf06002e413c041), (40,0x7102820ff07c03d81e00ea07303941bc0c005e02b815009f04c02580dc04101800a4040018), (68,0x76b0e205041fe0f807803a81cc0e506f033c1800b905702a013e06e02080c0052020), (241,0xe7e0ff07c03d81e00de05f02ec102041)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b81ad804ae073a012b81cb804ae051a012a80abc3d8c02af083f00abc2b9402af035700abc334c02af074500abc1bb402af002f00abc0e5c02af042b00abc04dc02af0eed00abc162402af0cd900abc1eec02af0dd700abc2b4c02af0cf100abc04a402af043b00abc402c02af100900abc281c02af0d5f00abc357402af02c300abc0f3c02af0c6106e9404a61f7607688088c3d8c0223043d0088c334c0223043f0088c0cfc0223033d0088c3274022307930088c1e54022301d30088c00bc0223039d0088c0e5c0223042b0088c2adc02230d5b0088c1fac02230c010088c3bb40223023b0088c3eec022301290088c050c022301410088c04f402230a7f0088c128c02230a6f0088c176c022306190088c1fbc022307f70088c1f140223011100abc103c02af0c6700abc33dc02af02c3070a404461ec60111821e8044619a60111821f80446067e011180e980446022a0111801780446073a011182158044601a2011186d88044613260111835783d9200a30f630028c0cc400a302c306de400c61faa003183e1800c60fc6003183c9800c60f2a00318210800c60f7a00318407800c60f82003183e2800c61a4600318446800c6169a00318808800c6156e0031808081faa00570f630015c01e40057005b0015c0824005701f70015c074c005701150015c04340057000f0015c1bc4005706ef0015c00bc00570cd30015c10840057035b0015c0e640057039d0015c0e6c005703970015c10ac005707db0015c1f74005707df0015c1f8400570d050015c0bec005702fd0015c1c140057002b0018c014400630a890018c00c402230ceb0088c138c022304ef0088c13b4022304eb0088c203c022307e70088c1f0c022307c70088c1f34022307d10088c223402230f170088c2adc02230f470088c1f5c022303eb0088c3524022308eb0088c3474022304e90088c0fd40223029b0088c0a5c02230f910088c2efc022309690088c139c02230e1d0088c275402230cd10088c0cec022309510088c0fa4022302570088c32240223016b053f400c61ec6003181cb800c606b6003183f0800c61a0a003183ee800c60fb60031817f800c6001e00318215800c619a6003181cd800c6073a003181cc800c6005e0031802d800c600f200318015800c600a20031853c800c60f82003183e2800c60f96003183e7800c6107e00318572800c603c6003181fc800c60e0a0031817e800c6112200318104800c603ee0031808a800c6021600318084800c6021a00318205800c60dda00318210800c6022200318407800c600620157856f8055e051e015785fc8055e0316015781f58055e0696015786f08055e06a6015780ab805f6111a017d855d805f60fa2017d83e6805f60f8e017d8409805f61096017d8787805f619b2017d83dd8375a02af042100abc2adc02af0d5b00abc1fac02af0c5d00abc055c02fb059500bec164402fb0e6900bec311402fb033b00bec109402fb03e504a04055e1ec6015784488055e0fbe015783ed8055e175a015785be8055e1e1e0157804283822022308910088c1f7c022307c30088c2a1c022307c70088c1f34022307d10088c223402230b4d0088c2adc022307eb0088c3c5c022307d70088c352402230b170088c39a4022301610088c0654022302890088c2d141685003187b1800c60fc200318682800c614f2003183e0800c60f8a003183e5800c60f9e0031841f800c615ca003180f1800c60fbe00318342800c61122003183ed800c6084200318673800c60cb200318088800c61c1e00318425800c619b2003183dd800c61bae0031832b800c60d2e0031834d800c615c60031855d800c6098a003184c2800c602ae003183f3800c61ea200318018833c202230ce70088c196402230a790088c1f7c022306850088c224402230d050088c1f6c0223011100bec2adc02fb07eb00bec3d2c02fb015700bec33c402fb0c1700bec277c02fb086500bec3c0c02fb0de100bec0fd41a390157832c8055e14f2015783e08055e0f8a015783e58055e0fbe015783428055e1a0a015783f08055e04d6015785498055e1a3a015781fa8055e063e015785ed8055e147e015786808055e0836015787208055e0fee015782d48055e1dd60157875582ac202230ce70088c1964022307c10088c1f14022307cb0088c1f3c0223083f0088c1f84022307df0088c1f74022307db0088c2234022307d10088c1f34022307c70088c204c022300890088c33c40223026b0088c2a4c02230d1d0088c200c022303f50088c3bac02230eab0088c278414b500898673802260cb20089860b80226160a008984ef802261eea008987818022601920089807281dd200a307df0028c1a1400a307dd0028c1c1400a307db0028c0bf400a302ff0028c224400a309f10028c341400a307e10028c045400a301110028c042c00a3010d0028c102c00a306ed0028c01440113008900abc2adc02af088d00abc1f4402af07cd00abc1f1c02af011700abc29c402af081300abc1f1402af07bd00abc1f2c02af07cf00abc20fc02af0abb00abc3ebc02af0ac100abc336402af07bb00abc375c02af015700bec339c02fb065900bec3d3c02fb080300bec3b2c02fb0cf100bec305c02fb09df07c94055e1ec6015781fc8055e1122015783f08055e0fbe0157856f8055e051e015785fc8055e1006015780c58055e0012015780a98055e07d60f52808cc1f84023307df008cc0394023307db008cc339c02330659008cc26140233064f008cc2cec02330f93008cc00e41ee90117855b8045e07f2011783ee8045e0fb60117817e8045e0fc2011783ef8045e0816011783768045e10960117803e8045e1112011784ed8045e13860117804e8045e01ca011781f58045e11d60117868e8045e0536011780738045e1576011787d78045e1e52011780018045e000e011780048045e104a09ce8073c100c01cf07cf0073c1f2c01cf07c50073c1f0401cf0b1b0073c1ef401cf0ce70073c196401cf0a3f0073c261401cf0a7d0073c0fa41445) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x43f0095c10f4025700790095c064c025701090095c04ac026b0135009dc046c0277013b00abc0b0c02af02bf00abc33c402af0b5f0675404ee107e013b8572804ee2016013b8401804ee201e013b8555804ee02760157874d8055e034e0f58809ac3d8c026b0cd3009ac3274026b0abb009ac2234026b083f009ac1e4c026b0795009ac10fc026b043d009ac00bc026b0397009ac29bc026b07f7009ac3544026b011f009ac055c026b0587009ac3364026b07bb009ac375c026b0ad3009ac33c4026b02c3009ac0af4026b100b009ac1874026b0ceb009ac04d402d70aab0629404ae1ec6012b8015804ae087a012b8669804ae087e012b819f804ae067a012b802d804ae001e012b8205804ae005e) (ReplayFast.packedGroup 2 0x11b808e8046e023601358437804d6195a0135852d804d6009e09a48095c3d8c0257039d0095c00ac02570cd30095c102c0257000f0095c016c025707e30095c04440257088d0095c348c025707c50095c29c40257042b0095c0e5c0257002f0095c074c025700310095c32740257))))
def a8 : List (Nat × Nat) := [(21,0xe203fc1f00ef0678300172041), (24,0x174438a17007c03c01ca0c005401b8082030), (40,0xff07083781a80bb04f824411c084), (68,0x1740aa812e08e04601760b704e02600dc03e01d80e006e0300178080032011), (115,0x35704701ca0bc057027007803b0158080034019), (136,0x38187142820ff07c03bc19e0a80278104070029), (139,0x76a0e204b825011c07803941bc0be05c82b813e06e02700f807803001780a4040019), (140,0x1740aa81c4094047023009c04c00f007003001580a4040019), (141,0xe046af2aa047818a056027812408a03e010007c01c006), (148,0xd5e17007c02000e206e0278134060029), (149,0xff07c03bc19e0c005c827c082029)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55853a801560f96005583e780156147a005586a280156153e005584ee80156164600558592801560fee005581bd8015604c60055866e833ba009f0f630027c19b4009f0a750027c1f2c009f07cf0027c07bc009f01f30027c07d4009f020f0027c28f4009f0b430027c1f44009f07cd0027c202c009f0a710027c2c7c009f084b0027c306c009f0caf0027c034c009f09db0027c199c009f06b10566400f61ec6003d869d800f60fbe003d83ed800f60cda003d82c7800f60b4a003d853c800f60b46003d83e0800f60fce003d8405800f60f9a003d83e8800f6111a003d86a4800f60b4e003d835a800f6045e003d801a800f603ea003d8107800f6147a003d86a2800f6010a003d80ee8034a006b0033001ac08bc006b06b5001ac1f7c006b068b001ac2234006b0d3b001ac1f74006b07db001ac2304006b0f17001ac3ef4006b0b2f001ac081c006b009d001ac2d14006b01fd001ac39e4006b00cb001ac320c1065003380f9800ce040a0f168011c2234004707df0011c1f6c00470f510011c2e9c004701f307de4007e1ec6001f83f28007e0fba001f83828007e19d6001f83ed8007e05fa001f817f8007e1a0a001f83f08007e0fbe001f82058007e0842001f87468007e1526001f86738007e19e2001f84368007e1982001f80278007e07d6001f868e8007e07ea001f818f8007e11da001f821d8007e07a6001f80198007e006a001f82c78007e19da001f800f8008e0046003d8582800f61e06003d802982ca2006b07e5001ac1f74006b07db001ac0024006b0035001ec068c007b0cb5001ec0724007b01cf05ce400d60fca0035853a800d60f96003583e7800d60fd6003582ea800d60c220035873d800d618d2003580e5800d6039e003580e88045a00670cc10019c33ac00670ce70019c196400670033001ac00d4007b0a53001ec0154007b0091001ec07ac007b0201001ec3dd4007b098b001ec0324007b00cd001ec00f400f30079007fc348401ff0aeb007fc3c8c01ff0e21007fc007c0ba9007987b1801e60cb20079853a801e60f96007983e7801e60b4a007982d1801e60b4e007980ae801e60fce0079835a801e6175e007985bf8296a009f0f630027c1f7c009f07db0027c013c00f3058f003cc169400f30a79003cc168c00f30e7b003cc1f0400f307e7003cc202c00f307cd003cc1f4400f3088d003cc352400f30f51003cc169c00f301f3003cc08141e2d004f86608013e19d6004f86738013e0cb2004f83ef8013e0012004f8027801e61016007983e6801e60fa200798446801e61a920079855b801e60fae007983f5801e60d6a00798117801e60346007986d1801e616fe0c828027c33ac009f00090027c3304009f0ce70027c1f7c009f07db0027c29c4009f0b1f0027c39ec009f0c3f0027c2d04009f00a90027c029c009f00ad0027c3ab4009f0f750027c2bac1c41003187b1800c600560031853a800c6001e00318017800c619a600318210800c6073a003181cb800c60856003184f8800c6087a0031821f800c60f2a003183c9800c619320031867e800c6112e00318691800c61f160031819e800c60e8a0031819f800c6113e00318405800c6111a0031859a800c6166e0031859c800c6169a003183e0800c6156e003183de800c60fd60031866c800c60346003183dd800c61bae00318635800c60062004f80808013e038e004f80e88013e03ae004f80ec8013e03f2004f81068013e15ba004f82078013e009e00798674801e600b600798441801e601fa007981fd801e605860079803c803fe02860bca807ec3d8c01fb028d007ec34f412bd00798405801e60f82007983de801e6057e00798161801e619d60079864682f2a00b70f63002dc223400b70ab7002dc1fac00b70141002dc2d7400b7005b003cc257c00f30d3d003cc0fec00f302b9003cc38f419cd005b83828016e051a005b86758016e07f6005b80b081dba009f07c10027c1ef4009f0b4d0027c102c009f06f30027c1bb4009f00fd0027c03fc009f0c6f0027c2264009f0a730027c1c14009f0ceb0027c013c00b703b1002dc011c00b70933002dc220c00b7041b002dc05041951004f84468013e156e004f83f58013e169a004f865b8013e1102004f86818013e115a004f86488013e0bd6004f86418013e026e004f80928013e1d8e004f80978013e0d520d448023c0f4c0245003187b1800c6005600318669800c613e20031867e800c60f26003181ce800c60f2a0031844b800c614ea00318691800c6166a0031859b800c6193200318405800c60f82003183de800c619b2003183dd800c61bae00318635800c6111a0031855b800c60fd6003181cb800c6169a0031821e800c6087e0031819f800c60e8a0031819e800c61f16003181aa800c6069a00318007800c60de600318376800c606b60031821d800c6045e0031811c800c6110200318441800c6024600318507800c6140e003186af800c61132003186e7800c6079a0031820d800c606fa00318023800c619ce003184af800c619d60031832c800c60062004f86748013e00ba004f807e8013e18de0cb28018c09f40063028d0018c0e1412e1002b87b1800ae001e002b8017800ae19a6002b8210800ae072e002b8215800ae00b6002b80e9800ae0056003183ca800c60f26003183f1800c60062004f853c8013e0f82004f83e28013e1a46004f84468013e169a004f855b8013e0fd6004f811d8040200630f630018c10ac006303970018c334c0063002f0018c003c0063005b0018c074c0063002b0018c00c4009f043d0027c10fc009f033f0027c1f8c009f0c9d0027c1e4c009f07950027c01e4009f01150027c043c009f040b0027c0e74009f01110027c2234009f0abb0027c348c009f07c50027c29c4009f012b0027c33dc009f0ce90027c0344009f0f670027c212c009f002d0027c1c14009f0cd90027c33ac009f07bb0027c3384009f0dd70027c046c009f0a6f0027c1fdc009f0d510027c047c009f086f0027c32b4009f0a5b0027c013c1349) (ReplayFast.packedGroup 3 0x9b3002ac2b5c00ab0a9f002ac3aa400ab009d002ac02b400ab00ed002ac39e400ab067104df4013e1ec6004f80d18013e0fca004f869d8013e0fbe004f83ee8013e0fb6004f835a8013e045e004f861c8013e009e005585128015610760055864880156115a005583f38015601960055802a801e6111a007987e6801e6165e099a802ac08bc00ab01a3002ac1f9400ab0d3b002ac107c00ab07df002ac1f6c00ab0a75002ac1f4400ab07cd002ac1fbc00ab080b002ac1f0400ab0a71002ac305400ab0a7b002ac015400f301ff003cc083400f30203003cc081400f30cb5003cc215400f30f31003cc2d1400f3084b003cc20a41395005587b1801560fa2005583e680156045e0055835a801560fbe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79002ac19c400ab0679002ac199c00ab08b5002ac34fc00ab00ad002ac248400ab0b3b002ac026c00ab004d002ac2e8400ab01f3002ac10d400ab0055007fc10ec11d90079803e801e6034600798336801e6137e007985d2801e6015a007980ee801e6168a0ad6802ac2adc00ab07db002ac01f400ab01a3002ac34ec00ab07df002ac30e400ab) (ReplayFast.packedGroup 1 0x27c1f94009f0d3b0027c3414009f07df0027c1f6c009f0a750027c1f2c009f07cf0027c068c009f004f002ac183c00ab0d65002ac175c00ab07d7002ac01f400ab))))
def a9 : List (Nat × Nat) := [(15,0xba00ff07c03c01ca0e106f033c1800b905702a013e0710370138080030), (17,0x75635887101f008003e81d00e206401f00c005e00e), (21,0x3fc1f00ef0678300172041), (24,0x3fc1f00ef067830017204f), (25,0x1ac438812f03e81e40e2064), (26,0xeac6b10e205e01f007d03c81c40c803801800bc03e019), (30,0xe203fc1f00e106002b81500710320100070030014007c032016), (35,0x1fe0fd07603841760b9), (39,0x1fe0fc07b03981c20de067830015c0a803c81c40dc0640270100070030014807c032016), (45,0xd625d00b003fc1f00d4067830017c0b9054027c10808003881840a804f), (60,0xed46af03c81c40c803e01d80e006e03001780a4048016), (126,0x3fc1f00d4067830017c0b9054028013e084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b002ac1f3400ab07d1002ac223400ab0b17002ac2d0c00ab0ab7002ac065c00ab07eb002ac08e400ab01dd002ac368400ab099b002ac10a400ab08d7002ac236400ab026704a7401361ec6004d83f0801360fbe004d80728013601be004d804a801360806004d83ed8013600fa004d873d801360cda004d86828013614ea004d83e5801360f9e004d841f8013619b2004d83dd80136009a005582dd801561d1600558401801561b2a00558265801560c12005583f380156032a005580ee801561bae0055859d801561242005580488015601b2005580f78015604060055806980156175e005587f2801561c4200558305801560316005584758015619ea005581478015607f6005584b4801561ce208d88026c3d8c009b0cd90026c1eec009b07db0026c01f4009b0e7b0026c1f7c009b066d0026c29d4009b07cb0026c1f3c009b004d002ac375c00ab0655002ac190400ab063d002ac1a6400ab069b002ac133400ab0acd002ac3b2400ab0239002ac077400ab08bf002ac07d401a5004d83ed8013600fa004d859d80136009a0055855b801560fd6005580d1801560472005580b0801561242005580f780156144a0055845f83512009b0f630026c100c009b0d050026c1f84009b07df0026c29d4009b07cb0026c1f3c009b088d0026c3154009b07d10026c33a4009b07cd0026c062c009b08eb0026c202c009b031f0026c0a3c009b09690026c2c6c009b0d010026c33d4009b08d70026c099c11b1003d83f2800f61a0a003d83f0800f60fbe003d83ed800f614ea003d83e5800f60f9e003d841f800f6169a003d86ad800f60b42003d85ea800f61d1e003d82e9800f60a06003d8306800f60c0e003d83e8800f61cf6003d803e800f602c2003d862a800f60f9a003d82b5800f61016003d83e0800f60f7a003d801e80136063e004d81478013611da004d87028013619ce004d821d8013610da004d832c801360092004d83ba8013613b6004d804e801361676004d84478013603320da28024c02a4009300a707a7400f60fb6003d803e800f61cf6003d868e800f60ece003d81f5800f604d6003d81fd800f61386003d8678800f600120c2e800fc3d8c003f07e5000fc1f74003f0705000fc1f6c003f02fd000fc0bfc003f0d05000fc1f84003f07df000fc29d4003f07cb000fc1f3c003f083f000fc2b94003f07d5000fc102c003f004f000fc007c007b0bbb001ec2d34007b0d5b001ec1684007b0bd5001ec3a3c007b05d3001ec140c007b060d001ec1a2c007b06b5001ec1f44007b0e7b001ec01f4007b07cd001ec202c007b07c1001ec1ef4007b004d001ec00f4009301990024c1ff40093009d0024c07f4009307750024c20d4009300a70024c02b4009300ed0024c0fd4009309b70024c19dc009300550024c3a3400930a930024c3474009307670024c339c00930cf10024c3784009303fb0024c012400bb09df04324015619d2005587f2801561fae0055854f8274a007b07db001ec01f4007b003d002ac02b41241004d8405801360f82004d83de8013600fa004d8345801360cda004d853a801360f96004d83e780136107e004d83ea801360012004d859d801361796004d804d801361526004d8674801361fca004d80268015617460055841a8015603fa07fc801ec3d8c007b0b4d001ec1f44007b07cd001ec202c007b07c1001ec1ef4007b07db001ec01f4007b0e7b001ec3a3c007b07df001ec19b4007b07e1001ec270c007b0775001ec276c007b00ff001ec0fac007b00e5001ec2cec007b0ce9001ec2484007b0e8d001ec2a4c007b08eb001ec3efc007b0091001ec023c007b0821001ec339c007b0cf1001ec0fec007b0bed07814007e0fca001f83f08007e1a0a001f83ee8007e0fb6001f817f8007e009e001f85428007e0f86001f83778007e0dda001f82108007e003e003d83de800f6101e003d858e800f60f82003d8409800f61016003d873d800f60f9a003d83e8800f6111a003d855b800f60fd6003d83eb800f60346003d860a800f6045e003d87e6800f60066003d8408800f61336003d83ba800f60852003d8201800f611ae003d846c800f604ce094e800fc1f94003f07e1000fc3414003f07dd000fc1f6c003f02ff000fc013c003f0705000fc0bf4003f02fb000fc102c003f06f1000fc1bbc003f06ed000fc33ac003f001f001ec33a4007b0fe5001e4013e07a6004f81d8823b2007b0421001ec1f94007b003d0027c34ec009f07db0027c29d4009f07cb0027c1f3c009f083f0027c013c00ab07eb002ac175400ab04cd002ac161400ab0611002ac2adc00ab0f6f002ac01f400ab0cd9002ac223400ab07bb002ac1f4400ab0dd7002ac1f3400ab0111002ac19ec00ab0679002ac045400ab0da9002ac015400bb09bf002ec270c00bb09db002ec023c00bb01cf002ec009400bb0b3b002ec3cfc00bb0c13002ec2f2c00bb09d3002ec0fec00bb005d008bc104c022f0417008bc14e4022f0903008bc2d84022f043b008bc21540bf1011583ef804560d16011583ed8045600fa0115869d804561d520115804e8045603fa0115805680456106a011584db80456009a0b3a8088c1fac02230ab70088c2234022307d10088c1f34022307df0088c1a2c022307db0088c17540223007d0088c29d4022307cb0088c1f3c02230f6f0088c34ec0223066d0088c20fc022300ff0088c029c022300ad0088c0814022300550088c3cc4022301970088c36a402230bcb0088c2bbc0223009d0088c07f4022309c50088c20d40223041b0088c0fd4022300450088c2d1c0a7100ff84e1803fe195e00ff84ed803fe116a00ff861e803fe0cce00ff832d8208200ab07eb002ac2adc00ab088d002ac1f4400ab07cd002ac34ec00ab07df002ac1f6c00ab05d5002ac01f400ab0b97002ac16fc00ab00a7002ac074400ab00ad002ac304c00ab0f31002ac248400ab0413002ac2f2c00ab03e5002ac003400ab0b3b002ac17c400ab0eff002ac412400ab03fb002ac372400ab0dd9002ac0cec12a1) (ReplayFast.packedGroup 3 0xa90048c1f94012307db0048c01f401230a750048c1f2c012307cf0048c0174012307eb0048c1334012305850048c2adc01230cd90048c1eec01230dd70048c315401230091004dc26dc01370009004dc38440137086d07a7402461ec600918052802460ce200918333802460092009187088024602a60091803b8024615960c8c802ec068c00bb0239002ec058400bb09bf002ec19e413650055844680156162e0055855b801560fd6005580d1801560472005580b080156137e0055833c826ca009b07db0026c01f4009b0e7b0026c1f7c009b0a850026c1f0c009b09c30026c1dd4009b0b450026c212c009b09db0026c0fac009b04030026c0254009b004d002ac1ef400ab0811002ac1f0400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x80b0001c1f04000707bd0001c0244000705830001c132c000706090001c3364000701a30001c3314000707bb0001c248400070be70001c375c000703e50001c0034000700030003c001c01530a7b0054c17b4015310490054c026c01530dd90054c27540f55009b83788026e0dde009b819d8254201230f630048c07cc012300ad0048c029c0123) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4210001c1f74000702ff0001c0bf4000707050001c00f4000702fb0001c102c000706ef0001c1bb40007004d0001c02b4000701f30001c0154000707d10001c1f340007) (ReplayFast.packedGroup 0 0x1c1f94000707db0001c01f40007))))))
def a10 : List (Nat × Nat) := [(1,0x3fc1f00f007303941c00de06783001720ae05401b809c04001800bc052019), (15,0xff07c03c01d40e607283841bc0cf06002e415c0a80370138080030), (30,0x1fe0f807b03c01c00de067830015c0a804c02580e006e0320138080030), (36,0xe046af2aa071025e06101e00a403a019), (39,0x3fc1fa0f6070837817c0bb), (42,0x1ac42f012807c03800e203801800a404c019), (46,0x2f012803c81c40c203801800a404c019), (77,0x1ca0c905c8230110085)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd84cb800361382000d81f4800360852000d820d8003611b2000d818e8003605c2000d8499800361bb605f28003c3d8c000f07db0003c295c000f09890003c196c000f0acb0003c22d41c21000387b18000e005e000386698000e0842000381ad8000e0732000381ce8000e0736000381cb8000e0856000383768000e0dde000383798000e0816000380078000e0056000385428000e0f86000380188000e0fca000383ed8000e0fba000383ef8000e0fc20003817f8000e05f60003817e8000e0e0a0003800f8000e007a000380018001e0b1e000786768001e09ca000782d28001e14f2000782cf8001e101e000782d18001e02c2000783e08001e0fce000784058001e0f9a000783e88001e111a000780048001e000e000d8064800360196000d8042800361686000d80068005603d2001580f98005614ae001584c4800561e8e0015832d8005615960015845a83842001b0f630006c0584001b02390006c1e2c001b091f0006c35d4001b07730006c1094001b01a10006c169c001b067b0006c19e4001b059b0006c0ec4001b09890006c027c001b0b690006c1634001b0cf50006c24cc001b094b0006c106c001b03390006c2704001b014702ce4001e1ec6000785428001e0f86000784078001e00120007853c8001e0f82000784058001e0f9a000783e88001e0b4a000780b08001e04720007873d8001e19da000783f08001e0fbe000783ee8001e0fb6000782108001e001a0007800380056117e001585a180056168a001580538005603a2001580c880056015e00158019800561cd2001587c88005616d2001582d380056084a001582cd800560b1a001581d88005619ea001584998005612960015820d800560672001584e080056028e059c8003c2a14000f07c30003c203c000f00090003c29e4000f07c10003c202c000f07cd0003c1f44000f01610003c08e4000f0e7b0003c33b4000f07df0003c1f6c000f04210003c07a4000f01f90003c07cc000f0f910003c270c000f07750003c2d14000f09db0003c166c000f03eb0003c100c000f00950003c2d0c000f0c3b0003c1634000f01950003c0f94000f0b050003c001c002b09d5000ac11ac002b0de7046c400360cee000d80068005603d2001580f980056190a001584c58005613b600158322821ba001b06790006c3cf4001b0fbd0006c029c1689000987b18002600ca0009803b8002600de0e108001c3d8c0007042b0001c0e5c0007039d0001c0d6c00070cd30001c10840007002f0001c003c0007002b0001c00c4000707e50001c1f74000707db0001c0bfc000702fd0001c1c140007039b0001c0e640007001f0001c00f4000702fb0001c1f7c00070a850001c102c000706f10001c000c00130a710004c13dc00130df30004c1754001305d10004c204c0013080b0004c068c001302390004c0584001307bd0004c1f34001307d10004c0134001300090006c2cec001b000d000ac29ec002b0687000ac1994002b0099000ac0204002b09bf000ac2e4c002b064d000ac005401370c270708402060cca008180d1802060102009b80658026e1686009b848f8026e03e20b688026c13dc009b01610026c08e4009b01a30026c1f74009b07db0026c0134013700c9004dc032c0137091f004dc07a4013701ef004dc274c0137067704dc4003607ca000d80068026e0012009b859d8026e1506009b86788026e07ce009b88248026e013600a986ec802a613aa0dcc8026c29c4009b080b0026c1f34009b0a850026c204c009b07bd0026c08e4009b01a30026c13dc009b07e10026c2484009b008f0026c073c009b01ef0026c3114009b08550026c0fec009b00650026c3814009b0a7f0026c2b140ac5000387b18000e0856000381cb8000e073a000381ad8000e19a6000382108000e005e000380078000e0056000380188000e0fca000383ee8000e0fb60003817f8000e05fa000383828000e0736000381cc8000e003e0003801e8000e150a000383e18000e0dde000383768000e1cf60003803e8000e0006004d82828013619d6004d8280801360346004d811c801360f7a004d83e0801361016004d83e6801360fa2004d8048801361022004d800380136009a00a98490802a6039e00a98056802a60efe00a9842a802a60eea00a980a9802a614fe00a98201802a6089200a9812e82362009b0f630026c00ac009b00310026c1f94009b07dd0026c1c14009b042b0026c0e5c009b0cd30026c0e6c009b039d0026c0d6c009b002f0026c003c009b03990026c007c009b00030026c33ac009b0a850026c1f0c009b04210026c1f6c009b02ff0026c0bf4009b003d0026c1414009b01a30026c0244009b08110026c1efc009b04df0026c335c009b07ff0026c1404009b0de90026c01f4009b0e7b0026c1f7c009b03e50026c013401530b190054c054c01530b150054c1dfc015301d105c6402460fb60091803e802461cf6009183ef80246012a009185f380246015a07748026c3d8c009b002b0026c00c4009b07e50026c1f74009b07050026c33ac009b07bd0026c1f04009b080b0026c1f34009b07d10026c10ac009b03970026c334c009b039b0026c0e74009b03990026c0d6c009b002f0026c003c009b001f0026c1404009b04210026c1f6c009b02ff0026c0bf4009b003d0026c1414009b02390026c39ec009b02fb0026c3414009b07e10026c1f7c009b06ef0026c1bb4009b00070026c0134012302670048c096401230de70048c09540123024f0048c0974012308d70048c09a4012308e50048c0c6c01230d1d0048c0d24012309530435401360e0a004d8675801360f7a004d83e0801361016004d83e6801360a02004d8282801360472004d8379801360dde004d83768013611b2004d8201801360636004d818e8013605c2004d83ba801361a02004d80e8801361266004d87c88013610aa004d827e8013614fe004d804d801361c62004d81c080136207e09528003c2234000f0ab70003c1084000f04290003c0e54000f099b0003c3e9c0fad) (ReplayFast.packedGroup 3 0x2b86a28296a003f049f000fc2f2c003f101d000fc1f440f99000f87b18003e0762000f867a8003e1266000f820d8003e1382000f80a98003e028e000e800ac0bdc204d000f82488003e17b204928006c3d8c001b01c90006c3e44001b02390006c1b8c001b08b10006c1f84001b07df0006c1f74001b07db0006c0584001b041f0006c1a0c001b03f30006c0ffc001b00cb0006c247c001b0d750006c1dcc001b04250006c10bc001b08e10006c2534001b085b0006c092c001b07130006c3204001b06c10006c0034001f04910007c127c001f0ddb0007c33d4001f10450007c3f74001f02510007c0b84001f0293060e400360e26000d81f2800360392000d80c4800360086000d80a9800361302))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7db0007c0584001f08bf0007c0624001f00a70007c1b8c001f07e10007c1f7c001f0a750007c1f2c001f07cf0007c1084001f00150007c003c007b001f001ec054c007b0997001ec00ac007b07d7001ec175c007b060f001ec2acc007b0e7b05a2400ae02c2002b878a800ae0472002b845f800ae1aea002b8753800ae15ce002b80d4800ae0d62) (ReplayFast.packedGroup 0 0x7c0724001f0f910007c08e4001f))))
def a11 : List (Nat × Nat) := [(1,0x1fe0f8077833c1800b9), (3,0x1740aa81c408c016007002f010006402c00f), (4,0x5d00e20184042019), (6,0xe205e02320ff07803981ca0c005c02b815207903881b80c2040018009c040019), (7,0x1c40bc04641fe0f407303941800bc05702b415207903881b80c20400180098040019), (10,0x1c405682a4148091), (15,0x38811907e03001200790388190080010), (21,0x6af0bc05800fa07903881b40c806102800dc040019), (72,0x7100dc06801800bc05a029)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f80a98023e016e008f84468023e1672008f855b8023e0fd6008f83408023e115a008f80fc8023e1cce008f83bf8023e036e0b2e8042c397c010b0bcf0675402061cf6008183ef802060376008180fd8272200cb00b10032c3ae40ed5004d83ae827ba007306b3001cc07f41a89000f87b18003e14ea000f83e58003e0f9e000f841f8003e072e000f86ad8003e1a0a000f83f08003e0fba000f81ad8003e19a6000f83ae8003e001e00398401800e6009e00398663800e6074e0dd28007c3d8c001f0ea30007c000c001f07e10007c1c5c001f0cd30007c1d74001f08b10007c10ac001f03970007c0e6c001f039d0007c00bc001f05d30007c2d34001f07d10007c1f34001f080b0007c00e4001f06e30007c1bfc001f03ef0007c1f6c001f060d0007c1a04001f03b10007c1f04001f07bd0007c39ec001f0e8f0007c3414001f07dd0007c0d6c001f00650007c140c001f01610007c0024001f000f0026c2624009b0c850026c0324009b07750026c276c009b08650026401961ec600658751801960006006583f0801960e2e00658669801960eba00658458801960856006581cb801960736006581ce80196005e006582e980196169a006583e8801960f9a0065840580196007200658371801960dfe00658306801960f82006583de8019614ea006583e5801960f9e0065873d801961d1e006586ad801961a0a006583ee8019617f60065836c801960a6a0065880d80196009a006584c9801960eea006581f58019607fe0065803280206072a0081839e8216a00cb0f630032c27c400cb086d0032c22c400cb07e10032c1c5c00cb0cd30032c1b8c00cb08590032c1d7400cb0bfb0032c1bfc00cb03b10032c341400cb07dd0032c0d6c00cb03990032c0e6c00cb092f0032c00f400cb043b0032c0f2400cb041b0032c0c2400cb02730032c09e400cb02810032c09d400cb0ce90032c373c00cb0d4b0032c1e8400cb0dcd0032c40cc00cb03450032c104c06b1004d87b18013619a6004d821580136072e004d81cd80136073a004d8017801360ba6004d85a6801360fa2004d83e6801361016004d801c801360dc6004d8751801360006004d83f0801360e2e004d81d8801360eba004d853a801360f96004d83e780136107e004d83ea801361cf6004d85ea801361a0a004d8458801360fbe004d83ed801360732004d820180136013a004d858d801360652004d83fe80136002a004d867a80136010a004d824c80136125e004d846c801361386004d8012801360792004d8368801360ad6004d87588373200730f63001cc1f8400730717001cc1f0400730e7b001cc1f7c007307db001cc29e400730889001cc100c00730b1b001cc1b9c00730cf5001cc235c007308d9001cc099c129d000f820f8003e0fc2000f838b8003e0842000f80538003e17aa000f82e98003e14ea000f83e58003e0f9e000f841f8003e001a000f85a68003e0fa2000f83e68003e1016000f83e08003e1cf6000f87478003e03d2000f806b8003e011e000f83ef8003e0fb6000f83368003e0d02000f81f98003e02c2000f80328003e001e0039853c800e6163e003984ed800e601a60039801c830f2001f07e10007c1c5c001f075d0007c29d4001f07cb0007c1f3c001f083f0007c174c001f0e7b0007c2d34001f07d10007c1f34001f080b0007c2f54001f00a70007c22c4001f07df0007c1f6c001f04210007c1b8c001f06ff0007c003c009b03ff0026c0214009b004d0040c223c0103009d04c9401960eba00658212801960e7a0065848f801960876092e8026c3d8c009b0b4d0026c1f44009b07cd0026c202c009b07c10026c1ef4009b05d30026c1f84009b07dd0026c216c009b094d0026c0054009b0cf50026c3f74009b06c10026c1264009b0ee10026c009419d1000f87b18003e0f82000f83de8003e1cf6000f806b8003e014e000f83ef8003e0fb6000f83368003e0eea000f84e18003e01a6000f858d8003e07d6000f81f88003e1fca000f800a8003e19ea000f87ee823aa001b0e7b0006c1f7c001b07dd0006c1f6c001b00cb0006c0774001b07750006c0274111d00058371800161a0a000583f0800160fbe000583ee800160fb6000580b080016083e0005811c80016000a000d8389800360e2e000d8187800361a02000d8218800360606000d848f80036084a085a8002c0034000b02390002c1f6c000b01610002c22fc000b01c90002c0624000b00430002c1b8c000b0d050002c1f84000b07df0002c1f74000b0a750002c1f2c000b07cf0002c107c000b04210002c003c000b042f0002c1d0c000b075d0002c3bbc000b0da50002c2594000b06b10002c10c4000b00c70002c23b4000b04350002c0c74000b00990002c0134000b00150002c2364000b001f0002c0fa4000b01530002c2604000b098d0002c265c000b00050032c00ac00cb0d650032c2b2c0bad004d80ff80136014e004d853a801360f96004d83e7801360b66004d82e080136168a004d834580136180a004d8595801361a8a0a5a8007c0034001f01c90007c3e44001f02390007c1f6c001f01610007c22fc001f01ff0007c029c001f06e30007c3414001f07df0007c1f74001f041f0007c1a0c001f04210007c003c009b004d0032c051c00cb00650040c266c010304250040c216c010303030040c020401370d01004dc10d401370099004dc17040137068b004dc1ad4138d009980ff80266014e0099804a802660bae0099835a8275a01030081004cc0254013305cd004cc2f640b9d009583ef802561cf60095804a81dd200cb0a750032c1f2c00cb04210032c070c00cb0c910032c019401330081004cc06ac01330b43004cc1f44013307f7004cc2f640fdd008182da8020617b205b68032c29d400cb07cb0032c1f3c00cb0eb902e0401360472004d83ed8013602c2004d845f801360392004d80c4801360fc2004d853a801360f96004d83e780136132e004d84e0801360852004d8015801360836004d801e801361d7205c0801ec0ec41265) (ReplayFast.packedGroup 3 0xeff004fc29e4013f0059004fc0ffc013f01bd004fc06ec013f0703004fc1b7c013f0c07004fc2004013f0be3004fc352c013f0161004fc2f841d3d0083873d8020e0fc2008383ee8020e0fb6008383828020e0db2008385868020e15fe0083804e8020e120a008381f88020e04ea008385938020e010607aa804ec3d8c013b036b004ec0db41b9d009b80528026e00ae009b83e08026e004a009b873d8026e080e009b83ef8026e0fba009b83ed8026e1636009b853d8026e1b36009b868f8026e01920cfa804cc3d8c013306d9004cc1f7401330705004cc1f8401330c71004cc2b2401330fc7004cc380c01330dcf004cc0db41c51008587b18021604c60e028038c01dc00e300710042c021419cd))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7cf0041c20fc01070ae50041c1f7c010706870041c29ec010707bd0041c1a2401070ce70041c1f84010700df0041c0384010706730041c054c010700250041c02dc0107098d0041c0fa4010709910041c0f9401070abd0041c0fe401070e7b0041c1f74010707db0041c020c013f0ceb004fc3f94013f0b05004fc3234013f0a4d004fc2c9c013f) (ReplayFast.packedGroup 0 0x41c3d8c0107))))
def a12 : List (Nat × Nat) := [(2,0x38817808c83fc1f00f007303941bc0cf06002e015c0a903c81c40dc06102000c0040019), (6,0xe806ed0e204b80f2077037019006002f), (7,0x1c409703fc1fa0ef06783000e0040), (28,0xe0607d03d81980c803b), (30,0x3fc1fa0f407603701780bb), (38,0x2000ff07e83941b80bb), (50,0xd5e17007e02000e2068033014005e02d), (56,0x17401920b70480184042011), (64,0xe205f810007f03e81d80e202f), (65,0x1ac0d0e5f82aa07102200cd06481c40c203d017808003e011), (66,0x1ac0cd05d82b414009d), (71,0x1ac41f008003e81d80e206803080dc05e011), (74,0x71025c06e01800bc05a026), (76,0x3880cd064828013a099), (77,0x18d0aa81c408882b00e203c017808003e011), (78,0x6d0364192099)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f80fb804be03d2012f8110804be023e012f8542804be0f86012f83df804be025e013587e1804d602560b428097c2a14025f07c30097c2be4025f012507ba404ae03e2012b8420804ae0cd6012b8411804ae1a5e0f7e8092c2a14024b07c30092c2be4024b0cc1023b4047e0fbe011f874c8047e10ce011f87b48047e1c96011f805d82a2a022f0401008bc1f84022f07df008bc1f6c022f07d1008bc1f34022f07c7008bc1f0c022f07bf008bc045c023f0891008fc19f4023f0e4b008fc047c024b0cf10092c2f44024b0bc70092c3dfc024b0afb0092c30c4024b09870092c02ec024b0fe10092c042c024b04b50092c08a41b95011f83e88047e0f9a011f83e38047e0f86011f83df8047e1c96011f83ed8047e0cfa011f84488047e0fbe011f874c8047e0fc2011f808e8047e0f7a011f857d8047e0f82011f805c8047e0f8a011f86c28047e0f96011f83f78047e0212011f84008047e027e0cca808ec339c023b0ceb008ec3dd4023b0c31008ec042c023b00c3008ec02e4023b0fe1008ec372c023b022902e44045e0fa2011783e68045e0fc2011783ed8045e14ea011784058045e1796011783e58045e0fde011783e08045e15c2011784008045e027e011783de8045e1982011786758045e18160117833f8045e00860ff0808ac2234022b0cbd008ac1f5c156d0111824e8044603b604a08081c3d8c02070bc30081c0e2c199900ff87b1803fe049a00ff816d803fe084a00ff83ee803fe05a200ff8381803fe1a4e00ff8458803fe0fc200ff839c803fe0e7600ff8213803fe1dd200ff8173803fe10f200ff846f803fe1d6600ff8489803fe10d200ff848a803fe1c7200ff8215803fe0eaa00ff866f803fe0d8a00ff8081803fe1d3a00ff807f804461a2e0111819480446056e0790807fc1f8401ff07df007fc1f6c01ff040d007fc1c5c01ff0711007fc1c5401ff0ce3007fc028401ff00ff0088c1254022304770088c2f2c022304910088c12840223049f0088c1264022307cd0088c04f4022301fb0088c0784022302230088c06c4022307d10088c2e7c022306b705a14040e084a010383f08040e0862010381d58040e075a010384be8040e00ce010382068040e0e2a01038388803fe0fbe00ff83ed803fe19c600ff8050803fe092a00ff823b803fe092200ff8250803fe093e00ff824c803fe027a00ff807d803fe03f600ff8111803fe036200ff83d3803fe043e099c8050c3d8c01430ce30050c33c4014307bd0050c1f04014307c50050c1f2c014307cf0050c20fc01430ae50050c1f6c014308910050c19f401430c590050c3944014301030050c2cb4014301d30050c120c014304a70050c2eec014304af0050c02ec0143013d04cc4019e0d8a006784588019e1a2e0067837f8019e0d820dcc802cc3d8c00b307dd002cc0b4400b30703002cc349c00b307bd002cc22c400b307e1002cc1f7c00b307db002cc238c00b30f7b002cc1bd400b306fb002cc1bf400b306e1002cc1b7c00b306e3002cc29ec00b300d7002cc1a1c00b300e5002cc333400b302e7002cc21e400b30eb3002cc244c00b30915002cc33c400b30755002cc337c00b303eb002cc37b400b30d17002cc0ca400b30ce9002cc373400b303f5002cc34ec00b306cb002cc3a7400b300590033c292400cf0e730033c019c014300ed0050c36140143097d0050c043c01430dab0050c293401430a550050c241419d5005987b1801660fba00598168801661a4e005983f0801660e0600598471801660dc60059807280166199a0059817380166122a00598370801660dea00598489801660eaa0059868b801661b9a00598365801661d3a005981f1801661162005981948016607ea005986f68016607d60059866f801661d660059843c801661ef60059806b8016607fa0059837e801660df60059802c80286141600a18506802861ace00a181d68028601b200a1852a80286120a0ee4802cc33a400b30d3b002cc33c400b307e1002cc1f7c00b307db002cc29d400b307cb002cc1f3c00b3083f002cc03b400b3097d002cc338c00b30a55002cc241400b30ceb002cc397400b30fe5002cc19fc00b30a4d002cc39f400b300590050c028401ff0ab7007fc2b0401ff0fb1007fc2d5401ff0abb007fc336401ff00bd007fc1eec01ff0b6b007fc375c10dd00ed81d6803b612b600ed84ae803b6070609328072c3d8c01cb07dd0072c1c0c01cb02d10072c238c01cb06e10072c3dec01cb0d270072c22c401cb07e10072c1cec01cb074b0072c367c01cb0ccf0072c383401cb02e50072c1b2c1b9900d987b18036601ae00d983ee8036605a200d9869380366116200d983f08036605ce00d9843c80366122600d9848a803660eaa00d9866f803661a2e00d98194803661b9a00d98150803660d9600d98499803661d3a00d981d68256201af0f63006bc349c01af07e1006bc1f7401af0389006bc3ba4199900c7809c83502016f0f63005bc0cac016f0711005bc10fc016f0707005bc0bd4016f02df005bc3fbc016f097f07854021e1ec60087819583c2a005300290043c2684010f00870090402c6085a00b180618384a00f70193003dc043400f70b73003dc059c00f703ef003dc270400f704170482400fe1ec6003f8087800fe021a003f8446800fe156e003f83ef800fe0fb6003f8678800fe16a6003f871d800fe0fd6003f8674800fe00e6003f8673800fe1a2a003f8818800fe008a003f8598800fe14ba003f801f801ee1562007b85b9801ee1ad2007b8552801ee0cbe007b8325820e200e70f630039c1f7400e707050039c1f8400e707150039c1b6400e70e330039c389c00e702c50039c090c00e702530039c23e400e7072505b1401ae1ec6006b8039801ae00d6007b803d83842015f0f630057c3414015f07e10057c1c54015f07dd0057c2114015f0e030057c0e9c1c5500a98682802a60fc200a983ee802a6126200a981d28029e1ec600a785098029e1f8200a781c883332013f03ff004fc1f14013f0a75004fc353c163d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13582b8804d60a120135805e804d602a20f1e8097c1274025f05050097c14e4025f0ed902b6404ae0fb6012b8095804be16ce012f84d9804be0bea012f80b18142202570a850095c1f0c025707bf0095c1f6c025707df0095c19b4025701e90095c088402570f750095c1ef4025707c10095c202c025707cd0095c1f440257088d0095c2ce402570ab70095c04ac025f07d90097c2d0c025f01db07e14045e0fba0117871a8045e07d6011781f88045e0802011782038045e0fb6011783ef8045e0cda011783f08045e0f220117815a8045e1ace011784b08045e1d320117808b804be111a012f859c804be169a012f855b804be0fd6012f83ec804be0d02012f80ed804be044a012f807d804be1362) (ReplayFast.packedGroup 2 0x95c1f7c025707db0095c3a640257012f0095c04d4025701370095c1a040255013782ac804de0a4601378278804de1db20476809ac3a3c026b0499009ac15ac026b0535009ac39940a05012b8542804ae0f86012b83df804ae1ae2012b87db804ae0fb6012b8095804d6044a01358250804d60bea))))
def a13 : List (Nat × Nat) := [(20,0x9701b809e03701800bc054011), (31,0x6b12e807102820c004c82000e206101f00f007002c0110080024010), (44,0xbf01c405802bc152088), (51,0x1c407d03d017c0bc05c029011e089), (53,0x5d00e20184082021), (57,0xe20274132091), (61,0xa082e013209604402000c205b02800ec04001d), (67,0x39019e0c105d82bc15a084), (79,0x32e02e015c0ad044010006e027), (80,0x7101fc0fc07c83c019c0c806002b013809003701a008203c), (83,0x4001fe0fd073033417609d), (84,0xe204001fe0fd07d03b819a09d), (87,0x1c407f83e81c80cf066828013a08c), (88,0x3f01f20c10388104040011), (91,0x71419e0c105d82bc15a0a9), (99,0x88013c09a030016808002200e), (107,0x3880f1074839015e0a9), (108,0x38810107a03ac1d20e407002f01600af054828413a084), (114,0x3880e705802bc152088), (118,0x2020fe07d03dc1e80f007603a41800bc), (127,0x7101d60e905802bc152089), (129,0x1f20ea07482c01520a6), (136,0x7f03e018009003b810006e010), (138,0xd621c407f03f01f00f0), (139,0x3880fe07c03c01d80e406703201780b005782b015209a04c025c12808f046022810c0740340198054008), (142,0x5d007f03e01e00c0056027013009002080f80760380100058022008), (143,0xe205001800ac04e0260120080038810407c038), (146,0x7603001760af056027013009002000b0050021), (149,0x1c407f03e01e00e4064030015809e04e0260120074034019808002a00b0038010004), (151,0x7101f00c004f027013009003c010001c008), (154,0x7101e00c004f02701300900380100078004), (155,0x7101800ac04f027013009002000b001c008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8f00a7c05440c3d012b83ed804ae0cfa012b8448804ae0476012b808f804ae03a6012b80fb804ae0ed6012b8733804ae16ce012b80a88188a023b07db008ec19f4023b0891008ec1f7c023b0e99008ec055c023b016b008ec0574023b050b008ec1144023b014f0287403ee0fb600fb833e803ee112200fb83ef803ee1d3200fb84f9803ee07e200fb83ee803ee0f2200fb815a803ee04fa00fb8494803ee121600fb803b803ee01f6011d85a6804760fa2011d83e6804760f8e011d83e1804760f7e011d8725804760256011d83e7804760f96011d83e2804760f82011d83de80476023a0cf08095c1f84025707df0095c1f6c0257083f0095c3ebc02570ff90095c1fac025707d90095c2854025701f705b3403ee017600fb807d804ae1caa012b8725804ae1b22012b83de804ae0f7e012b83e0804ae0f86012b83e2804ae0f8e012b83e5804ae0f9a012b83e7804ae0fa2012b841f804ae162e012b87fc804ae1a22012b80e98278a01f700bb007dc219c01f7010b007dc044c01f701d3007dc3dd401f709bd007dc1ef401f70677007dc1f0401f70987007dc1f1401f707cb007dc1f3c01f7083f007dc3fe401f71007007dc278c089d007783ed801de0cfa007783f0801de0fbe00778545801de161200778725801de0f8a007783e5801de0f9e0077841f801de1ff20077850a801de0216007780fb801de1eea00778408801de0f86007783e3801de0f9a00778541801de0fa200778446801de169a0077858b801de156e0077860481faa00db0f630036c27cc00db03eb0036c0fc400db07dd0036c04ac00db02b50036c09b400db027d0036c24a400db0dcf0036c242c00db04190036c01dc00db05b90036c148c00db04f10036c16f400db05c30036c11dc00db05bf0036c16d400db05bb0036c01b401f70171061b401de14ea007783e5801de0f9e007783ed801de00ee00fb86ad803ee093200fb829a803ee0a0600fb82ff803ee1ffe00fb8303803ee188e00fb800b803ee00da00fb8021826ba00ef07db003bc059c00ef006f003bc02f400ef0bf5003b401be0fbe006f83ed801be092e006f824a801be08b2006f8250801be0892006f8088801be00de00fb80b0803ee01f60b74803bc29d400ef07cb003bc01dc02fb05fd00bec13fc02fb080100bec14c402fb049500bec181402fb022b00bec01bc02fb0fcf0733401de00ee017d824b805f608b2017d8250805f60892017d8088805f60456017d8037805f602e20e7e803bc2a1400ef07c3003bc1efc00ef0db5003bc005c00ef0bbf003bc14f400ef0533003bc076c00ef0225003bc05c400ef0077073f4059e093a016783008059e0a72016782f88059e017a0167809f8059e002e0db4808bc1f74022f07db008bc1e240669010d87b1804360fba010d83818043605b6010d807f80436199a010d87fe804360e96010d83ef804360fc2010d8693804361b3e010d818e804361d3a010d8168804360f46010d83638043605ca010d86e680436048a010d84f980436126a010d803380436085e010d8360804360d7e010d81f0804361c6a010d81f58043607e2010d818d8043605be010d8201804360846010d806b804360206010d812680436084a010d81f280436080e010d83ed80436022e010d81368043619fe010d838f804360e46010d83978043613ea010d80868059e0f120167819a8059e1dca016781e1825ca021b09f10086c1004021b07df0086c1f6c021b0fb70086c04ec021b0e990086c23dc021b012b0086c19f4021b010d00b3c2a5c02cf041300b3c0d7402cf016700bec05ac02fb00bb00bec05f4030f07eb00c3c2adc030f088d00c3c1f44030f07cd00c3c1f1c030f0fa500c3c1f0c030f086700c3c1efc030f010900c3c332c030f0bd100c3c30c4178d017d805d805f60fb6017d833e805f60fbe017d874c805f60476017d878d805f6023e017d80e9805f603ee017d83b5805f61332017d85b3805f6144a017d80d5805f60366017d82c58213202d707db00b5c19f402d707e100b5c1f7c02d70b4d00b5c055c02d707d100b5c1f3402d70fa500b5c05ac02fb01db00bec08a402fb0a1500bec07dc1361016b825c805ae1fc2016b828b805ae0af6016b878f8189a02cf07db00b3c19f402cf07df00b3c3a6402cf0fb700b3c1f8402cf0a8b00b3c363c02cf016700b5c041c02d7086700b5c285402d70fe100b5c08a40b91016783ed8059e0cfa016783f08059e0216016780fb8059e1eea0167857d8059e0f8e016783e68059e0fa2016784468059e1c7e0167855b8059e0fd6016785b381f62021b07db0086c19f4021b04370086c1004021b07e10086c1f7c021b095d0086c233c021b041b0086c2474021b04110086c0534021b0ae10086c2a2c021b07c50086c363c021b07cb0086c1f3c021b083f0086c3fe4021b0a150086c043402cf01f700b3c36b402cf0afb00b3c1f1c02cf07cd00b3c2a0c02cf07d100b3c33e402cf088d00b3c2c5c02cf0ab700b3c30240fd5014d84ae805360fb6014d833e805360fbe014d874c805361f6e014d80a68059e19f2016783e68059e0f8e016783e18059e0f7e016780ab8059e02ba016782288059e177e016787978145a02bb0c4100aec151c02bb057500aec3bcc0961015782bb8055e096a015782898055e1e4e054a80a6c1f6c029b067d00a6c1f7c029b0e9900a6c3edc029b00bb00a6c055c029b07eb00a6c2adc029b088d00a6c1f44029b07cd00a6c3e94029b086700a6c0434029b011300a6c074c029b0dad00a6c2144029b07bd00a6c1f04029b07c500a6c1f2c029b07ef00a6c1f3c029b083f00a6c2b5c029b0ff900a6c200c029b01ab00a6c05340ed50157805d8055e0fb60157833e8055e0fbe0157874c8055e1f6e0157811d8055e1fda0157808f8055e0f7a015780e98055e03ee015783e08055e16ce015785128055e0f8a015783ec8055e0f960157855b8055e0f9e015784468055e107e015786c18055e0fa2015784018055e0ed6015780a681fba02770961009dc292c12a9) (ReplayFast.packedGroup 3 0x4290036c329400db08d30036c0f1400db04370036c1d7c00db03c10036c104400db09730036c045c00db0e990036c01b400ef0891003bc19f400ef00fb003bc09b400ef0cff003bc23dc00ef072f003bc242c00ef0077008ec0534023b011d0095c02ec0257012b00abc3fcc02af011f00abc044c02af01d300abc07dc02af085100abc1dac02af099b00abc053c02af0b6700abc26cc02af018302594053e19e2014f83de8053e0f82014f83e28053e0f96014f83e78053e0fd6014f862d812ea025707db0095c19f4025708910095c1f7c02570e990095c04ac029f07eb00a7c2adc029f088d00a7c1f44029f07cd00a7c1f1c029f0fa500a7c1f0c029f086700a7c1efc029f010900a7c332c029f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd270036c101c00db07e10036c1f7c00db07db0036c035c00db0ccd0036c108c00db0ffd0036c1d2c00db0d9f0036c3a7400db07a30036c100c00db02e50036c0b7c00db031b0036c0c7400db03f10036c1b1c00db03eb0036c38d400db0dcd0036c019c00db03e10036c1afc00db06c10036c091400db042f0036c27cc00db09350036c043400db) (ReplayFast.packedGroup 1 0x36c3d8c00db07dd0036c0b4400db00ff0036c040c00db024d0036c0b6c00db04250036c0f9400db07030036c100400db))))
def a14 : List (Nat × Nat) := [(54,0xe203a41c80bc05802bc152089), (55,0x1c407f03e01c00ce060027013009003c81c4080010), (139,0x7102000c105f02f01700b0), (157,0xc005e027813a09a04c025012008c), (167,0x7f03e012007803881bc0c8010), (174,0x7101e00e0060027813809003c81d00e006802080f8078019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8693800ae0fb6002b803b800ae122a002b83cd800ae10ee002b818d800ae063a002b8215800ae1b9a002b8363800ae1436002b874e800ae0862002b8201800ae0056011380be8044e12fa011380898061e030e0189868e806260e62018981e8820aa030f0cf100c3c1ef4030f07c100c3c1f14030f07cb00c3c1f3c030f083f00c3c2b94030f100900c3c19f4030f018700c4c06240323045500c8c2f1c0323045300c8c111c032301b100c8c393c032308ad00c8c07e413350189833e8062600c6018982308062608ce0189822e8062608ca0189805d8062602c60f2c8031c19f400c7006300c4c3e740313010b04174061e096a018782288061e094a018782318061e02c60a6080c1c33c4030707bd00c1c1f04030707c500c1c1f2c030704ad00c1c12ac03070fa903fb405361ec6014d86ff8053606ea014d81bd805360e5a014d839881e7a022707df0089c1f84022707dd0089c0b4402270d270089c24540227031d0089c1e6c02270e9d0089c05f40227097d0089c1b74022704310089c10ac0227031b0089c21dc022707db0089c19f4022708910089c0fbc02270a090089c040c022704250089c0534022702af0089c0aac022708e90089c055c022707cf0089c20fc02270ae50089c044c0307016100c1c40240307037b00c1c2adc03070faf00c1c2e2c0307088d00c1c030c030701d300c1c21540fed017d81e4803b202d70e9b00b5c058c0ae5016786758059e1fca0ff080abc1f7c02af068500abc1f6c02af067d00abc1f2c02af07c900abc1f1402af0fa500abc1f0402af07bd00abc39cc02af0ceb00abc3f9402af0d8500abc042c1fe1014d87b1805361d3a014d8218805361a4e014d83ee8053605a2014d83cd805360856014d83ef805360fc2014d848a80536063a014d818d8053610ee014d8342805361122014d8504805360206014d821280536080e014d83ed805361266014d8089805361d1a014d80a68055e073a015781e48055e074e015781e88055e1252015784b68055e1216015782098055e07f6015780ab8059e02c2016787d78059e0f9e016780ae8059e0f96016783e28059e0f82016785708059e1ce6016786058059e02120d8480b0c1fac02c300fb03eb405760f9e015d853b805760f96015d8013805760f8a015d8674805760f8207bc80abc19f402af00c300abc219c02af010b00abc074c02af0c1300abc266402af023b00abc146c02af0f9d02bf405361ec6014d8499805360856014d83ef805360d0a014d83ed805360cfa014d844880536084a014d83f0805360f2e014d852a8053601da014d86ef8053612da014d8485805360826014d81ae8053607f6014d873e805360036014d87d7805361d7e014d80618053610ce014d80e982662003707cf000dc29f4003707cb000dc1f14003707c1000dc2b8400370e73000dc006c13d9011382158044e0fb60113833e8044e1122011386938044e0fc2011383ef8044e0fba01138089805360f2e014d866180536022a014d8514805360e62014d83e8805361716014d881f805360f9a014d80858053603a6014d87d2805361cfa014d80a68055e1f5e015783e78055e0f96015783e28055e0f82015783de8055e19d6015787ce833a2029b00c300a6c266c029b099900a6c35ec029b015300a6c0544029b01b103104044e0862011382158044e0fb60113833e8044e1122011386938044e0fc2011383ef8044e073a011381e88044e122e0113808980536021a014d803a8053603a60b8a8089c2244022707db0089c044c029b00fb00a6c1894029b051500a6c15e4029b062d00a6c18c4029b0173073a4044e0aee011382e48044e0a26011383178044e0c560113801b8044e01720f04807dc1f6c01f7067d007dc224401f707e1007dc1f7c01f706b5007dc08cc01f709b1007dc07dc1715002b8218800ae0856002b81f7800ae1a4e002b846a800ae13ee002b838f800ae0e42002b8394800ae0e4e002b8415800ae1266002b81ce800ae0792002b81e8800ae105a002b848b800ae127e002b847b800ae1216002b8015803ee025600fb83de803ee0f8200fb83e2803ee0f9600fb83e7803ee107e00fb8572803ee0fbe00fb8342803ee0fb600fb833e803ee112200fb8089803ee01f6014d874d805361776014d835a8057201f707db007dc19f401f700fb00a6c120c029b047b00a6c11f4029b0f3302404044e08aa011382268044e089e011382298044e1e6604508015c04ac005707bd0015c1f04005707c50015c1f2c005707cf0015c20fc0057100b0015c1f6c0057067d0015c2244005707e10015c1f7c00570b8b0015c044c005701d30015c00ac029b007500a6c13cc029b011d00a6c1344029b00b900a6c005c121900758061801d617ea09988015c1f7c0057012b0015c1ef4005707c10015c1f14005707cb0015c1f3c0057083f0015c402c005707db0015c19f4005707e10015c224400570b8b0015c044c0057010b0015c01d400570f9d0015c00ac029b014d028f400ae00ea002b83ef800ae0256002b83de800ae0f82002b83e2800ae0f96002b83e7800ae107e002b8805800ae0fb6002b833e800ae0fc2002b8448800ae1716002b80fb800ae0326002b8342800ae01f6002b8803800ae17ea002b82b0800ae0ab6002b80158157a029b055d00a6c0474029b00b900a6c005c1219012b8678804ae19ce012b8675804ae1de60ce8808ec2d34023b07cf008ec1fdc023b0faf008ec06d40fad00fb83ed803ee0cfa00fb8448803ee017600fb8086803ee023e00fb807d8047603a6011d80d8804760366011d84cc80476095a011d8464818a2021b023b0086c08dc021b023d0319403ee0fb600fb833e803ee112200fb808f803ee03a6099a803bc1f7400ef0703003bc22c400ef02db003bc01b400ef073f003bc1bfc00ef06c1003bc0e3400ef0737003bc03fc00ef024d003bc0b4400ef0d27003bc1f8400ef07df003bc1b1400ef0067003bc374400ef08fb003bc0c7400ef0281003bc244c00ef0e9d003bc0f340f2d) (ReplayFast.packedGroup 3 0x4300c8c0644032707ef00c9c17cc0327101d03e84064600c2019180a8806461e42019186b2806460b820191805e82c4a0313055900c4c159c0313056f00c4c02f40313015105bc4061e150a018783e18061e0f7e018783ed8061e093a018782488061e0932018782248061e003e018783408061e02c6018784c58061e13a6018781fd8061e006e0187847482f22022707dd0089c0b44022707030089c3f4402270ec506e6400ae0fbe002b8342800ae1122002b83ee800ae0e06002b8458800ae05b6002b8036800ae0e7e002b837f800ae0d82002b81f7800ae0fc2002b839e800ae1412002b81c6800ae0e82002b8210800ae0e6e002b8168800ae01fe002b8081800ae049a002b8212800ae07ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7db001bc19fc006f00370030c3eb400c3060d0030c17bc00c3056b0030c31fc00c301630030c018403130acf00c4c07a41369003783ed800de006e018982df806260c22018982b6806260be20189805e806260362018980308062602a20189869c806260392099e801bc1f6c006f067f001bc29d4006f0189001bc0184006f003700c8c3e740323) (ReplayFast.packedGroup 0 0x1bc1f84006f))))
def a15 : List (Nat × Nat) := [(13,0x6ae07603301800bb05602a412005002080f80780380170080022008), (21,0x3880e906002f01600af0548240112041), (27,0xe204001f80fa07c03c01d80c806002b013c07603701a00c804000c8050022008), (49,0xc0040010407803700f8064028008), (58,0x2e00e0067032010007103701a0082011), (59,0x1c407482f01600af054824011e089), (125,0x7100fa07903b01a0082011), (134,0x1f80f807002040e2041), (137,0x7101600af0548290122084), (142,0x1a1c1f80f006601c00da02d), (149,0x2e8071018009e04e0260120041), (166,0x8003f01ee0e106e83501a009d), (171,0x6860e203001780ac05002781340980480230082008), (174,0x6ae067027802200f), (176,0x3b587101f80f803b01a0082011), (179,0x2e804601780a004f026813008c01c00dc040008), (181,0x73f07c03c019009e038016403c019), (190,0x2020fa07b83d01e00ef07603a41800bc), (193,0x38814107e03e01980900388190098010), (195,0x1c407e03e01e00c806002f813409804b024011c0640200050020008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30d0030c1c5400c3030f0030c1c4400c307170030c1c4c00c3040d0030c1be400c306f70030c040c00c3024d0030c0b6c00c304250030c0f9400c304070030c1f6c00c30e9d0030c10c400c301890030c0f2400c303a70030c05f400c30ded0030c1d9c00c306bf0030c091400c303fb0030c25a400c3001b0030c0184020f0fad0083c1834020f04990083c17bc020f05030083c3efc020f0c7f0083c1a04020f01630083c2b3c020f01e904da401861ec6006183ed80186020e006180308044e022601b78700806de128e01b78209806de038601b780db807260b6a01c982f980726017a01c9860580726038e0c1280e1c16fc0387061100e1c02f403870c0b00e1c071c182501b7833f806de02c601b780d9806de0cf601b7832c806de14b201b78291806de03ce0c0a80d9c058c03670acf00d9c36dc036701e900d9c02f40367083b02e04041e150a010783e18041e0f7e010783ed8041e093a010782488041e08920107800f8041e1efe010783408041e02c6098a800dc1f7400370703000dc1f6c00370891000dc19f40037001b0083c219c020f01090083c07dc020f010700d9c33c4036707bd00d9c1f04036707c500d9c1f2c036707cf00d9c20fc03670ae500d9c40240367019300d9c393c036700bb00d9c2f1c0367048300d9c11e40367083b02404064e1ec6019380e98064e13320193842a8064e0826019380c18064e1c0209468083c0584020f00c30083c2adc020f09910083c2234020f01430083c0544020f080105374006e1ec6001b83ed8006e0cfa001b84488006e0fc2001b800d8041e1c02010784a38041e0826010780c38041e02c2010787d78041e0f9e010783e58041e0f8a010783e08041e15c2010787398041e1816010780848041a030f0b4d00c3c1f44030f07cd00c3c1f1c030f07c300c3c1efc030f0bc700c3c12dc030f04b500c3c1294030f023300c3c058c203d001b85a68006e0fa2001b83e68006e0f8e001b83e18006e0f7e001b800d8061e08b6018787bf8061e08fe0187825b8061e096a01878788812a202fb06c500bec0fac02fb03e500bec1f7402fb070300bec1f6c02fb079100bec1aec02fb06d500bec1b3c02fb08fb00bec05f4030f067d00c3c061c0327041b00c9c06ac0327019300d9c2d34036707d100d9c1f3403670fb900d9c006c0367047f00d9c12dc036704b500d9c12a4036706b500d9c08cc036701b500d9c22b40367020f0429406ae1ec601ab8700806ae12ce094880c9c1f6c0327067d00c9c052c03270cf100c9c1ef4032707c100c9c1f14032707cb00c9c1f3c0327083f00c9c2b940327100900c9c06a4032701d300c9c07dc0327018300c9c2154032700bb00c9c120c032708ad02404052e0fb6014b833e8052e1122014b80618052e1f42014b83e68052e1f72014b84338052e0212014b84c88052e0286014b80a58064e02a2061680c3c0f94030f07dd00c3c1c0c030f093f00c3c00dc030f08dd00c3c105c030f028b00c3c25bc030f018700c9c0434032701a900c9c074c0327007500c9406a60fb601a9833e806a6112201a98433806a61ed201a9872783932032701d300c9c07dc0327018300c9c247c0327085500c9c02ec0901018783ed8061e0cfa018785a68061e0fa2018783e68061e0f8e018787dc8061e0f86018783df8061e0036018785e88061e096e0187825a8061e094a018782588061e09520187835a83d0a003707db000dc19f400370891000dc1f8400370161000dc3ebc003707cf000dc29dc0037001b00c3c04fc14dd017d87b1805f611f6017d81f2805f60fbe017d853a805f60f96017d83e7805f6030e017d845d805f602fa0193849f8064e126e0193846e8064e0322019386e78064e12de019386ad8064e0932019382b58064e0a6a019383038064e0bfe019382fb8064e082a0193869d8064e15560f3880bec3d8c02fb041b00bec1c9402fb0dcf00bec249c02fb037300bec064402fb049900bec15ac02fb053500bec017c02f9019183ed806460322019380898064e1f72019383e68064e1f420193805e8064e0ab20193802f8148a0323049d00c8c127c0323049500c8c124c0323068107994061e1ec60187847d8061e07ca018783ed8061e07f6018784798061e05160187801b8061e0836018787008061e02fa0187824e8061e093e0187824c8061e092a018782498061e0d020f3280bec29d402fb07cb00bec044c02fb0e8f00bec16f402fb05ef00bec15ac02fb053500bec17fc02fb011d00bec17dc02fb013f081a4044e0fb60113803b8044e0b7e01138340801b200ef0a75003bc02f400ef0fa1003bc01dc0227015103f7401de017a0077800c801de038e00778609801de133e007780d9817ea00db05b90036c170400db0f3302db400661816001984d7800660a460019800c816da006f0f63001bc25dc006f093706e7400ae0fba002b8168800ae01fe002b8081800ae05b6002b8381800ae1a4e002b8458800ae0fc2002b83ef800ae0fb6002b8036800ae0e6e002b839f800ae0e7a002b81c6800ae0dfe002b8360800ae0226002b803b800ae122a002b83cd800ae10ee002b818d800ae063a002b86e6800ae0d8e002b850d800ae1d3a002b80c4800ae122e002b8015800de0792003780be800de0f1200378506800de1ace00378772800de12b200378155824ca00570d270015c1f74005707030015c22c4005702db0015c01b40057073f0015c1bfc005706c10015c0b44005707e10015c044c005700770015c21dc00570dcd0015c1b1c005707df0015c24540057031b0015c03fc005701030015c1cdc0057079b0015c3a74005701890015c245c005704310015c286c0057042b0015c0c74005703ef0015c1cf400570a090015c0e34005704210015c0934005704250015c0f94005707db0015c25f4005701170015c00ac006f0187001bc00dc00c1018983988062607a2082a8030c13c400c304fd0030c141400c305070030c140c00c300bd0030c054400c306810030c08bc00c30c130030c07e41159) (ReplayFast.packedGroup 3 0xa75000cc1f2c003307df000cc1f6c003301c3000cc006400a701df0029c014c02fb0eaf07c24044e0356093e8083c0fc4020f07df0083c1f74020f07db0083c2d34020f060d0083c1264020f05bd0083c17bc020f05350083c17fc020f07d10083c1a04020f00170083c04fc020f07cd0083c202c020f07c10083c1ef4020f00430083c09cc020f056b0083c3ee4020f00450083c34ec020f09af0083c015c1329004386608010e1eea00438021826ba00c30f630030c03fc00c307dd0030c349c00c307e10030c1f7c00c3002b0030c0c2c00c30d9f0030c333400c3073d0030c1d0400c304210030c0b4400c309150030c0fac00c30d1b0030c244c00c308690030c1e5c00c3042b0030c3acc00c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x279000cc0a1c00330dcd000cc3924003306d5000cc044c00330191000cc006400a7049d0029c11dc00a70bcb0029c124400a704590029c127c00a710190029c1f440f99001980c8800660032005387dc8014e0f9a005387d08014e017a005382ac8014e00be0522800cc01dc003305b9000cc1564003305c1000cc148c003305b7000cc050c0033) (ReplayFast.packedGroup 1 0xcc0f94003303eb000cc041c003306c5000cc1f7400330703000cc1f7c003307db000cc091400330283000cc09cc0033))))
def a16 : List (Nat × Nat) := [(12,0x3880fc07c03c01d80ce06403101800ac054827013209704a024011e08903701a00c8040), (13,0x1c407e03e01e00ec070835819c0c806203001600ac054829013809804802300ec06e034019008203c017008001c008), (21,0x7101d20bc05802bc152089), (27,0x1f40f406f03701b00d60650310134094), (33,0xba009c04c01400700160088038018008), (48,0x7101d20b005782a412c089), (54,0xfc06703301800ac03c81d80e206e034010007002c), (131,0x3880f807803381900c0056027012e090038010001c008), (137,0x1e00ec06b033819a0ca064031012008c), (165,0x7101f80f807803381980c8060027813809003881b80c804101e004401c008), (195,0x3880fc07c03c01900b005482901300900380104040010), (196,0xf807b83bc1cc0df), (201,0x1c40a083f01f00ec070835818809004602000e206e0340190060010), (212,0x1c40a003f01e00c005c027813809004001c408203c), (217,0x3f01800ac03c81c40a004902000e004001900a004401c008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19836f800660fbe001980158006604360019800c8014e0f86005383e38014e0f9a005383e88014e1502005383e98014e111a005385a68014e1c7e0053855b8014e1cfa005383ec8014e076a005386bb8014e13560053878c8014e0fd6005380b88014e1c0e0a668015c2924005707df0015c1a14005707db0015c19f4005708910015c1f74005707030015c1f84005708670015c361400570a150015c3f840057043b0015c08a400570fdf0015c12d4005700b902e4400660f7e00198524800660fb60019833e800661122001981f5800660d8e001981f88006607ca001983ef8006602120019808580066021e0019800d800660032002b8124800ae13e6002b843e800ae0256002b847b800ae0e46002b8397800ae1022002b80ab800ae13fa002b8605800ae0172002b83e7800ae0826002b84c7800ae152e002b800b800ae177e002b85e0800ae12d6002b84c3800ae1806002b80bf800ae0d3e002b85fb81522003307bf000cc043c0033001b000cc0424003300190015c3f8c005709910015c263c005701430015c0544005705c70015c005c0a7d001b85e48006e17a2001b8022826520033010f000cc00640037045b000dc007c08c5001980848006600a600198292800660a82001982a280066027e0c0a8008c3d8c002303e50008c1f74002302d10008c100400230d270008c101c002307e10008c1f7c002307db0008c1094002302db0008c0934002300ff0008c040c0023002b0008c1bdc002307130008c0c2c002307170008c1c440023030f0008c1c5400230d9f0008c3acc002309130008c21a4002309150008c346c00230ccd0008c10ac002307970008c0fac002304210008c1d040023073d0008c0184002303f10008c0c1400230011000cc19f400330019000dc2d34003707d1000dc1f34003707c7000dc1f0c003707bf000dc006c00ef09f3003bc392c00ef08ed003bc061c00ef043b003bc285400ef0109003bc042c00ef0f75003bc1ef400ef0afb003bc1f0400ef0c0b003bc1f1400ef07cb003bc1fbc00ef013f04004006e169a001b83e88006e0f9a001b84488006e07e2001b83628006e07d6001b83f08006e0e2a001b83888006e0e2e001b83898006e081a001b837b8006e07ca001b83ee8006e0e06001b83ef8006e048a001b81418006e04e6001b813c8006e050e001b86e68006e1c92001b87dc8006e0daa001b80898006e00360077803b8047e1b0a011f850a8047e0172011f82e58047e046605c8803bc224400ef07e1003bc1c5400ef0713003bc1f7c00ef0109003bc014c00ef0af3003bc151400ef0543003bc04e41815005380878014e02120053800f8014e0ae60053869a81572003f004504ca4006e08b6001b823f8006e096e001b825a8006e08c6001b82548006e036a001b81198006e02de001b80228006e167a0994800cc3d8c00330425000cc0934003307dd000cc0b44003300ff000cc040c0033002b000cc1bdc003307e1000cc1c4c00330717000cc1c44003307df000cc0c3c00330715000cc349c0033030b000cc3acc00330869000cc245400330d1b000cc244c0033042b000cc367c00330797000cc333400330421000cc1d040033073d000cc018400330011000cc2244003303f1000cc1b14003303eb000cc1034003303e5000cc1c0c00330019000dc091400370283000dc09cc00370279000dc0a1c00370dcd000dc3924003706d5000dc044c0037014b000dc33c4003707bd000dc1f04003707c5000dc1f2c003707cf000dc20fc00370ae5000dc4024003701a9000dc043c003701d3000dc060c00370855000dc393c00370e4d000dc2f2400370bd1000dc01141329001987b1800660fb60019821280066049a001983ee8006605a20019807f80066020600198015800660dee001983f0800660e260019838b800660e22001983ef80066061e0019838a800661a4e00198185800661d660019843480066122a0019868d80066122600198215800661b3e001983cb80066199a00198210800660e820019839e8006600c200198008800660cfa0019844880066060a001981f8800660d8a001981f580066081a0019816d8006607ca0019820080066080e001984f98006611f600198476800660d760019835f800660876001984b2800660f220019808f8006604fa00198084800660216001980e9800660032001b85418006e0f8e001b83e18006e0f7e001b87f18006e1c96001b80c98006e1332001b87ba8006e131e001b80a18006e15f6001b800b814fa00330891000cc1f6c0033067d000cc047c003301d3000cc0064003700bb000dc064c0037015104cc400661122001983ed800660cfa0019808f8006603ee001980e980066021600198200800660fc200198545800661c96001987ba8006600360019857d800660d62001983e3800660f9a001983e88006615020019844680066027a001986818006613320019806182f1a00230f630008c1f6c002307dd0008c0c14002303f10008c1b14002303eb0008c0f94002304010008c349c002307e10008c041c002300190008c27cc002308fb0008c23b4002306bb0008c0f84002306bf0008c10ec002309650008c1e440023027d0008c007c002300530008c3804002309470008c104c002300770008c0044024b05230092c13c4024b05bf0092c049402c7067f00b1c1964036500118542800460f86001183df80046017a001184cc80046038e001180ea80046135a0011864d800460022016385df8058e19ca0163829c8058e0a62016380b183d7200ef0a75003bc16d400ef07ef003bc17c400ef05f3003bc02f400ef07d1003bc3e9c18250053800f8014e14ea00538029801de0b6a007783f7801de017a0fa08029c1f8400a707db0029c054400a70053003bc02f400ef05c1003bc13c400ef0125003bc16fc00bf068107904014e1f42005384cc8014e0f9a005380e38014e19360b24800fc2a14003f07c3000fc1efc003f07db000fc1274003f0491000fc1124003f001f0029c3dfc00a706810029c058c13a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7e1000cc1b84003306c7000cc3734003302e5000cc244c00330cdf000cc1bd400330877000cc345c00330435000cc3e6400330deb000cc3e1c003306df000cc1f7c003307db000cc006400570fb90015c393400570e510015c1f3400570a8b0015c1f4400570a810015c223400570b4d0015c2adc005700bb0015c1f64005707eb0015c08b400570d570015c086c1aed001987b1800661122001983ee800660e060019816880066002200198470800660dc600198693800660dea001983f0800660dc200198363800661b9a0019843b800661a2e00198172800661226001983aa80066199a0019866f8006608560019821a800660d9e00198369800661f32001986f5800660fb600198182800661f0e) (ReplayFast.packedGroup 2 0x1983ee8006605a2001983f0800660e06001980088006611c200198370800660d8e001986e68006610ee00198367800660da6001986f5800660df60019837a8006614920019800c800ae0276002b81418371200330f63000cc292400330891000cc1f7400330703000cc0b4400330011000cc2384003306e3000cc349c0033))))
def a17 : List (Nat × Nat) := [(8,0x3880e905802bc152089), (12,0xe202c015e0a904b8240112041), (13,0x174823c09e04e024007c03b010005802000e), (15,0x8f00f807602000f807402c00e), (47,0x7d03c81c4092037010006402c008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa990050c1f5c01430ea303f5401de1ec60077811c801de046a007783f5801de1d4607d6802cc3d8c00b30b3f002cc05d400b30661002cc2c5c00b30e9506734011614ea004583e5801160f9e0045855b801161f5a0045855d801160286004586eb80116157e0b048015c1d34005708b10015c1f84005703b30015c0ca400570d170015c27ec005707230015c1cd40057082b0015c0eb41a6d001987b1800661162001983f0800660fbe001983ee80066061a0019837f800660032002b835e800ae0532002b8015801160db60045813c8373a005709f70015c1c7c10f9001986e68006613f60019813a800660e4209f6800bc3d8c002f0d27000bc22c4002f07e1000bc1f74002f0715000bc398c002f06ff000bc0ca4002f0dcd000bc0a74002f02a5000bc0a8c002f027f0614400461ec6001183ee8004605a200118381800461a4e00118458800460fc2001183ed800460022001784718005e1ef6001780728005e00b20017837a8005e0df60017837e8005e0dc20017836f8005e0dc6001786668005e0f82001787c38005e01ae001781738005e10f2001787598005e12260017848a8005e0856001783aa8005e19be001781f58005e1bda0017868b8005e0652001786e68005e0d960017874e8005e002e001983c480066141a001986b380066066a0019806c8006611ea001981d68006614aa0904800bc3d8c002f07c5000bc1f2c002f07cf000bc20fc002f0ae5000bc0fd4002f07e1000bc1f7c002f00ed000bc25f4002f0017000cc1acc003300e3000cc1f9c003307e9000cc00640057080b0015c1f34005707d10015c223400570ab70015c1f64005701fb03eb400661ec6001987db800660862001983e780066107e0019857280066084a001983ee800660e06001983f0800660fbe001983ed800660cfa0019862c800660032002b801580116142a004580828011607f6004587278011612460d8e8015c3d8c0057083f0015c2b9400570c590015c10c4005703f50015c1094005707dd0015c1c0c005707e10015c043c005701d30015c00ac008b038f0022c0e8c008b03af0022c0284008b09050022c0a54008b0dcf0022c1054008b0045003bc1f3400ef0a83003bc1f4400ef0a81003bc223400ef0b4d003bc391c00ef013d003bc31bc00ef08b7022e401161ec60045821980116107e004585728011618b2004583ed801160cfa004587db801160f8e004587d2801160f860045873e80116165a0045855b801161f5e004583d6801161f9600458585801161fc60bb48015c2954005701150015c2414005707d10015c1f34005707c70015c1f0c005707bf0015c2f2400570c1105e3400661ec6001983e780066107e001985728006618b2001983ed800660cfa001983f0800660fbe001985c58006619c6001980e980066022a001980b0800661002001987d7800660186001980a182662002f0f63000bc3edc002f0431000bc1f14002f07cb000bc1f3c002f083f000bc2b94002f0425000bc1f74002f0703000bc1f84002f07df000bc005c00330c59000cc00ac00330a55000cc045400330905000cc1f4400330801000cc1f3400330fa5000cc285400330e7d000cc074c003300190022c3ebc008b00c30022c050c1331002b83ef800ae0d0a002b83ed800ae0cfa002b87db800ae0862002b83f0800ae19c6002b81d7800ae120a002b800c800ae142a002b8082800ae1c9e0d8e800cc086c003300190015c272408d100198087800660436001986088006613920456800bc3edc002f0425000bc202c002f07cd000bc1f44002f0a81000bc2234002f0b4d000bc0454002f0ab7000bc0e3c002f0ce3000bc1f64002f07d7000bc2a0c002f0477000bc117c002f01b1000bc088c002f013d000bc05ec1165001183ee8004605a200118381800460022001784708005e0dea001783708005e0dc60017800c8005e1d3a001783638005e002e002b87628373200330f63000cc349c003307e1000cc0064005709150015c318c005702e70666400661a4e001983f0800660d8a001986e68006605ca0019868b800661d120912800bc3d8c002f07dd000bc1c0c002f02d1000bc0044002f08e1000bc1b8c002f0d27000bc1b84002f0f87000bc1b7c002f06fb000bc1bd4002f0785000bc0f94002f07e1000bc1f7c002f07db000bc0fc4002f06c7000bc0c14002f0dcd000bc37ac002f0f99000bc0b94002f0877000bc345c002f0913000bc0fac002f0435000bc10ac002f0755000bc337c002f0019000bc00ac002f0053000bc01dc002f09f3000bc21f4002f0137000bc1c8c002f072f000bc27f4002f0f79000bc04bc002f0681000bc005c008b04990022c14d4008b056b0022c3c9c0a05001780978005e150a001783e18005e0f7e001786b88005e11ee001787db8005e002e004583e6801160fa20045854080116111a0045855b801160fb20045811280116008a00b98209802e6028600b9854b801ba00ef0f63003bc3edc00ef0435003bc1f6c00ef07dd003bc0c1400ef03f1003bc0f9400ef07e1003bc092400ef0279003bc0a1c00ef0f79003bc041c00ef0017003bc1f3400ef0077005cc1f4401730415005cc0454017303b506e74005e0fbe001784058005e1796001785928005e1f72001783e08005e0f7a0017853d8005e19d20017805e8005e002e00b9800f802e600ae098e803bc1f3400ef0a83003bc1f4400ef0a81003bc04f400ef088d003bc2adc00ef07d9003bc1fac00ef0225003bc1a0400ef0d77003bc076c00ef01a1003bc087400ef0221003bc279400ef091f003bc31dc00ef0159003bc05dc1561004583ef801160fb600458022801de00ee00b980bd802e616e200b98109826aa00ef056d003bc117c00ef0d77003bc08441815006180bd80186003e00618109826aa008b07df0022c1f6c008b05590022c148c008b05bf0022c011400c3017b0030c076c1061005386b38014e05060ee48015c1b3c005706d30015c25cc00570dc50015c1ccc005702830015c27f40057013b0015c0eec0669) (ReplayFast.packedGroup 4 0x4970076c2a1401db07c30076c1efc01db0e250076c2f2401db06d90076c349c01db07dd0076c1c1401db00dd0076c038401db06710076c19bc01db08b10076c1f6c01db06e50076c2d5c01db025f0076c35f401db0fa30076c3eac01db08630076c236401db07eb0076c124c01db04090076c0bcc01db04290076c33d401db02390076c051c01db080f0076c0b5401db01a30076c21d401db076b0076c0fac01db01cd0076c073c01db09950076c0324137d00e983f0803a605be00e983ee803a60e0a00e98458803a61f3e00e98372803a616ae00e9812f803a611b200e981e28229a01cb0f630072c1f7c01cb06890072c1a1401cb0e990072c37ec08b100d983ee803660fb600d9801680366134600d98064826a201af0f63006bc2a1401af07c3006bc004401af0a69006bc37ec08d500cf82938033e00e604848062c10ec018b0d6104304030e01f200c383368030e008200c380ef8033a017f0c6f005fc03e4017f0b71005fc2ab4017f00410558402f6017e0f22805dc1b74017706db05df402e61ec600b98693802e6116200b983f0802e60fba00b981d8802e60e2e00b98194802e605ce00b985f4802e607aa00b98178802e611de00b98498802e6074a00b98666802e60eba00b980b6802e61b8600b983a382a8a01430f630050c34ec014307e10050c1f7c014307dd0050c1f6c01430d0b0050c06340143020b0050c3a04014309a70050c0384014300e90050c0314014300cd0050c2cac0143))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4770076c1a2c01db049f0076c03a401db03fb0076c2f2c01db07cd0076c1f4401db088d0076c2adc01db0e2d0076c126401db07e10076c0b7c01db0cf10076c3a5401db) (ReplayFast.packedGroup 0 0x76c3d8c01db040d0076c039401db07df0076c1a1c01db06850076c01cc01db))))
def a18 : List (Nat × Nat) := [(8,0xe202c015e0a9), (11,0x3880fa07a02e015e0aa052027412e084), (12,0x1c407a02e014809e04e026c12e084), (21,0x1c407f03f41ee0f407583a417c0bc055027813808f), (34,0x76a2bf04401e00c0027810006002d0100064022009), (41,0xe203041700b004f027012e089), (44,0x358974038809903f817c03e015), (48,0x4001fc0f406e02780f807602000f807402c00e), (59,0xed61c407f82040e2061), (80,0x1dac3880ff04001840bc055028008003e00e), (92,0x7101fe0fd06082bc134040), (93,0x5d206a8254038018), (94,0x17809402000f20760388104052026), (95,0x6b108f015009e03b01b808003e00e), (97,0x9b02d80f205701d80e006e01f), (98,0x1dac2020c103f81f00e806e034017807c037), (103,0xe2030015c09902000b8038010), (107,0xe203001600af02000b0050010), (108,0x71025c11e037017809e03e01780a803e01a), (114,0x3880c0057827007a010), (116,0xe203f41780af056828013a099), (118,0x7101800af04c821407a010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40d0089c1bfc0227075d0089c216402270a850089c1f0c022707bf0089c389402270bc90089c126c022707e70089c1a1c022704770089c03b4022700cf0089c0374022700df0089c19d4022706710089c1f6c02270d050089c0ec4022701130092c047c024b0a810092c226c024b01250096c1024025b0bf30096c38e4025b0a1b0096c33d4025b0dcd0096c0914143d012580de8049602e6012583f0804960fbe0125806e8049601be01258070804960fba012583ed80496024a012d84c9804b60192012d8055826a2024b01bd0092c0504024b02390092c2914024b0ba90092c0744024b01330092c1e04024b012d0092c1ab41085011f87b18047e0fc2011f81d88047e1a0a011f83ae8047e0fba011f86ee8047e1c56011f81e08047e074a011f81d38047e199a011f86e78047e05c6011f81a18276202270f630089c126402270cf10089c2a14022707c30089c203c02270b1d0089c3b04022701a30089c31cc02270c430089c00b4022704310089c38ac0929010b87b18042e0fbe010b83428042e1796010b83e68042e0fa2010b84468042e156e010b83448042e08b2010b874a8042e092e010b85428042e0f86010b83df8042e1c4a010b85e48042e0936010b83f38042e0d16010b824f8042e19e2010b83438042e08ee010b80768042e019e010b82068042e1162010b83f08042e0fb6010b837e8042e0dbe010b83728042e0216011384078044e163a011381288044e04c6011381778044e05d6011386e68044e0926011380878044e0932011387608044e0226011f83ec8047e1a0a011f81d88047e007a011f815380ca2022701470089c223402270ab70089c230c022706710089c19bc022701750089c3f6402270b510089c3c1c02270b9b05a14043e1ec6010f83ee8043e04ea010f83ef8043e0d0a010f85e58043e0f9a010f83e88043e111a010f855b8043e0d12010f822c8043e1d2a010f824b8043e150a010f83e18043e0f7e010f87128043e1792010f836c8043e0e0a010f83f08043e01c6010f806e8043e0d16010f833a8043e0fb6010f82168043e1f02010f87c18043e044e010f80ba8043e1aaa010f820b8043e02be010f84828043e048204908085c3d8c02170cf10085c1f6c021707df0085c1a1402170a850085c03b4021706870085c11dc021706df0085c2c74021707c30085c203c021706e70085c1bf402170bcb0085c1f34021707d10085c223402170ab70085c230c021706890085c116402170e950085c125c021707bf0085c389402170bc90085c126c021707e70085c1b640217068b0085c127c021700cf0085c1f74021707050085c1f84021700e30085c0374021700e10085c19d4021706710085c1034021701090085c2584021709730085c3e54021703fb0085c0de40217037f0085c124c02170dcf0085c09e40217010b0087c3414021f03010087c0c44021f03150087c1f64021f01750087c3f64021f0ef70087c1254021f01130087c3ddc021f097d0087c1024021f094f0087c043c023f03dd008fc3e04023f0ccd008fc0444023f0427008fc224c1885011382148044e07260113824c8044e1d82011380a38044e03760f968087c3d8c021f06e70087c1b7c021f06fd0087c1f84021f07dd0087c253c021f02ed0087c336c021f097d0087c0e7c10f5010b87b18042e0fbe010b83428042e0d16010b824f8042e0d12010b822c8042e06f2010b81bf8042e1b9e010b83438042e08ee010b836f8042e0dfa010b85e58042e0f9a010b83e88042e111a010b855b8042e1186010b85428042e0f86010b83df8042e1792010b824d8042e0fce010b83f08042e01c6010b806e8042e0cea010b82068042e1162010b83ee8042e0fb6010b80858043e0e76010f81d48043e0612010f816b8043e0e9e010f83a98043e1b9a010f81708043e0652010f87c68043e0762010f81df8043e0776010f83ec8043e1eee010f849e8043e02ea010f87ec8043e0812010f84a78043e0fd6010f86aa8043e13d2010f80af8043e06be04908085c3d8c021706e70085c22c4021707e10085c2d6402170ccd0085c0ba4021703b30194404261ec60109836c804261d2a010983ee804260e0a01098458804260fc2010983ef8042606260109814a804260526010986e68042604ea010980848042e12c6010b84bc8042e1176010b81bf8042e0d92010b86e78042e0e5a03088084c3d8c021307e10084c1f7c021303130084c0c7c021308b10084c1f74021302a10084c04140213092d0084c33d4021303930084c0b5c02130b030084c0c24021303a504ae403b61ec600ed83ef803b60d0e00ed8345803b60d0a00ed8206803b6116200ed83f0803b60fba00ed8693803b601ca00ed874a803b600e600ed823b803b6179600ed824f803b61c5a00ed816f803b60f9a00ed83e8803b6111a00ed855b803b601d200ed80768042601f20109837e804260dce0109807f80426020e0109818f8042605260109815080426020a010986e680426125a0109867a8042605da010981698042604ea010985818042612260109866f82572020f0f630083c1b64020f0d270083c1f74020f07050083c22c4020f07e10083c35fc020f09730083c0ecc020f03b50083c0dfc020f0ccd0083c373c020f02d50083c09e4020f03a901844041605420ed0807fc3d8c01ff06e7007fc1bf401ff00e9007fc38b401ff0e95007fc349c01ff08b1007fc1f8401ff07dd007fc094401ff029f007fc0ab401ff02ef007fc373401ff0d7f007fc00f401ff097b007fc09d401ff03b3007fc257401ff0b030666403e61ec600f98074803e60fc200f9816f803e60db200f98693803e60fba00f98382803e6116200f9842c803e60dfe00f987d5803e601f200ff846c803fe04a200ff814f803fe1b9a00ff86bf803fe05a600ff81da803fe10ea00ff868c8373a01f30f63007cc1f8401f302df007cc1b6401f30d27007cc22c401f307dd007cc33d401f303bd007cc0b5401f30329007cc398c01f30875007cc0a5401f30dcd007cc34641b9d) (ReplayFast.packedGroup 4 0x4770085c2f2c021704590085c126c02170cf10085c127c021707cd0085c389402170e950085c1b64021707e70085c1f4402170bc90085c125c0217088d0085c230c02170ab70085c042c021f0d7d0087c1bfc021f07eb0087c1d74021f01130087c10b4021f0e6b0087c390c021f010f0092c3e0c024b080f0092c2c74024b01110092c05d4024b0fd90092c1db4024b0d550092c085c024b02190092c0884024b04170092c057c024b00d30092c26c4024b04910092c0fc4024b08930092c2bd4024b0cbb0092c3734024b040905f94044e1ec6011383ef8044e0d0a011383458044e093e011383448044e08b20113836c8044e1162011382068044e0fba011383828044e02160113837f8044e0eba011385e58044e0f9a011383e88044e111a0113855b8044e0fc2011386be8044e0fd60113874a8044e092e011385428044e0f86011383df8044e1c4a011385e48044e0936011383f38044e01da011380678044e01c60113806e8044e0cea011383ed8044e09320113811c8044e0226012583ec8049602ea01258619804960376012586aa8049608d6012586b08049602be012580cd80496032a012582488049618ae012581248287202270f630089c1f7c022706850089c2f2c022707cd0089c1f440227088d0089c2adc0227068b0089c127c022706890089c1164022706d90089c1f84022708b10089c1f74022707050089c042c02270d7d0089c1fac02270e950089c125c022704990089c08e40227))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa850085c1f0c021707bf0085c1f74021707050085c1f84021700e30085c0374021706870085c1a2c021706750085c19bc0217040d0085c1f6c0217066d0085c22c40217) (ReplayFast.packedGroup 0 0x2170f630085c1f7c021706850085c1a24021700ed0085c033c0217))))
def a19 : List (Nat × Nat) := [(118,0x3880c0057826407a010), (124,0xed61c407e82f015e0ad0520274132084), (127,0x7101fa0c005e02bc15a0a504e826411a084), (130,0xe203f41d80ad050827413608c), (131,0x3880fd07202f015e0ad04e826813208c), (132,0x7101fa0f406002f015a09d04d8264118084), (133,0x3880c004c824007a010), (143,0x7101fe0fd07a835019e0ad)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x930520404b602ea012d8034804b60fc2012d83ef804b601ba012d8070804b60d16012d8337804b60fba012d83ed804b60426012d810a804b60442012d854d804b60efa012d8087804b61196012d8064804b61c5e012d806082db2024b0f630092c1f7c024b06890092c1a14024b05370092c1f9c024b0b250092c1f34024b07d10092c2234024b0ab70092c042c024b07d90092c230c024b0fd90092c00b4024b07dd0092c1c14024b03f30092c1f84024b00e30092c0374024b068b0092c19c4024b066f0092c1034024b08b10092c1f6c024b0d090092c3b8c024b01250096c14e4025b0e2f0096c3434025b00c10096c054c025b0b570096c04b4025f012f0099c2724026704310099c032c02670d630099c2ffc026704250099c1dec1275012f87b1804be005a012f8060804be0216012f8686804be0fbe012f8344804be0d0a012f8592804be0f9a012f83e8804be111a012f829b804be0fce012f8338804be0cde012f83ee804be0fb6012f810a804be043e012f8616804be148e012f865c804be0a5e012f85a1804be16b6012f842b804be18ae012f8587829fa025b0f630096c3424025b07df0096c1a24025b06850096c2c94025b07cd0096c1f44025b088d0096c18d4025b05370096c1f9c025b068b0096c14ec025b066f0096c1f84025b07dd0096c10ac025b01b90096c06ec025b08470096c2c1c025b07790096c149c025b0de10096c0b7c025b08750096c0ffc025b02d50096c2e6c025b0cf50096c3334025b0a7f0096c0ecc1b5d012587b1804961a12012583ef804960d1201258342804960a6e012583f380496164a012583e6804960fa20125844680496156e01258461804961fb2012586728049619ce01258542804960fc2012580718049601ba01258338804960cde012583ed8049603b601258087804960442012580f78049603e6012583d3804961392012583bc80496085601258092804b60a4e012d8716804b605be012d8136804b60a6a012d843a804b60346012d8060804b607fe09be8092c1f7c024b07db0092c02cc024b0f4d063a4043e1ec6010f83ed8043e03b6010f82198043e0f7a010f82008043e0fc2010f83ef8043e01ba010f806f8043e0cea010f83378043e181a010f84d88043e1dce010f86838043e0346010f80cf8043e118e010f85a68043e042e010f87168043e1026010f858e8043e18ea0d928085c3d8c021707df0085c1a24021706850085c2c94021707cd0085c1f440217068b0085c14ec02170ce50085c339c0217002d0085c2a14021706750085c19c40217066f0085c1f84021707dd0085c1f6c021704390085c341402170ea30085c0ec402170d490085c3e0c021705390085c14cc021701a30085c0304021701530085c08e4021700ed0085c147402170ee30085c0fec0217010b0087c10c4021f00cb0087c26fc021f0d630087c063c021f01ef0087c10ac021f0c090087c26cc021f09350087c14bc021f04170087c1074021f0dd50087c3d14021f06db0087c1d7c021f0d53053f4042e0346010b82008042e0cea010b83388042e0cde010b83f08042e0fb6010b86218042e1362010b81ff8042e163a010b80fc8042e05be010b86bf8042e196a010b81598042e085608748076c1f8401db07df0076c037401db00e10076c19d401db06710076c19bc01db07dd0076c1f6c01db00690076c010401db0c430076c26c401db00c90076c07b401db01ef0076c265401db09b90076c00741629004183ef801060fc200418070801060cea00418338801060cde004183ee801060fb60041806580106019a004184df801060126004180f7801061662004180ad826ca005b0f630016c1f7c005b06850016c2a14005b07c30016c1f84005b00dd0016c037c005b06890016c1a2c005b06750016c19c4005b066f0016c1f74005b07db0016c03b4005b00cf0016c042c005b00730016c38ec005b0b530016c339c005b0b250016c3a64005b053b0016c1474005b05390016c1f34005b07d10016c2234005b0ab70016c044c005b080f0016c2c74005b00410016c1f64005b0f830016c390c005b0d490016c0514005b01a30016c14cc005b0c730016c306c005b02390016c0fac005b002d0087c024c021f01ef0087c310c021f0a810087c3024021f09b30087c0334021f052f0087c056c021f0d070087c2a84021f02470087c0d84021f03fb06e4401061ec6004183ef801060d12004180858010600e600418673801060fb60041834280106150a00418076801061d320041808980106163a004183e180106101e00418592801060f9a004183e88010616a60041829c801061c760041828e801060d160041829d80106019e004183ee801060e0a004183f08010601c60041806e801060cde00418206801060cda004184588010603b60041861980106169a004181c98010605f200418087801060e6e00418210801060dce004183ae801061422004188128010618ea0041842c80106063a004184978010612660041821d8010607be004184e480106106e0041829980106123a004181108010600820125820c804961dce0ab08089c1b7c0029010f87b18043e0fbe010f83448043e0d0a010f80398043e164a010f83e68043e0fa2010f83458043e0a76010f874c8043e0fc2010f81c98043e05f2010f80878044e162e011381ef8044e06ce0113847f8044e1202011384688044e0e960113875b8044e0dfa0d4c8087c3d8c021f07df0087c1a24021f00730087c339c021f06850087c2a14021f07c30087c3a64021f0e6b0087c203c021f02f90087c1a2c021f053b0087c0e4c021f0b530087c14e4021f07db0087c076c021f0b250087c1f34021f07d10087c2234021f0ab70087c230c021f05370087c1f9c021f0e3b0087c1474021f07e10087c038c021f00dd0087c19d4021f066f0087c05d4021f0fd90087c3554021f0d790087c105c021f015f0087c0884021f052f0087c26c4021f02470087c0d94021f04250087c067c021f01990087c243c021f09070087c1d4418ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1258619804960346012580dc80496108e01258583804960a4e012585b380496188601258540804961a4e0125816f8049603f2012580f78049607fe0125861180496185a012587058049614fe01258586814ba01970f630065c1f7c019706890065c1a1401970b250065c1f34019707d10065c223401970ab70065c042c019707d90065c230c019705370065c1f9c01970ce50065c339c0197002d0065c2a14019707c30065c1efc019707e10065c038c019700dd0065c03840197068b0065c19bc019707dd0065c1f6c01970fd90065c049401970bc10065c01a4019701750065c04b4019709ab0065c35e40197076d0065c1a9c01970e2f0065c032c025f00cd0097c3134025f00c10097c1df4025f) (ReplayFast.packedGroup 2 0x4961ec6012583ef804960d120125834280496164a012583e6804960fa20125844680496156e01258085804960fb2012583ed80496005a0125806580496162e0125870f804960a72012580ed804960c6a0125829b804960fce0125833a804960ce201258337804960fc2))))
def a20 : List (Nat × Nat) := [(22,0x1c4060026407a010), (32,0x358871010007903b81a00c203d01800a404001f), (101,0xe2030015a09c04c818407a029), (118,0x358955038808003c81a00c203d01800a403e011), (133,0xe203fc1800ad04e026407a029), (135,0x6b131b174438817805682000fe07903080f4052011), (137,0xe202b4152091), (146,0x7101800ad04e026410007103780f4060029), (150,0xd626362e8955038817f05682000fe06101e80a403e011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a30092c0494025f00e30097c2adc025f07eb0097c1d5c025f0a5f0097c37c411f900e383ef8038e0d0a00e3853a8038e111a00e38071804be0fa207ee8092c1f7c024b068b0092c1a14024b07d70092c17cc024b0ab70071c223401c5010b87b18042e085a010b821d8042e1d2a010b87128042e005a010b83ef8042e0d0a010b853a8042e0f96010b83f08042e01ba010b80708042e0d16010b83ee8042e01f2010b87be8042e0c2a010b86b28042e0fae010b83058042e0ade010b82eb8042e156e010b811c8042e02aa010b80348042e111a010b83088042e1432010b87848042e1002010b80b98042e004e010b86558042e00ae010b80988042e1712010b87a482e3a01f30f63007cc3a5401f307df007cc1a1401f300f90085c1744021702390085c08ac021705d50085c3a8c0bb100f987b1803e6087600f9874a803e60fbe00f98342803e614ea00f983e5803e60f9e00f9841f803e6081a00f9807c8042e156e010b84018042e0472010b81158042e021601258092804be0dfa012f8373804be01fe012f80848041a024b0f630092c349c024b06d90092c1f74024b07050092c1f7c024b06850092c1034024b08b10092c1f84024b07db0092c2164024b0d7d0092c1bfc024b06130092c3ed4024b03b10092c24c4024b08ef0092c35fc024b0303077a4042e1ec6010b83f08042e05be010b86938042e0db2010b83ee8042e0e0a010b83ef8042e0d0a010b82068042e1162010b83728042e16ae010b812f8042e1afa010b87da8042e11b2010b83098042e19ea010b81de8042e074a0930807cc3d8c01f307e1007cc0b7c01f3043b007cc1b6401f307dd007cc1c1401f308b1007cc036c01f306e5007cc2d5c01f3025f007cc216401f30d7d007cc1d7401f308d9007cc041c01f307eb007cc33d401f30295007cc089401f302d5007cc373c01f307d9007cc3bd41ab1007d87b1801f60876007d8059801f61d2a007d8712801f6005a007d81f6801f60fbe007d8342801f614ea007d83e5801f60f9e007d841f801f615ca007d8345801f60ce2007d8206801f60fc2007d83ed801f60196007d83e8801f60f9a007d8405801f60f82007d83de801f619d2007d803e803e614e200f98716803e605be00f985dd803e61d1e00f987d7803e60c0e00f9872f803e601b600f981f0803e60dca00f98465803e601a600f987d1803e600ae00f98049803e60fee00f9879d803e6029200f980098263201b700f9006dc1bf401b706e7006dc03fc01b7010900834034e0f9e00d3841f8034e15ca00d383ef8034e0d1600d385dd8034e1a4e00d383f08034e01ba00d380708034e0fb600d384658034e1ec200d386558034e153600d3820e8034e100200d385eb8034e073a00d381d8823ba00fb0f63003ec02cc00fb0e25003ec1f7c00fb0685003ec1a2c00fb0e95003ec032c00fb07d1003ec1f3400fb080b003ec1f0400fb07bd003ec33a400fb043b003ec00b400fb0a75003ec1f8400fb00dd003ec037c00fb0671003ec1f6c00fb007d0069c222401a700ab0069c085c01a700a50069c02b401a700db0069c306401a70d730069c306c01a703e50069c109401a707ef0069c009401a700d30085c038c02170ab70085c356c021707d70085c390c0fb100e387b18038e005a00e380598038e1c4a00e383ef8038e0d0a00e383e88038e0f9a00e384058038e0f8200e383de8038e19d200e380128038e0db200e3874a8038e07da00e3853a8038e0f9600e383e78038e107e00e383ee8038e0e0a00e383f08038e01ba00e380708038e157600e384018038e1fb600e3872f8038e19b200e384ca8038e134a00e383dd8038e07e200e380c08038e1bae00e384828038e15b600e3804e8038e0fee00e3814a8038e06ee0ec28069c3d8c01a70e250069c33a401a70e950069c00b401a703ed0069c1f7c01a706850069c29d401a707cb0069c1f3c01a7083f0069c1f8401a700dd0069c038401a700d30071c200c01c70e5f054d4034e1ec600d3836c8034e1d2a00d387128034e0fba00d383828034e0fc200d383ef8034e01c600d3806e8034e0d1600d383428034e0cde00d383ed8034e0cda00d3855b8034e1ab600d383eb8034e1f0200d380ed8034e0ee200d380698042e1b02010b81f88042e06be010b84828042e145e010b804e8042e19b6010b83ae8297a0197088d0065c2ce401970b170065c3e0c019708c30065c3f64156d00b387b1802ce005a00b383ef802ce0d0a00b38542802ce0f8600b383df802ce0fc200b38071802ce01ba00b3806f802ce0d1200b3833a802ce0ce600b38338802ce0fb600b38673802ce164a00b383de802ce0f9a00b383e8802ce111a00b3855b802ce021600b383ec802ce019600b3858b802ce1c4600b3870f802ce178200b3829c802ce03b600b3805980496024a012f821d804be044a012f85a6804be1c5a012f8409804be004a012f8639804be112a012f8212804be034e012f80cf804be03ca012f810b804be015a012f8297804be18ea012f86b9804be06de012f81b1804be0ee2012f81f2804be1212012f820e804be167e012f8445804be12da012f820d828d2024b0f630092c00b4024b00b30092c1f7c024b06890092c1a14024b0b250092c1f34024b07d10092c2234024b0ab70092c042c024b07d90092c1f6c024b00cb0092c2c5c024b0e1f0092c14e4024b01db0092c1f84024b00e30092c0374024b00df0092c19d4024b066f0092c0494025f09c90097c085c025f02210097c2224025f09b10097c149c025f01a30097c38b4169900b387b1802ce0fbe00b38344802ce0d0a00b38592802ce0f9a00b383e8802ce018200b38059804be169a012f87168149a024b0f630092c1f7c024b06890092c1a14024b0b250092c1f34024b07d10092c2234024b0ab70092c042c024b07d90092c1f6c024b002d0092c032c024b0b170092c387c024b05390092c076c024b0ce70092c1ef4024b04010092c2a14024b01250097c2d34025f0e2d0097c204c025f0b1d0097c3b3418e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6e50009c034c002708cb0009c3e8c002700570009c024c002705f70009c3cec002701490009c004c1319010b87b18042e0166010b874a8042e0802010b80168042e07da010b83ef8042e0d0a010b853a8042e0f96010b83e78042e107e010b85728042e0d16010b82068042e0fc2010b82048042e0182010b80658042e0fa2010b83e68042e1016010b873b8042e1c5a010b816f8042e1776010b87d78042e01b6010b83728042e04be0c6c803ec3d8c00fb043b003ec02cc00fb002d003ec1f7400fb0705003ec1f8400fb07df003ec037400fb00df003ec19c400fb07db003ec01f40217010b0092c2c84024b00ab0092c0294024b00ad0092c3064024b0d730092c306c024b03e50092c1094024b) (ReplayFast.packedGroup 2 0x9c3d8c002700b30009c3894002707df0009c1a140027068b0009c3a54002700cb0009c1f44002707cd0009c202c002707c10009c1ef400270ce90009c042c0027043b0009c00b400270a750009c1f2c002706710009c1034002707e10009c1f6c00270e2d0009c0b7c002700e90009c036c00270e8f0009c181c002703fb0009c0f840027))))
def a21 : List (Nat × Nat) := [(9,0x1dac3880fd06002bc15a09904081c007a029), (62,0x1c406002b413208103700f4060029), (89,0x7101800ad04e026407a029), (101,0xd621c407002040f8070), (109,0xed61c407e83001780af0568274132084), (113,0x7020e204782200c0056826411008102400f405e029), (124,0x3880fd06002b413a09904081c407a02e), (133,0xe2030015a09904080f4062029)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa583ed80296014a00d380648034e084a00d380d28034e033a00d380cb8034e0fde00d383fc8034e06e200d385578034e0ff600d3849d8034e0dfa00d380698042e01c6010b802b8042e0156010b80e68042e1712010b84448042e1b66010b81f48042e14e2010b82148042e05be08d88071c3d8c01c707e10071c1f7c01c700dd0071c038401c7068b0071c1a1401c707dd0071c269401c70cab0071c265401c7041d0071c180c01c703f10071c288401c70b4f0071c0ee41b9d00d383eb8034e156e00d384468034e0fa200d383e68034e101600d380128034e004e00d385388034e15fa06028064c0304019307e10064c1f7c019300dd0064c0384019306710064c19bc019307dd0064c1f6c019309990064c358c019301cd0064c073c019300c90069c26e401a709950069c0074162900ad8373802b60eb206fe8052c3d8c014b00690052c337c014b0cd30052c29c4014b08010052c2c84014b00250052c05cc014b00ab04d2401f61ec6007d83ee801f61432007d8682801f60742007d8382801f60fc2007d8498801f611e2007d86df801f6076e007d8395801f61602007d86c4801f6201a007d83ac801f60e9e0ccc8009c3d8c002700b30009c3a54002707df0009c1a1400270a750009c1f2c002707cf0009c20fc00270ae50009c1f74002707050009c1a2c002707e10009c10ec0027010b0009c01f40027042b0009c004c014b01bf0052c0294015b06150056c182c015b060f0056c3414015b02390056c1fa4015b07ed0056c2864015b03a10056c24c4015b08f10056c36fc015b03b70056c1cac015b0b010056c3624015b100d0056c1d64015b074f0666402961ec600a580858029600fa00a5800980296038200a580df80296016600a5874a802961c4a00a58016802960fc200a583ef8029601ba00a5806f802960d0a00a58338802960fb600a5807c8029618e600a58012802960ae200a582b4802961d4600a5811c815b2002707df0009c1a2c002700a50009c004c0fad00a587b180296016600a58712802960fbe00a58342802960d1600a5874a80296019600a583e8802960f9a00a58405802960f8200a583de8029619d200a5808580296005a00a583f08029601ba00a5806f802960ce200a583ed80296156e00a587d6802961c5a00a5853880296004a00a5844a80296015600a58052802b6015a00d3860c8034e1ae600d381f28038a00270f630009c02cc00270e250009c1f7c002706850009c1a2c00270e950009c032c002707d10009c1f340027080b0009c1f04002707bd0009c33a40027010b0009c01f40027042b0009c10ec002704010009c00b400270a750009c1f2c002707e10009c0374002700df0009c19c4002707db0009c004c01a70a710069c2c7c01a700250069c31cc01a708950069c109401a700ab0069c029401a700ad0069c306401a70d730069c1fbc01a703e50069c038c01a70d5b0069c3e0401a703930069c390c01a709110069c2fac01a707d90069c0d7c18f5) (ReplayFast.packedGroup 4 0x18446800061c4a00018342800060ade0001874a800060c16000180348000614ea000183e5800060f9e000187b7800061aca0001806080006107e000183f08000601ba00018070800060ce2000183378000601560001866680006084e0001817180006076e000186d48000614420001819480006083a000184d28000600ae00018049800060f4a000185c480006137e000180008034e15d200d381ff8034e0fee00d3856183bd201570f630055c0dc4015700a50055c10ac0157002d0055c338c01570d050055c1f7c015706850055c1a2c015707d70055c2adc0157088d0055c1f44015707cd0055c202c015700b30055c38940157056f0055c3a540157060b0055c01a401570d650055c0304015706d90055c0fb4015707dd0055c1c14015707e10055c0374015700df0055c1f6c01570bf10055c1d6c015700e30055c015c015700ab0069c1e9401a708950069c0f9401a70b150069c29c401a709050069c0f9c01a702df0069c0b5401a70afd0069c09d401a70791043a402961ec600a5845880296081a00a583ee802960e0a00a58059802960db200a5805680296005a00a5867180296074200a583ef802960d0a00a58345802960fae00a5855b80296111a00a583e8802960f9a00a584058029614ea00a583e5802960f9e00a587b7802960c6e00a58712802960ade00a5874a802960c1600a580348029602a600a586b280296018200a5800980296107e00a583f08029601ba00a5806f8029601c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x182b7800061aca0001836c80006005a000183ee800060e0a00018206800061162000183f08000619c60001868280006015a000180008002e004a000b80138002e0042000b800e8002e14e2000b83018002e10ca000b816f8002e1c16000b816a8002e05a6000b86668002e0fe2000b81db8398a00030f630000c02cc00030e250000c1f7c0003068b0000c1a140003056f0000c00b400030e950000c182c000300690000c0304000306710000c19bc000300010005c17cc0017000b002bc30b400af008d05c7400061ec6000180528000608560001845880006081a000183ee800060e0a00018059800060db20001805680006005a00018671800061a0a000183ef800060d16000183eb80006156e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15b0005c2a9c001700cd0005c2fbc0f0d000187b1800060fbe00018342800060d16000183eb80006156e00018446800060fa2000183e680006101600018059800061c4a) (ReplayFast.packedGroup 0 0x17))))))
def a22 : List (Nat × Nat) := [(0,0x1c407e03e41800ad04c81c407a029), (5,0x702357847816e07903b81840b203e01d80dc04001f), (9,0x7101800ad04c820407a029), (62,0x38810007f83e41dc099), (86,0x3e41ca0bc05c02c815a094), (100,0x2aa071010007103701a00a003d014808003e011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2086 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2086 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2086 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2086 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2086 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2086 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2086 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2086 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2086 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2086 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2086 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2086 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2086 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2086 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2086 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2086 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2086 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2086 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2086 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2086 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2086 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2086 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2086 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2086 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2086 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2086 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2086 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2086 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2086 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2086 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2086 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2086 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2086 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2086 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2086 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2086 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2086 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2086 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2086 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2086 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2086 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2086 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2086 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2086 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2086 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2086 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2086 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2086 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2086 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2086 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2086 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2086 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2086 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2086 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2086 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2086 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2086 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2086 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2086 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2086 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2086 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2086 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2086 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2086 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2086 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2086 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2086 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2086 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2086 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2086 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2086 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2086 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2086 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2086 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2086 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2086 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2086 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2086 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2086 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2086 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2086 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2086 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2086 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2086 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2086 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2086 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2086 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2086 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2086 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2086 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2086 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2086 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2086 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2086 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2086 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2086 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2086 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2086 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2086 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2086 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2086 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2086 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2086 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2086 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2086 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2086 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2086 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2086 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2086 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2086 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2086 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2086 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2086 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2086 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2086 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2086 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2086 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2086 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2086 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2086 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2086 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2086 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2086 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2086 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2086 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2086 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2086 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2086 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2086 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2086 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2086 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2086 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2086 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2086 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2086 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2086 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2086 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2086 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2086 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2086 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2086 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 32, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2086 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9056) : outRef i%2≠0 → outRef i/2<2086 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
  · by_cases he0_35 : i<2240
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
      · by_cases he17_26 : i<1664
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
              · by_cases he24_25 : i<1600
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
        · by_cases he26_30 : i<1920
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
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
            · by_cases he32_33 : i<2112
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
    · by_cases he35_53 : i<3392
      · by_cases he35_44 : i<2816
        · by_cases he35_39 : i<2496
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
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
              · by_cases he42_43 : i<2752
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
        · by_cases he44_48 : i<3072
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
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
      · by_cases he53_62 : i<3968
        · by_cases he53_57 : i<3648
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
              · by_cases he60_61 : i<3904
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
        · by_cases he62_66 : i<4224
          · by_cases he62_64 : i<4096
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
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
              · by_cases he69_70 : i<4480
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
  · by_cases he71_106 : i<6784
    · by_cases he71_88 : i<5632
      · by_cases he71_79 : i<5056
        · by_cases he71_75 : i<4800
          · by_cases he71_73 : i<4672
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
        · by_cases he79_83 : i<5312
          · by_cases he79_81 : i<5184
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
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases he83_85 : i<5440
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · by_cases he86_87 : i<5568
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
      · by_cases he88_97 : i<6208
        · by_cases he88_92 : i<5888
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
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
        · by_cases he97_101 : i<6464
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
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
    · by_cases he106_124 : i<7936
      · by_cases he106_115 : i<7360
        · by_cases he106_110 : i<7040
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
        · by_cases he115_119 : i<7616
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
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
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
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
      · by_cases he124_133 : i<8512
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
        · by_cases he133_137 : i<8768
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9056 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9056 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9056 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9056 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9056 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9056 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9056 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9056 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9056 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9056 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9056 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9056 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9056 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9056 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9056 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9056 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9056 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9056 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9056 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9056 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9056 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9056 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9056 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9056 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9056 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9056 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9056 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9056 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9056 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9056 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<9056 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<9056 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 38, newAt (2048+i.val)<9056 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2086) : newAt i<9056 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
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
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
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
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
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
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
