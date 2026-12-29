import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2ea8ba99e5e747249492625d906054149741d7c7799e2e77c9d1a72e14a677b9d6a7459cb51b30d3d1af46b51ac9d667449cb02c24169051413c1c64138a929cac52125a67429ca8b9f0cfcb972e5a729256495806e0504065831210083f70fc43f00c1c3040c0c2ad0a9c2a603a4185 else 0x1ee47ac1ead8701ebc7ae1ed07b21ea87ad9ed673413d850013f182b602d80760198050d6188a62242cb0b282c95ffd7fe5fd671f04ed8106028136600d8019eaa7a39e6678e9dfe76b9d7a7499cc4e224fd96ae4f9156c5994dc34c90dab5408db44c4d5fa36ed31a53627982dad193) else (if page < 3 then 0x9ee27949e1274e9cde741545151e685d5216869ae29fce7b79e0e74d9cd99c34ce1990664934d4d2134a4a0126f49f98de6bd917545d118062051796af117c45ee7dd9eda7619d3273566e67d49cf8de837519823370cce63599f8336ccda68d98d12cbcb412cb98772cf0b3b6845875 else 0x84fa25a802e1f1841df7b7de1ef88735e6787221c58419d58755a0f983e1d557785de37b91f6e7db5d3d7939eea7ba5e3c77e5de977a1d295db5a925db9a936a6db375dbd77f5e11788a0067f69ee9a5fa0027fe9fd67e09ee67af9e7e7859dca7649d3e7389fc961668f1a409ff67f4)) else (if page < 6 then (if page < 5 then 0x7819e059711e0496f9d746065818608181f60762935f397db5f222c95f757c95f617df5f657e15f2d7da5f7a27790e226892de26f945a27292ba1b357120e852914bc529d52b842247c81fa38a812a3f0818636690ae06d8dddf8c8cb5f857e3a3bc79ea3268c9602d85cdfe2882dffa else 0x94ee6a494f66e9930a4ca9a324c19336480911644c996a4499b6e64198fe6e68e7e60d8e9a60b9a4e2889a26235891623488ce635867e19e981a1a386726038696685980a09b825209397fe097825a62f8266098653992464b192998c1f067c165ce7c125cc972df039725e86984a5fe) else (if page < 7 then 0x96e97f46e05b7f6dedb6a6d99b526d39b3c6c61b066bf1af16b8dac96a85a616935a4168b9a1b68019ca63858835b4167a55ed44d50b93584a091c4460906b402cf2437b8cdd2ec0b4525f88fb1f0053d10502d105065a996aa5ae96ae5af96b25b096ca5b49ad66b79ae26f19bca52f else 0x346ccf9312cc4a3124c4830f0c3b30e8c3930d4c223020c073018bfa2fb0bde291ca462914a4428f0a3a28e4a3628cca1a2834a0027f89f827c89f027889e0274c9be216c85a21608572158853214882e208c8061fdc62518906231888621186461117845d217105b01674582152d74a))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x51d547451cd45651552e54b392cd4b2d2c74b0d2c24afd2be4af52bc4aed2ba4ae12b64ad529d4a6d28c487521c4869217484120f483920948211f847b51d043bd0ee43b10eb438d0e243850da43610c342810863e40f8f3e38f8a3e24f863d5cf48356cd5a3560d543538d4b3518d45 else 0x55e88f2400d44c51214463fd88e304508e11ff87f11fc031b0c543060c041cc06fc19803f40f206318fc63e98f463cd8ec63ad8ea63a58b362c18a362898a1628189e615d855615184e613584c612d84a6111842610583b60e959a56655975659594564158e5629588521147d51e9479) else (if page < 11 then 0x7941e447909e3f750dd3e74c5cdf7305ca77269d3567f9ac26d2db434701af94705af76bd50686b810676b75005604d8126aecf9f6b79abe2eb8bad68ed8972eb1a3968d497d60d097c685580f60399f767cc0d659accc7499d5e22c915702c8d1635358b19534c8f940288ed23cd004 else 0x98763cc98726e8986e6e58cea6dc8ce65eb9b666d78c1a5d997625d79b6a6cf9b2e1dc876e6a2876a6a0986269e84561149a2a1139a1a5e89a120d397565d4974e68799d2670721255988a23f9943e4fb863239392a20d68c2655c834230593fa4f792520ce924a48d8311e687959e53)) else (if page < 14 then (if page < 13 then 0x6d8d7475ba194a94315e092994cd6df9b76a0e6830a0be82da0b282ba0aa829a0a2827a09a825a08a821a08281ba06a819a062817a05a81000f1b8007d612a047c3668605d1f93564d72dc23d67d5664498fa60a740491c97ea0b9344890f3ad90255a7169b4f1a59e61b267a9bee3c9 else 0x6e1ce8f6d6a57b63a13405951aa83ca198b3da1ae5a0cd98c750a24e78c5e2174766829ad87d423288be66d988760916a4598d56950ed3da3fccff16959a5553192ee48d11083b44ed06c215dc23788df6d21a8f675d95f31a8a646ae1ab768cd9f067bd8c46cd9af46bcc0596199b5d) else (if page < 15 then 0x95da5787cb5f217cf5ba78d263487eadfad7eb1bb16f11dac9a99b7d9349cf409819c9020039d49f283d5474fd7545d65554ca29b82a209d4cfe59b852408992556365595b868ad55a5904a5d142aa45e8e822e0636c70c6a9e83692aa0d231aca606a0211d64fc03733201596eedcb8 else (if page < 16 then 0x11c44894f453c8119c4d3082c1e30da487608ac388226c1f07c75caa91d62c39389db082ae41f8b042387a92420908a5538ed24ec690a1bd95ce579955959e848e5f184882ef09e1a1f878df258c52476997246d893c3d88af5da7762de8e75e9d818aee2bf91ca47093adda17e62574 else 0x73320677d625277fbd171091a2ae522416955de1d6787e4a27459d1778a5c5f788269c787a506743dc2c99b9f773885e8939a08e42bb48931e146e121d156125e55552244eae068c34b0cbd2720e4cd5608b014855796a0597d6561308eb33afceb13ec4fcf09c426d0f315595a59698))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x1d05aa267419df65d04a08af048a8af831d73e99dc4a5996063158c648d910a6585a8e68d15de53212f061a19d842398a6629c656673d9db596151923f839a4b424fa551572e7a85cf75f9e4000d120e759361932a99a62043d54d0d9c9522371605916a3f342f61ac947e1597961e96 else 0x4994b1f5481bf89ad15d64e6600252c07261a9226465d4a794d11b3240a5aa68f38de0a0dcfa721c16186b59659418d06219011e06a342941e259781bdd9de1e21aae0a4d27b61249621a9815d2bd4fa8a0ec295020838e52e1aa563bc875028064c01c408110a4fa621bdb45a0f968b) else (if page < 20 then 0x63b965d0ca41dc44a09414cb4206552d6131d0d26a335ddbf89d8dde1ef8dda2b2176424011223360a7f29b1b7384c45a515ccbcf26a18644bad2ec6ca9107823a43d524259c823cfa908904f5139435f2260e770a2514b225437d258ccaa1250da80e848ab1298b1845a8e758a91162 else 0x76644ed13f934338f5ac7233c4be6b1a0a505154391a00c9c8d1571f114a00e65454337c703d54e753a03a54e925ee56bf41b0d8e5ac56ad806c42a02e933e66257bf030050c6aacac044e53a82bc13cc687843d32402dd0f086f644a425c2b757cd3264c7509487363a746e51acc74e)) else (if page < 23 then (if page < 22 then 0x76f1b114d3db13827a2558e499001cc92376fe629c6d1a4ef13c82394555fb65cc6030942867d1935daf9165643913955746fe67e8a81b5897bcea391712978a8892a9b596ba571d6bb946807e5af96b837195fb556a45b19fe5081f4953e44bc4280ebc1b42d0229e040974e8a511c5 else 0x5f5db349a2246f6201507948ceb404f06a31ae5dcd9b19aa38be61c2323639178b0dc805713b310fcb6431ce2df931c25d82a54a89b5043379543914ccd57224199da38c65f04cd04c42cd1fa138d20a26cac10e689d6b65ad064143e8a6635f4c6c3cfcf40338244d6e5167340ba27e) else (if page < 24 then 0x7cadba97419dda6fbdbf49581bf11fbdbf66fc1f186e214f45fa164c8c6974c5a4258e11d168e95b554607e01e6926a036722a1a02b30b1e403091d23d9a6465318e20aba1b59545cbd654a021292dcbb8490fe4759444a4c98ccb54582268ba4fae8eadf493b0888b078004438525ad else 0x752159c2cfa2ea65cdfb55d9d76649e4a9a82197d62a8d5121b4db615699b2556256706195a7b44d4079026c4d178dc9094caa3aa8a0caf92d3cf222519e6d8469eb96dd5d9657d5fd66e88ca793b5bb45d8c6522f55e9899ade0f776dc1a4418e4770649a92f509c94b719016fcdfbe))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x4c816503800ad029ad94f393c6fa2b6467a84843bd39d0e9b2a7c09f395071509f42180c9425e1335c4a7f10eaf0a1a4b505955412b78287526954292c256f45ac2222b3824d07ccb0d2d1089c45b659671ba0b42a2550e3f44fc06f79c4e1e8cc6e0de62472c241fb1d196081d94885 else 0x55d58e3639215e4db4dc425e1c5e515016157514ad7b4dc0b45661178135b316ad46971a50b3719d022979860c682f8dae4ca13ab657a3da68050ad154813f67b8e9108f5ff359d8b17a0d1f297d21e1b846cc6d1509d391115c2a39881fc1a88a982a5834339cc896025868e0e98dfd) else (if page < 28 then 0x911e0af99221126c6a1cf9951b3e9b2228a9956680910628499a66c73f6c6d02da544ea104d922a10a762ae041d5de97701a85ec895a202e3e8c70292d164a6aa8af61a7caf2425238042560dc1e9444d88de2211bf161d2bfca992b084ee5ace51e22a1d4608797d239214ab099df3e else 0x6f1dc026f69acf72022966a264986f5a280922a593593e41d0d8549d73b1f4d6faa2ad1a9e11849689ca6ac421d3ed607181990971e859f27d70c119be64666f7e54c7a9dc6d97da59f64b5c3e6fa4d836fadbe77d8dbe5719dc7771cda887d6e63388fdbe69b7a163923266d8aea448)) else (if page < 31 then (if page < 30 then 0x42b8bcba08db2e477e3e833189c51d992ed6cbdb3a67ea08d679200986e648b1059baa4cc02430ec4399753176a96464024e493e74e4d769000424056c9ccb7415fc77dbd7fa6f6dbb96f35fcd132408e7141470453df12857dbd8654dfd98a684d84d4006d7c39c047c55bd173f1ca8 else 0x64d4e087d4dbe846556b73f71c1470d9bd364658e54e5cdfa3715d88742a44f537e08032461e1505a1df7f9107b58e54094c1dcb47f9e40164599176455c6671a5f8939a995c5015f62504a51c376e57784b0af82f0e1f002cc10996d46ea6a2c77000c43266b9a8241914cba172da8c) else (if page < 32 then 0x3ae8e97329a0222a3174b099a3d0807d95b050936c806208a4da63d138fdac87165fb73819425944db2c69d57e50b8d95a658d96264c4baf47883c373a8e29640809a8b08d82471a0818ff65925f317965e7dcdc5e703f85f45fc5021645d6140e1e64dc13e7a940d50fb18f86d5d396 else (if page < 33 then 0x51894a98808ae241f6458554d55d378e4ad0a5832135e4175531407286e175864f532704004ea023594057355cc70982b131a40b8572d9466525b6e6db4d8d2c3866a42bc66d2a3d3cb1e088a733086e2157d6141bf40e5013db5919c9b7237fc62f1e4876b6828d7e35ed9ff797e227 else 0xa111936629589f627657149417495d3536e5d4936f1e9069958e0b365a994717cd545e99095b38a4545c176d3a92ed0bb94e0c25b368451c86ea42391cdc6a6f75f4359edc3b6fc9b356dad5d947391c96e80bbc2f424d056c21e08ff2224889a20656d907c8539460))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x8a980a8036078202656492a3913b4dd8e1f10a64736e8d6485b3d6dda1e4a4da1e468ba1e4ae86ab1b4896703db5ffa8794cbd65269e1570a1e40471c68799305e879415615c4b398bd10756ce0f128796aacb3d62fd67b5f64b3e6acc20f000467065507075b707141aed6de62f98c0 else 0x641a879a1e46f1a1e687951ce879a1e6879855e87910f823e13d5f3da1e68798109ab081109c773a4ab6654e382715d1565b0c78e5944a0c020517c133d3942b3547169e64e86890c9891597d1a1e68794edd29e3482879a1e5a1b6a428799384c9ba1e471d19fa879a1e44f7058e041) else (if page < 3 then 0xa1e6879a1e68796fd590365359046549a841f61b3d77cc4785a117822cc28792bd16c6a1e538e82c5957489a87955f2879a1e608ea1e6879a1e59495f2a879a1e6879a1e55c4a1e6879680e8794d35a875b168791c3945e5f55c23110e215a1e55976496879a1e64a02c79c1e7231c1d else 0xa1e6879a1e6879a1e68796566879a1e6879a1e6879a1e6879a1e68796212879a1e6879a1e6879a1e6879a1e6879a1e68795942879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e5337a1e687961b6879)) else (if page < 6 then (if page < 5 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e5300a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e62dea1e6879a1e6879a1e6879a1e6879a1e68794e6e87991d5329a1e409aa1e6879a1e4b1da1e57774c0e879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e4d87) else (if page < 7 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e5983a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879) else (if page < 11 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879)) else (if page < 14 then (if page < 13 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879) else (if page < 15 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else (if page < 16 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879) else (if page < 20 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879)) else (if page < 23 then (if page < 22 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879) else (if page < 24 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879) else (if page < 28 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879)) else (if page < 31 then (if page < 30 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879) else (if page < 32 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else (if page < 33 then 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879 else 0xa1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879a1e6879))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xbb03d80ec0377603f01d806e6e12f9b84666c07601f00e006e032013005a6c0b601f00e006e032013005adc0ee03700bdb81dc06e027b703b80fc06fdc07e03700bc101880a40230406202d008cbc25b2f094cbc2332f088fe02f015803e5a1299684765a119968447580ec05e02bd602d015802f580ec05a02bd602f01680afb01780b40572908eca423329088e901480940139c06e02f013e701b80a404f9c05e029013de029013801f701780a404f8404201d00cc7c2237c07e01f007df01f807c02f1d08cc742236c07601f00ddb00f806c0176c03e01d00df601f00e806e32111ae01f00c805f700f806402ff00c805c00f7807c02200fbc02200f003de011007802e680b403a00d9a02d00880366807402200db403a011006da01d006802e6804401a00bb402200d005c9014804401324032011004d201900880272011004801648044012007,0xa480a1909ea09d409be095a08f608c708980869083b080d07df07c907b3079d0787075a0744072e0718070206d406a60678064a061d060705f105db05ad057f0551052304f604c9049b048504570429041303fd03cf03a1037303460330030202d502a9027c024f022201f401c60198016b013e011000e300b50087005a002e0000) else (0x710308144023c40a2049008e10288124023c40c2051024f10288134023840a204d008f1028813c023840a204f008d102781240234409e04d008d3c2834f088d380dc05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076f027812c08fb40ba04d022dd028813408bb409a04b022dd026812c08b3c09a04b005eb02781340976c09e04d025e9024811401364092045004d10248114013a40a2049022d9028812408b44092047022d1421f8a0650228017140ca055022e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c00418208102080c70410204101fe0810407e031c102080fc0738204101f80f7f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80de7612f9d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a,0xb970b690b3b0b0d0adf0ab10a830a550a2709f909cb09b5099f093b08d708730845081707e907bb078d075f0731070306d506a70679064b061d05ef05d905aa057b054c051d04ee04bf04a90493047d04670451043b0425040f03f9039503660337030802d902aa027c024e022001f201c401960168013a010c00de00c800640000)) else (if page < 3 then (0xbc8506f212dbc84a6f2119bc8446ee117f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067b88586e2141b884a6e2119b88447881b40d2051fe06f02780bff81bc0ce04ffe06f035813ff81c40de02fe206f03380bf881bc0d602ffa07103680b7681ac09a02dfa06d03580b7881b40d604dfa07103681afc81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029f20710348197c81a40ce029e206903380a6c214fb08506c211db08466c2111c205f02c8146be14baf845ff81840be01fc205f027807ff81840be04ffa06102e80770817409a01dfa06102e8137e81840ba055fa05d02d8077081740b601dfa06102e816f081740b604df20590248067c81840b2019c20590248067c81840b2049f205902b8067081640ae019f206102c815f081640ae049,0x9d009ba09a4098e09780962094c091e08f008c20894086608380822080c07f607e007ca079c076e0740071206e406b60688065a062c05fe05d005a205740546051804ea04bc048e04600432041c040603f003da03c403960380036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x30414209d04cf0830414209fc1050827c123820a104f82777c17e09f04bef827c12e08f9f04d825c11fba09d04d82376c17609f04ded827c13608bdb05d8274137b609f04e826f5c16e09f04bdb827c12e087b704c825c10fae09f04c825edc13e09904bcf826412e087d10488234113620910478226c412208f046e7827c12208faf04f824411f9e091047821f3c12208f045e6827412208dad04e824411b5a091046822f24152099044e48264122089a904c824411332091044821e040f2061020c081e40e20618103e81840830207d0388186040fa079030c081f40f20718103f81840830207f0388106040fe079020c081fc0fa041bf85e6fe161bf8507f81ec0ee05fbe85e6fa171be8586fa14fbe8506fa13bbe84befa129be847efa11dbe8466fa111bd857fe81ec0b603bfa07b035816ff81f40f605bbc85c6f2161,0x9fa09cb099c096d093e090f08e008b108820853082407f507c6079707680739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f030002d102a202730244022e0218020201d401be01a80192017c01660150013a0124010e00f800e200cc00b60088005a002c00160000))) else (if page < 6 then (if page < 5 then (0x1b20c90628227441920c5044ec83441920c5c90638314113b20c906383173c1920c7043f2831410a045d5062821408bca0d506281175419a0c5022ea832418a04580030417c0bc05c02c01410106082840830106082c4083820b10508106020c10588286020c105c8107041720a1020e082e416204180830417a041c105e82c40830106082fc083820bf05081070417e0b1020e082fc17a041ff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13ffe0c105f82ef0417e0bb04fe082fc1760b7fa05f02f01760b2055026af81780bb05902a813403af605f02e016e0b2053025af81700b7059029812c036f605f02e016e0b205300dbd817c0b805b829812c036f705b825c06f6e0b3053825e020f106082c7c41820b1048f883041620a9c105882a4123e20c105882b7041620ad048e082c415a0a9f106082c415f820b10578247041620af054f782bc15608fef05782ac14f5e0ab053823fbc1620af047f582bc15a0abaf05682ac117ce0af054829edc15e0a9053f08304142091e10608284133820a104c8247841820a104ee0828413a091,0xcd90caa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40a7d0a4d0a1d09ee09be098e095f0930090008d108a108720843081407e507b607870758072906fa06cb069c064605f0059a054404ee04980469043a040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1fe0fb07582effc1f60eb06dff83f41f60bbff07e83ec1d7fe0f706b82dffc1ee0e705bff83dc1ce0d7f907b835c16ffe0f907b82dfc41de0d1058ff83bc19e0afff07883bc15ffe0f1077833fc41de0e7057ff83c41de0e7fd07883b419be20ed0758337f41e20ed075fc83a41920a9f907883a4193e20e907382a7c41d20e7064c041c20df06cff837c19e09fff070837c1affa0dd0668277f41c20dd04ef0837419a09ddd06d833413bfa0dd06d8337e41b20c904cf08364192099f90708364193c20d906a8267641ae0c904cfc83641ae0c9e106c835c133f20e106c835f841b20d7064f883841a2091f10688324123c20d10648247c41c20d1064f8834419a091e10688334123e20e10688337c41a20cf048f0834419e091ee06f034019e0ca063013b781a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04ef1076834419bda0cd06282377419a0c5046f6837419a0c5d1066831411bda0d10668317741a20cd062e6832c18a08ddd066832c18bb60cf065822fac1b60cd065f083641a20c9,0xc5d0c2e0bff0bd00ba10b720b430b140ae50ab60a870a580a2909fa09cb099c096d093e090f08e008b108820853082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0xe283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d702bea8157440a39a04dc9024df80fef407b72039b3019d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c68036240130a0058083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083fc1c20c18083fc1e20c18083fc1f20c18083fc1fa0c1ff07b83bc1bffe0fb077837ffc1f60f706fc041fe0f7077c041fe0fb077ff83ec1b60bb,0x6d406be06a80692067d06680653063e0629061405ff05ea05d505c005ab05960581056c05570542052d0518050304ee04d904c404af049a04850470045b04460431041c040703f203dd03c803b3039e03890374035f034a03350320030b02f602e102cc029c026c023c020c01dc01ac017c014c011c00ed00be008f005f002f0000) else (0x6702b813c04e017007b3815009e02700a003df80ce04e01f009c01cf806702700f004e00e78033813807002700738019c09c03001380399c0cc04e013809801cfe06402700fc04800e7e032013807c0240073e019009c03c01200399c0c804e013809001cce05d027009c03a00e6702b813804e01700733015c09c02600b8039900ae04e012005c01cce056027009c02c00e6702a013804e01400733813804e0118073e019c09803c01380319c0980398138031e00ce04c01c009c018e006702600c004e00c67033013004e0260063f819009803f0120031f80c804c01f0090018e006402600c004800c67032013004e02400633817409802700e80319c0b604c013806c018ce057026009c02e00c6402b81300480170063f015809803e00b00319c0ac04c0138058018c8056026009002c00c6702a013004e01400632015009802400a00319c098027008c0319c09e04c013803c018f006701c009c013e0067018009c013e00660180098013ce0660138098013fc06401f0090013e00640180090013ce0640138090013ce0560138058013ce0540138050013ce04e0138038013ce04c0138030013fc06702400f804e0087c03381200780270043381200730270043c019c0900380138021c00ce048018009c010ce066024009c04c00867032012004e02400433815c09002700b80219c0ac0480138058010ce054024009c02800867024009c02300867027812004e00f00433813809002700700219c090027004c0219e0c5060813c08a041,0x1163111a10d11088103f0ff60fad0f640f1b0ed20e890e400df70dae0d650d1c0cd30c8a0c4e0c050bc90b800b370aee0aa50a5c0a1309ca0981093808ef08a6085d081407cb0782073906fd06b40678063c060005c40588054c051004d40498045c042003d7038e0352030902c00277022e01e5019c0153011700ce008500490000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3801900b6030012006d9c0c805b0138090036cc06402d809804801b6702e816c04e01d00db301740b602600e806df00ae03c01cc05df80ce05701f009c02ef806702b80f004e01778033815c07002700bb8019c0ae030013805df80cc05701f009802ef806602b80f004c01770033015c06002600bb381980ae027013005dfc0c805701f809002efc06402b80f80480177c032015c07802400bb2015c07302400bb801900ae030012005d9c0c8057013809002ecc06402b80980480176702e815c04e01d00bb201740ae02400e805d900b6057012006c02efc06702b00f804e0167c033815807802700b3c019c0ac0380138059f80cc05601f009802cce06602b009c04c0167f032015807e02400b3f01900ac03e01200599c0c8056013809002ccc06402b00980480166702e815804e01d00b33816c0ac02700d8059900ae056012005c02cfc06702a00f804e0147c033815007802700a3c019c0a80380138051c00ce054018009c028ce06602a009c04c0147f032015007e02400a3f01900a803e0120051c00c80540180090028ce06402a009c0480146702e815004e01d00a33815c0a802700b8051f80ac05401f0058028f806701e009c023f006701c009c023e0067018009c023e00660180098023ce0660138098023e00640180090023ce0560138058023ce0540138050023fc06702780f804e00f7c033813c078027007bc019c09e038013803dfc0cc04f01f809801ece066027809c04c00f7f032013c07e024007b3819009e027012003d980c804f013009001e,0x11be1175112c10e3109a105110150fcc0f830f3a0ef10ea80e5f0e160dcd0d840d3b0cf20cb60c6d0c240bdb0b920b490b000ab70a6e0a2509dc0993094a090108b8086f082607dd0794074b070206b90670062705de0595054c050304ba0471042803ec03b00374033802fc02c00284024801ff01b6016d012400db009200490000) else (0x3a80e7900af2025ea033e4067d80dc067680a404b54032015c805400bd00c80576013b804ea0139600f005ec01e00bd8034017e00d005c7013801e3805c00f7007801e2803400b14012005b003fe03e019c07c03c013bf019c07c039813bf01e00ce03e01c009df00f006701e00e004efc07003380f80600277c038019c078030013b8019c073030013bc01c00ce038018009dfc0e006601f80c004ce006601cc0c004cfc06703300f804e0267c03381980780270133381980730270133c019c0cc0380138099c00ce066018009c04cfe07003200fc0600247c03801900780300123801900730300123f019c0c803e0138091f00ce06401e009c048ce06401cc09c048f006703200e004e0247003381900600270123f81980c803f0130091f80cc06401f0098048f806603200f004c0247003301900600260123381980c80270130091f80ce05d01f009c03af806702e80f004e01d78033817407002700eb8019c0ba0300138075f80cc05d01f009803ace06602e809c04c01d7e032017407c02400eb381900ba0270120075980c805d013009003af806702d80f004e01b7e033016c07c02600db801980b6030013006d9c0cc05b0138098036,0xdca0db60da30d900d7c0d690d490d290d080ce90cca0cb80ca60c940c730c540c350c170bf60bd50bb60b950b740b630b1a0ade0a950a4c0a0309ba097e093508ec08b00867081e07e207990750070706be0682063905f005b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 11 then (0x26c11e08bcb046822eac11a08b9b046822e9c11e08797047821f1c112087c505282171412a085c50468217141120858b043fd03a8157c81d40cbf40f2075f6073d604b015fb03781af681ac057ec0da06bde06d035ef033809fb81bc0cfa40ce027ee069033e502280976819408ba40ca045da069032f3011eb033eb032fb02d806ef816c037ec0be05bbe05b025dd02d806fd81740b77c0ba05bee05700bf702b811ef815c02fdc0be057ba055022d902a8116d8156b81568806402a01300900450027d02080f6080f403b0407a02d8203d01df901c8067c81040730407201982039014f901c80df901b8066080e406fd402bd404b28057d00afa025,0x7e207c0079e077c075a0738071606f406d206b0068e066c06570636061505f405e005bf059e057d055c053b051a04f904d804b70496047504540433041f040b03f703d603b50394037303520331031002ef02ce02ad028c026b024a0236022201cb01aa0189016801470126010500e400c300a200820061004d0039002600130000) else (0x7d83ac197de0eb055f783ac197f60ef075f683ac197de0ed075f7839c14fee0ef073f4839c14fd20e7063fb83a41cfde0e9073f2831414bea0e5062f6839418bd20e5062f5839fac1cbce0e5fb06d826f7c1b609bfb06f836f741b609bfb06e836f741b60cbdf06e836fdc1ae097df06b825fdc1be0d7d906b825fdc1b20d7d906b831f7c1b20d7d50628257d41aa0c5dd06a8317641aa0c5db06bed83575c1abc80d4066032018a084fd06082f70417a09dc105e82b70417a0bbf906082e704172099c105c82a7041720b7f504afa8297d417b7a095bd052fa82e6f4173ea0b3b304ade82ceec16e0b39d04c8256ac13608bcb047822eac11e08b,0x7d707b507930771074f072d070b06e906c706a506830661063f061d05fb05d905b705a2058d057805560534051204f004ce04ac048a046804460424040203e003be039c037a03580336031402ff02ea02d5028c026a02480226020401e201c0019e017c01670152013d0128011300fe00e900d400bf00aa00880066004400220000))) else (if page < 14 then (if page < 13 then (0xed60f803c71419c040e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce046dbd5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b4c57f9d44c398449b9804998b44338b04318643f78603f5fd879ffa0f377a1a9d54043021000c0049d61000405a808c0440030011b80c104e82681331c02280f004001d00d00162007102680bc0400110070032000e106082f81780b004cf303581900c70434001f20e506c03141710007c83d81ca0c505c4e80f403e01e00ec05401afc076839c1980acee05f02c015e0a60477f03c01de0ea073033b8a0e5066f141ca0c9ce04f024011e08a0434780bc05b01f00ec04001f00b71419a0c9f406082ec16e0a404a71415809e04280b003d1e02f00f804001f00d005ac008003081780b80500104b80dc03e01800bc054026bf01fc0f407603881b80c203ebf02000fe07a03b017807d7004001c40d806802800c3841bc0dc06c0340183c50268127f41ea0d5fd07c83d7ac1960ab,0xbb40b8f0b6c0b490b260b100afa0ae40ace0aa90a840a6c0a540a3c0a240a0c09f409dc09c409ac0994097c0964094c0934091c090408ec08d408bc08a5088e08770838081307d50799074206de0687064b060105b70560052404db0492046f044c0403039f037c033302e90292023b01e40180012900d200890066004400220000) else (0x6403041720890430212c008003081780b80490228083b5840418207c03c7101820bfe006701a80cc064030013bab1c0c0e206f03200bef808003e81d00d805c01e75638181a80cc064fc07203781a80cc06402700b8045d58e06071037819009f2e03700f806002f011f5638183900f207103501a7761abfab1c0c1c807f037819009f700b0054829011e087e006f83681ac0ce04f7503681980cb0456d02e813c09b0456b03381900c70437f03e01ee0e606b7e03ec1de0dfe406a03301900b405602a00880257d03a00f007003201200523207401e00e006402400a4341fb83400a10c87ea0ca0257ec3cd063011bcc1d182f807de70e9417803ce906f60b801c74437905900cb781a782c0061a90ca4148024d3864a0a401249822d83780bd2588b20de02f6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a80146502ff05000832417d828004130092e0ee03765e31a82e80757f0b54128014be81280149d44c107a01d3811bb41c0060db46af06b03500ac054d60687067013ad415fc13801cb5057f04c0063961c0c1c8064e2c6ed0720193811b641b405adb46b106a01536c1abc1a8054d606870660133ab1d041e0070eac72d07501aba01c5c1d406aaa808a0420028009a20cba0c802476907e03e00f8078,0xecf0e860e220de30dc00d6a0d1e0cc70c880c190bcd0b830b2a0b120ab90a700a2709eb09af0973093709080899084207eb07b907870756072506f406c306920661063005ff05cd059b05690537050504d304a20471043f040d03dc03b803860354030802d602a402720240020e01dc01aa01780146011400e200b00071003f0000)) else (if page < 15 then (0x8003fc1f40ee06f02fa000ff07d03d81bc0bede05f028013e0960475f028013e09a04b023b7817c0a004f826811d900a804c0240112084f807803a41c80c80547c03a41cc0e406402a3801a20ce0660320121e00e00688330190090f006883381980c80486602b013808d04502133015809c0480234109b00c104e82641110007e83e81d80dced610007d03d81dc0de03f4001f20e806a8314171c506482163007502c0080032008e283c01c00d50480146aa007c02200f00247007601f00e8064019d58e0607d036819805bd00e077804001e40e807103380de000fa07403580ec06002d0125e0100079038819c0b0037be02000fa07302e00f38a0b701bfe83841bc0dc0680304141ae0c705c0280132094d805c028013209604a74037681c40de064017fe83e81e20dc0668306000c105f02c013a099aa802f00f803c009c4059f1417603bbc02000fa07903b01a0071900a804c022410c084ff07883841bc0dc0668283801980c805d01800750007e83d01e20dc056c001c20de06a834018bc5066032015c0a801700a2000f1077039418a0b08003c41dc0ec06802a7c41d00b705782a4149c5032813680079038810407601f008f4037681a80cc064e046b1ff077039c1bc0da05f02e816fc80cc064031412b69813801ce283e01980c804c01e0031c507e03801980c803e0182000f807083701a80d00640280131820bd050813aaa002800c0049c03d00ed54042802800da00c805802a01400980488230109a00c50580280122085,0x115c111210c8107f10360fed0fa40f5b0f120ec90e800e370dee0da50d690d2c0cd30c890c660c1c0bd20b930b490afd0ae50a8e0a2b09d4098a0967091108c8087f083307ea07a00761074b072806d10688063205e9059f055504fe04b4046a042103fe03a70368035002ed02b1028c023501de016d013e010c00eb00b900490000) else (if page < 16 then (0x8f017807c02000f805801d1e02f00f804001f00d003ae008003881b80d80680185c010007103701a00a00308f00f804001f00d005801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900b005230038010006402c01400447007802000e806802800c8e017007802000e80680291002800c00400110060023b419a0c5058028012208ed0062828012208e042c001ee0f1076039c1610007d83841b60d80504001f20f607a0324171b00c105b827c132088dc05e028013a09a04a7803bc1d40e606702ba000e106f03701a00a08c016004001900b0023701780a004e8250119fc0ef075039819c0aefe07803bc1d40e60574001fa0f40760370179f40ee07603ac1940aa8003e41ec0e806c02e2f808003e81e80d805cfa06f03701b60ca04d7f83e81ec0ee06f02fa000ff07d03d81dc0be8003f41f40f407602f2f407e03d81a80b403af806c83581a80c804c7c03801b20d606a0323801b20d606a03201314a035016809c04b0054a00d003001480980117804001e40ec06802c7e03741b40d406602737817c09f04d025811ddc0be05802bc1540a68003c41dc0ec07402c2000f107703b01d00d0f107703b01d00d00587f037c1b40d6067027a5806c01800b405400c8003841b80d80680283601700a004c8258111a00b0050024411c088d0058028012208e04658028012208e0460223401600a00488230111c20de06e03601a00a08003841bc0d80680282000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8d805c028013209404470028413c09c04c0242000ff07b03b81bc0be,0x132812d1127a122311cc1175111e10c7107010190fc20f6b0f140ebd0e660e100dc70d7d0d330ce90ca00c570c0e0bc40b7a0b310ae80a9f0a550a0c09c20978092f08e6089c0852080807bf0776072d06e30699064f060605bd0574052a04e00497044e040403ba0371032802df0296024d020401ba0170012600dc0093004a0000) else (0x36018a0b8050026410b0007883b819a0ad048f702f815e0aa054823a000ff07e83d019a0bbdc066830413a09a048de00fa07903081240531802c010403a0190044001c20db06783341417603f01dc0cc05601b4580ac03600f005c00daa0b60540104073f80fb07502e8137be09e04e026c115fc0f7073035816d6c0ae054029c10dcc0ae054029c10dd40ae05602ac115c80ac0540294109b40ba04e026c115fc0fc07d83a81b5b409e04e026c115f80fb0750368175ac0b604c025c10da809c04c0254109f80f807a83901a9be09804b823e000fe07a037017808203e01e00e0060020d006403141820a004c025c12208e0464001e40ec07403081780b005001c0082e810007a02080f8076030010006802b6004001840bc04f024808003318034812408a03801000640294003f818408203c01b80c00232c02080b405402400e80463004901c008003201600a5e010007903b01c40ca038bc02000f207402b80e002f7804001e40e805f02b80e23006102b80dc04001900a58010006102e015c0a00208c00dc04001900a004400f2e03700f806002f013002e3805c01e008003a014005df00fa07a03a01c40c202d8e01f40c202000e80500195e03f017c0b4056027007a3005801c006402c01400443809c02e008003c014006bc02000f207603a01600717e04001fc0f407603700faf808003e81e80e806c01e5f010007d03d01d00b803c9701b807c030017809801d6004001840bc0580280082c008003081780b805801058010006102e01600a00209401a007003001480980492c03600f006002d01500925006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2fc08003f81d80dc05e01f5f810007f03d01b80bc03e,0x144a140113b7136e132412db1291124711fd11b31169112d10f110b51079103d10010fc50f890f4d0f110ed50e990e5d0e210de50db60d2c0caf0c320bb50b510aed0a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x9401a00920300148098023da8d5e07203501980c9ac40b405602a6b103f81840be054e046af030817c0a804f8f01840b603e01d808003e00eff07083701b00d00504780fe06101f008003e01a0077e83841bc0d806802823803c0100074034014008802f57071410bac41ae05a02a63605b02b806c02ed120ce02768906601335703300997e015802cbf00a80146ae067013b6d83800c1b6c1b405acb80ba01d63405b00db1a02b805da18190048d620d606a01580a97e81580a801600a343833819804e0266b0067033009c04c8c016005201f00c8058023c08d5e05a02b0153811abc1ae05a02a5f010007d03d01e40b803cbc01e40ec074038816006f1802c00dc04001d00c805a3803c01000740340190066b006702b809c02ef007483901900c105cde010007903b015408a03880030417c0b005001038417809d04d0250119c50668217880c1020c001e20ee06803341820ada080ec06002d0100074017c506082dc1640af053025af808003e81b00c205501e4001c20de0680324182099fa079030812408a01d00cfc03800f006a03301900c12c01e00c005a02a0088016f008003c81d80e804901c440092030010004401c00cbc81d80bc05802b811802d7d03a01700b00550220052fc07f03e81d80bc04101dc001e20e50678314161c407f83c41820b8056e6032016c0a801b00a35418a0bc05002741350007e83e81aa0c505dec02f416e0a004f8267401600a004d8244117a00c1054826412208c,0x110810b1106510330ff40fa80f440efb0e970e4e0dea0dc50d930d540d2f0d0a0ce50cc00c9b0c760c510c2c0c070be20bbd0b980b590b1a0adb0a9c0a450a0609c70970091908c2086b082c07e3078c074206f906d606b3065c060505ae0557050004ab045503fe03a7035002f902a2024b020101b7016e012500db009200490000) else (0x2f808003e81d00d603b016de010007d03c815c06e019bc02000fe07903a01a006fb00c805c02a014009904a0240109fc0fc07d83a81bfb60be05e02ec1640aa01d5c010007103701b00920450184001820be05c02c013a091c680f605f02e016409601b58010006102f0160092020008c4009e04901800bc040019008c001c20c105e02e01600af04feb1030817c0a804faa81c401800bc05a01f00e8067a01bb40fe06f03200bf5883c00e12e03881ac07c03b01800bc04dac40d40660324001fc0fc07883a01a00ce06602c015c0acd6207f02f815003fd5cd63ac4047ac4027d58e0617c04001f40e206602e00efab1c0c0fa071036819af807d03d01d00d806101e63405702a006e027c6c5d105702a006e027afc09000863406082c405c02cd620e00305540148044014009b802000e206e0338124060011d5e0e003f817c0a804faa8110028012406002d010007c023c08d5e07f030817c0a9d58e0617004001f40e206e0320124060011eac70303f81c40de064aa80190088028013d00dda07d036819805bab838a04c02470235785801c008003e81680a802000e805eaa044009e04d0180080032011aa804d008803400d6004001fc0c20570280080033d00dda023e7c6edaa8049008802801355009e01100780123806102680f004001d00a0033d81760b805b829813e036ed46af03501980c9f80ce03e01a80cc0640274001840bc05802800e004001900b0052aa044009e04d02280c005202000880123005802480e004001900a0047ab1c0caa812e037019007c03001780b401c004aa802f008803c00910027812406002000c804401dda8d5e023e046af009f0235781cfb51c0efc08003f81cc09e03e,0x1382132b12d4127d120d11d1117b111710c0106710030f9f0f3b0efc0e960e4a0e250dc10d8f0d040cc50cad0c950c7d0c0a0bbe0b670b280adc0ab70a780a530a1409b0096408f108a5081807cc078d0741070f0682061c05dd05790554053c04fd04be045a040403c5036f02f20272020e0174013500d100ac00870062004a0000)) else (if page < 20 then (0x3c019c07003501980c804ebe01fc0fa07403881ac0792c01e00bc05a024008802e2002f016808002200b0047100fa07903880bc05a029e284d80ec04101d80dc02d7003f81c40d806802080be20050016808002200e0045e00f20740388184092038be02000fa074030816c077000710370124052026008dc00fa071034014008202dbe02000fa06c02a8077e41e20b00548290111fe0dc06d832817609fd5e0e003f817c0a801fe006703200e2051008f0235781840be05400fc600c205501b807c0337803e81e40ec058020c600b004100e806402d2803400dc05e02d014df010007d03d015403b1802c00dc03e01d00cc700b804100e8068033cfc1fc0fc03f01f32416e09f04e8266e9027812001e0085d204c0240030010ba409e04e007803974813809800e0062d383f019007c02455507e02b80f802eaaa0fe05701f805dcfc1f80f003e01c2aa83f815007e0147101fe0fd0608247880f1070830415fc00d505b018006dfe0fd0728334183c40800304123c0c047550220084028013c08a03001000440116106702000fe06702f014009e03e0074001f40e807103580f8076030017803a800f006002000e80680280110070032000fe05c02080dc06002000e80680290007d03d01d00c205c02c0140078020bc04a010007903b01a00600290045e02500b704001e40ca03701800a6000f2074028812408a02000c805388124070029012008002200cb002000fa06102b808003a017b002000fa06102f016004001d8f017807c03b010007c03a00ee2038010007103000c005e01f8003e81840bc05000e80640190007d03a016c07602000e80525c06e01b80c005e02900f803be81e40e206e0280124060019b802000e206e0280124082029fa07403881840bc04d01e0082000e106f036019a0c50505e010007d03c819c06e029,0x14f614a0144913f2139b134412ed1296123f11e81191113b10e4109a105110080fbc0f730f270edd0e930e490dff0db50d6b0d210ce20ca60c670c280be90baa0b6b0b2c0aed0aae0a6f0a3209f509b9097d094d093508b5083707ba073e06c1064405d3056204f20490042c03c803640300029d023a01d60174011000ae00570000) else (0xe806082a41480910446b109701ec0ee06e03200f806002f0076b10a703380dc06402f01500a004f024803b5881fc0de064017dc4100079034016008203e01800827c12208f032db82000f206501e00dc06403001480525c03e01d80c005e02d013003b58071410a065d706482e016e0a004c825357071400b3a05d01bc0d603e01e00ec0651802c012408201d00c804758858010006102a013c09204501000778a10007c83c01aa0b80544001c20c105f02e013a040ce04001b80c205e027812408a030010004401d0006082f81700ad04f8247b81cc0de06b034019e0ca064013a6c0b6037819c07c03801b80cb641920c5058028012208e9601b007803001680a40197004001c40ca05002280c2e008003881b80ca04501858010006102f015408a020b002000c20550280114041dc0d0067832818c0c104701071a02d815c04101fe3405b02b8150027e046af0b002000c2058028011404001ffe05b02b813c04101fe3605b02b80fe04101fc001820be05c02b41400918801c4092030010006402200eaa814102f015c09203e010007c032004d5e0fe03881bc0c802fd5e0fe03881bc0c804ffc07c83841980c9060826408355025c06e01f00bc05a02900f80133819009e02400bc02200feac70307303900cc064e046af2aa07100c203001780a403e019eac7032aa071010007d038817005a029eac7030b802000fa0710370140092030e046af0b002000c205e0280134040019eac7030b803900fa07903881b80a0030eac7030bc03900fe07903881a80c8058aa81100420140092030010007402200ee205f023808003e818404a02000ed5409400e0060029013009002200a8002080ec07002f016809004000c88013c092030014808003e011e806ed0e201f40e202f01680a7c81c40c205e02480800320088003c81c40920300148080033fe0f107583781a00c10508106f811c04001f40b603b0100076000fa06c02a80ec04001f00ef102fa06801800a40400190044a00e204901c00a4048011b001fc0fa06102781340412c03600c005a02400e80465003701780b4052019008cb00d804d01e00b4052011,0x185c18131793170616c71656162715aa1546151414be1499143513de135e130712b0121911c2115210ee109810410fea0f930f3c0ee50e820e430e040d840d3b0cef0c980c340bb40b680b1c0ab90a4609f009a4092408a4082407a4072406a4062405b3054004d0046c040603a4034102de027a021701b3015c010500ae00570000))) else (if page < 23 then (if page < 22 then (0xf807803901900b805802a4148088e283f81aa0ae03881bf5787141fc0cc06401c40de02fcba1c507f03540e206fd8060828013209604a4001820bb05c02c014009f8003e41e80f106c02e0153c507f03381980c803f013ae80270130021008c001f40f406501d80c005e02dd806403041500a004c8250120084ff07083781aa0c10506b1039c001fa0f907b036017197025c0ba05702b00dc03e018003a3007903080800320160045c010007903881b80a0030014fe833414009d04a0247fc1fa0c105b8280081c80d406603141820a90530290123fc0fb075037c1750007d030817809e02d00e80640230006102f012407001900a00475c1920b8050027c1320888003c41dc0ec06483141617c04001f40ca05c02280f3e41e20ec06803241820b0bc02000fa079034015c0717c04001f40e807103580f0057ab838a0d5e204001820a0ed60ec06e03040f8078d6065d0e28330191ac42c00fc07c03801980c804c02000a80500278082000f1072834018a0b0c680c105f80d805d0007083781b80c906282826c0b603b00f806e02600b6ae0e283975416c0ae02080ffe817c0bb0550268075be0b6057010407ffe0fd07a03701820bbd625540a703380dc05e02a014009e04d00700131b17e416c0ae02080fee816c0ae02080ff1b02d815c04101f807f1b02d815c04101f80eef008003e81e40d005801c7883b81ca0d006282c2000c205e02680f003a019008ff03ec1de0da05d7030bf05f02f00e403f81f40f207203201780a804101f00880257e0bc02000fe07903a019c0bc03e01c4b00a204d02280f006002d014c400e205001480800320110074700b802000e80680191802c00e004001900a001f5881e40b405900cf101fe0e10608283c01c00c005a02a010006402c011002e4030413e0910478130083fe0fd06082f81700b005065c05d02b815802b,0x154814d8148e142813dc1393133c12e5128e124f11ec117c1133111b10d1105e10070fa30f5a0f110ea10e650df50d920d3c0ce50c8e0c380be10b7d0b580b280adc0a9d09f609ac096d091608bf089a085e081507d9079006f606aa066e062205d6057f053604d3049703c9034b02e70283023901e201a3016600eb0095003f0000) else (0x1c507c83c41d80e4068033c160041e060f00387102000ff07e83781affa0f107703a01a00b0d6207903501a4093ac428207d03c81840b404101bff83f41e20dc06682ef5885801f008003081780b405001071409a005aa81c40bc04b023008003c818406002d0100064023f40f20710360124060019008f883941700b005482235887101fe0fd070f0303901a80cc064e406282b01500a5cb05d02701379702740ba03980f807801f00efc83c41aa0c506082e0153da0b105702ac115c401f807eaa011403a011006801bab1c0c38a17004001fc0e206802680c22004902080b403a0110074e817403e01e00ec04601a8e015408a03b010007c03bd00c105b82bc1520a48003fc1f40ee06f02de2208003c81c409202000c8023dc1ae0c10500264129ec0be05b829812c036d6065d0e283962006102480c00320110077101f40be05e023c1171c02e010404001d00a0033b51abc0de06402780befc034016009f04882380820398c01600aa038010006402dac41f006102d01640a9e40c205e02c014008203e01e00c004197c38a0cc06475638181bc0c804f017f56381853819c06e03201780a004f015809c01dc0c2f00fc07c03c00e404900cf141aa0c1056028013a090a001e40c204101f00f0060020d806082dc13e09904a6b108083040fc0709600f005e02d015004400b7401820a004a02200f206102ce3405b027808203fc680ae04f010407f740120010aaa0e00540180051740130018ba009e00f5d004e0072e8169c045748b52022ba45a704f008803d0007c83c41d00d806802e01617609f04d8218109c507e033019009c02080f6fc04a015009804801e40e203001370835418209f,0x134912d812b31269122011e1117b113210bf109c0ff50f930f4a0f0b0ecc0e900e610dfb0da50d690d460cfa0c7a0c230bcc0b750b2c0ae20a7e0a3509ec09ba0963091908c20876081007b9076d06f106bf067305d90573051c04b8046f043003d90373033402f502d00291026c0247022201fd01d80199013500f900a2002f0000)) else (if page < 24 then (0x1ee0e006a02f814009f04b023b7817c0a004f8258112084ad048823410d8a0a904882281133e09104782133c13e08f0427f83e41dc0e406f03501820becf048823c1095f8aaa012cf057823c1095e09104782134019a0b0054828012208e8a04302135885f810007f03701900bc05401f00df2f8304083ac438a17c08003c41c20d406802800fe07d03c81dc0c805401e7141ec0be05c02dc1640a6bc01f40f207102c0124083ac42fc08003f81f40dc06402f015007dfa0f9068832418a0c18f01840bc04101f007c02c00ed6217e06a02000fe07903701900bc05401f4001fe0f607703581a80bebc02000f206502c0114071600a003801800800320140088038011b00a003001680a802200e0060022000ff07d03e01bc0d605f02dbe41e20e406a033018a0a90520247e41e20e906a033018a0848003e41e80f106482678811e030816c03e019bc02000f2074030815c06e019bf45d105602a004b0007d03a01840b603e01d808003e016e0067027013006002700575783800d40660320183fc1f20c102778038019c0c8048014409d9c0c804c0138052011004f141f40be05e02ec15409a8003f41f20eb06e02f3141780ba050027813a094042e5d0e283381980c80277f83e41e20c105d8280123c506703301900980270063141820ba05702b4122085e006f83641a80c804c65c31a04b01740ae05601b008203c0126f02f814009f04d021e200500248104052020008803b2e02cc08203f017d800fa06102f016008201dbc01f40f2076030816006f2801b80bc0520240088023b01820b005682a81490007103701a009a03801800a404c024e506282f01600ad0557703041600af055027c11dac438807d03c01800417d05b82000f207402c00f006e0320100064029a007003001480900400110070030011550220050018008002e0110040013e81e40c205e027813405a020fd07c83d81d00c1,0x15c1155e150814d9149d146e143f13dc13ad13881359132a12d412b21232120d113f10e8109110110fc80f640ed70e800e290dad0d3e0cda0c6a0c140bca0b800b1c0add0a600a0a09be098f093908e3088c084207df0793073d06e60690064705c7057e051a04db0484042d03d6038d031002c702710225018d0111009e003c0000) else (0xb804f8274132091043e703301900ba02700eb5783800f205a02c8067b01760b005782b4149abc1fc06102f815009fb80ad0500274128091be01f40f206c02e0106f807d03c81b00b6041d5e0fc03881b40cc02d8c018409202900e8067f41c20de0648304123f40c105d82dc1540418e01840b603b00e8066f007d03c81840ae037e200bc05a01f00e80479f83f81f007e03c66032017406501d73f07c03c00f0070d505d013009003afc056027008203daaa0fe06401f8091abc1c0073030756381955025812803881a80cc03c01c00b4053d58e0655409701c40c803e01d80c005e00e00255408802100a004901800bc04001d00880125c07f02780f806002f015003b0417609d04c82301170007903b01840bc050010006402dc401f80bff41f20f607882a7880ff070830413fc40bc04601000790340184040019b082000fa07a030808003a01aba009e04c024004397026c0ba05b02b815003e01c005b7019a0bc050027c13a08be284001f00e106a034019a0a004e82635418a0bc0500274119dac1f20c105f02c014007cd006282c014009f04882235885f82f80f004001fc0fa06601f00ef5418a0b80548280132091e4066032018a0b80500264110084d6216007c02000c205e028008003bf20f607a03c41b00b8de06b828013e09c04702281097803f81f40f206102b8106000fa074036013404001d00a0046e804001820be05c02c003c01cd006783141600a00488233ec1be0d606a6c02e014009904a02341159209104502273c19a0b00568280122084aaa0fc05401f0051f80f907803040820300106783241600ad05002441097401820a100e0062e8030414201e00e5d0060828403c018aaa0e0057018005dac0aaa0fe06701f809d5e09f04782135019e0c105f027c12c091,0x1470142713de1392134912fd12b4126a122011d4118a114110f810ae1064101a0fdb0f9f0f600f240ee80ea90e770ddd0d430cb60c520c090b990b760b3a0afd0a8c0a2809e90976092008a20859080007aa072a06d4066405f105a8054504ee047e041803c20393033d030e02b80279022301cd018e014f011000d1008500560000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x1d00d5e17e03f81f40c806102a00f805fac438a17c03f81f40e206a033015807900071037018409204101f00f0052020bc046016e08003c816006e0250100066000b804101f00f006001d00d0067b81ce0de06b834019e0cc063013bc81c40dc06102f01400920300105540e205840a0030017808003e0119404600a204902280c005202000cd802801240820300168074032011f807083781b60d00668320182098be047010007d036013404001d0067d03d01e40c205c0280124078020d6216004001f40c205e0280124041f40f2049022810407c03000e8066aa04400a004901780a40400110026890e2833819807d0388184060020aa8110042014009202f0168080023e007d038814009204101680a4011d80e005a01f00e806402c0110046e02800f806002f016808002200b8003c81a00c205e0280080032008ae03f81e40e203e01b80bc05200eee06f02f81600af050027c109c506e83341600a805002601236003c81c40c205b02c01400414104001e40b004901800a40110007f83f41dc0e406f02f816f55038812e09400bc0520110036b10a081f40f206102a81040715008003c81240600290100066c208003c816009203001480235016e0af050027c11c08701b6b10a081f40f205c02c0104071ac42000ff07703901bc0bb05bc001fe0fd07703901bc0d405f5c01e00710370184092041014f102680f005a02901000440110007902480c005202401000668206802c00c005202000c8023e81e40e202d01480300117804001f40f20490148066f008003c81d80e806100cc700fa0610100074034014b801e40e206e02801040530007e83e41de0e40648307c419e0c105f02bc154084ff07d836c1780a004e82523806102680b404001d00cde010007f03c81840aa0379601f40d603001780b40492803c819c06002f0148093781760b7050027c11c084de06782ec16e0a004f8212c00790308178092041008dd006a83141820bb04f80722005002080a40320110064001fc0e106a831414009e9401c409203001680a4033c400f80740320110070022aa071006002f01680a40237c04001fc0fa06502280eee007903881b00c2029008c600c204901b807c032014,0x192118a1182117a4172616b6164615d7156414f31484141413a3133412c1125211df116c10f91089101b0fac0f3c0ecc0e690e050da10d3d0cd90c730c0d0baa0b460ae30a7d0a1709b3094f08ed088a082607d1077a072306cc0675061e05c80572051b04c4046d041603c0036a031302ba0263020c01b5015e010500ae00570000) else (0x7c02d813004101cf8038019c0cc048014409da1c1e00e006703300a204e8003041760b8058027c13374013c09c04c02000b804101f00f0076030cbc0ba057027808203f00fdd004f026006e017e4066032018a0bc05c02c8148084fa067033017c0bc04d013809803a01b55408e016c08a03c0100074032014008801be81820bb05902bc15403ae705f02e016e0b204b00db9418a0bc05802b4119b80cf06282c015a0a004e8244109ac438817104001f40f207101800a7880e0060828413c09c04c7101820a9048f6a35783c00e1ac438817103e81e40e2064e205e023207d03c81900c201f00c8047819740aaa1c403e81e40c203e00f80640237403880c105081e40e206102d814003355010006102a81400780370100074032011ba0554088030414207102800b4022008e283e817c0bb05782681170007e83e81c00da06282f0132095e506282f01700b204a65c05d02d815c0a804c020008203e01e00c003fdaccb80fd07d810407e02fb801e40e206e0308124061ac038a0e5067013bb01ca0bc05d02c015c0adcba1c507281571b03c41820b101700a2e9027013009000a80432e871419c04e002eb10bc03841b20d404c82000fe06802a6af0b003f810006102c014009e0450105d008c027013003801000580119a09f04e82472f02e815804101ed0010006102080f807803000cf6a3a09abf041760a004f827412c08ec105802bc1540a604f823ba81c20de06a03401980cb064028013008ae284001f00e106a034019a0c104e8262e804001820af054827c0396a0aaa0900090043681980be05d02c01580a004f827012208e043c782200c104e82640bc03e018008003e0110077141ec0f407203041760b805b82bc1580940426b103f81f40f206102a013c09203e01c0082000e2058028010407c03000c804401c008aa8110042014009e04501800b4040019008f02357955038811c08c018407802900e8067811abcaa81c408c018406002d0148074033b809e03e01e00ec06002f016808003a00bfa07a03c81840bc0500268114078020bc046010007903a012408a02000c8052aa0140078038018007c03a0190088012aa071022207102800c005201f00c8046e807c03b01800b405402000e80680190006102f013408a04101f00b4052020,0x1a0719cb1975191c18c5183817df17a0173016b3162615d0157a153114c1144e13f713c71395133c12be123111b1112410a4104d0fdc0f930ef90ea00e490e0a0db40d820d360cea0cab0c2b0bab0b450b160ad70a730a4e09f809a20918089a08410802076b06d3063b05ae05240497040a037d02f4027801fa017a00fa007d0000)) else (if page < 28 then (0xf1077839015fc80d606a032018a0bc050027c13a094e106f835019fbe0dd06a025fa0840418207e03901c3880ff06f83501700a604df883bc1c80cfeae072ff07883bc1c9fe0df06a027ffc1de0e4067fe83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea0730392e904b013809003601340780300168092e81550388098010007c03a011f406e01f00f007603001780b404c01ae200cfb41cff5885800f207103081600a8050010007f58871010007d03c807c03a019d621c404001f40f202000f8074033abc38811f07002000fa079036018004001f00cf02357871010007d03c818407c02000f806402200eeac7030be02000fa07a03c81c40cc041ed60e506a032018a0c104c02040c2041aa816102c014009203001780b4040019008f603041600ad0520232000ff07d03b81a80cf05f7101820a1048f101fe0c1057808e5c03e01800bc04601f008c001fe0fa070835c17c0b7be02000fa07a03c8134079ac438807b03801980c9ac42c008003f81840bc05a0280080033c404001e40e807102c00a4040019008f02357858010007f030814009a02000cdfa2e8830416202c0147101820af054df806082c4058028d80608274132096b8038019c0c804001c40dc06802080462004f02680c005a020008803b8810007f83f41f40ee0668276000ff07e839819a0bb04ee342aa07102220ac03880f005e02000f80478181f40f606603200eee807100c202100cf02357955038812f03080f005201d00cf5635887102f00f803e81e40e206401c00c005e01f00cf5635887101f008003e81d00e206401f00c005e00ecbc63605d02b813c04101fff83f41e80ec06082efc81c40c205b02c014007602000e8053401600a004b824410f1002800c005a02000e8044011820ad0548106020f907803040820300107b03a81c80be05b82a412c036ba009e04e026010004101f00e006e0300100023fc1a80c1050027c13408e,0x161015e115641535150614ba14631434141c13ed13be138f13601331130212e012be123e11d8115c1146112e10ae10480fd50f3b0e940e140d940d070cbe0c670c370bfa0ba30b4c0af50aa90a2909ab092b08df08af0870083407b6075206ee0697060a05be057f04ff044b03a4034b03020286023d01d901aa015300f000560000) else (0xd006282c014009b04c025c12208e0427141be0d406082bc14009f04e026c1320910427f83501820be050027c13a08e04265d0e283501980c804201a80cd0007c83d81b00d4068833018a0b80427f83e01c20de06d83601ac0c105f02d814197438a0d5060827c0c1fe0fa07c03841bc0d606082f816dbc0d405f028013e0990470213841be0c104ffa03901a80cc06403141780b80597e83e81e80f10730314183ac42f808003f81f40f40790308158079e20e5068033818a0b005744005e029010006402200e0066803041760b7058028012208701b7141f80f806a02f01700b2042c001e20e406803041600af04f823bc41c80be05b82c015e08e0424001f20f107083781920a0e283e01c00ce03f81e00c004f0180080032011e204001c00c104f0270131ac42e008003c81c40dc06402800c005b7401bc0d806082f816e01e00c6b107f01c40de064d005001c00c005a0290100074022008bf45d109403e01820b105781c40d403801b80a404c024e2030415e091e2030415a091bf01c406080b00518d0aa81c408003c418203e008eaf24d10d41c00de06e03600a9fe0e405f02c015e0aa04765e0e283fc1f20d5060828013e09c04c824407c0380180073880ff07e83c6000ff07883a01a00cd0586f035017c0bb050027c11c0848003f41e80df06c8350179c20d6060827412808c8003c41dc0d406803141820a90424001f80e106f03681a80d00660327f41f20e106f8350183dc0e406f03501a00cf066823809da80cf05f028013e09904277039017c0b705802bc11c084ba00ff06f835003ddc0e405f02ec1600af0470213b81c80c105f02bc15a08e0427141dc0cd05f02dc1600af0477703901820be05782a411c084e4067830417c0af05482139019e0be05d82c015e084e4067830417c0af0568213e41c20de06683041220608003fc1c80de06082bc15208ee106e835819bc20dd06b0277c41c80be05782a411c084f907883a81d3c20d805f02dc13e099ba05b02cffc1c20df06a7141e20e106e03601a80d00507f83bc1c80af,0x177c16ff166715f7159115131489143d13cd136a133b12cb127511f5119f113b10cb10670ff60f930f3c0ea40e4d0dcd0d670d280cac0bf80bc80b980b590af30a8d0a370976094608ef088c083507ec077b070a06c1065105fb0598055904f60493042f03cc0376032002ca0274021001e101b2015c012d00e400c20093002f0000))) else (if page < 31 then (if page < 30 then (0xc6c5d10e2030405c028ba01c4060825003c01ced46af2e815575887101820a90386362e8830416202e0167101fe0cd06082bc15b7c03e81e80f206101e0076e8030416e09404400780317e03880e106082b014209e04c00a4023c4078830415a02ee826af0e2030415a070d621c404081e40e3ac438817c04001f40e006903301840abc40788304123ac438817c0bc01f40f206102a6f03741b20d406782f814009f048f141fc0fc06d03041760b704d7e03e01c80d4066032018a0bc05c02cb0812407003000c805002200ec8054026012e0890426a83041740ac04f826c130041017f9030810407c03c018008003a0190046a83041780ba05b02b01500a004f826011c08a043810405e01a00665e06a82e816c0ae05602a013003e01e006803000ce2830416e0a904f824410faa0c104f82600c0041f9078839c1aa0c5060fe83d01e20dc06082b7e41e00d506082a0082030d506082b013e06002080c7e41aa0c10548104061aa0c105602a013e09c04c018008382041010db00f807003701900c005a0290130058011820bc05d82c815409f0430210075ae0c505c0280132085c504e824411a086d506282f01700a004e82641239e0c5058028012208fd5e0e006703301900ba05b02b81580a8032018009a048022ef035017c0a004f827411c084d006783201820a004e826012208e0458213c41c80d4062830414009d0488238109b40c90608274132091d6212e037019007c03001780b405200ee004f018009e02f00780135019e0c105b828013e084bf20e006a03041760a004f823810804101b6ae0e285c010007103701ac0a004101800a7f81f20f106a03141820b6050026412208efe07e83c41ca0c506082c013e099ff06a030414009f04c8238109ac038a0ce066032009dc80d4068033c18a0b00500264123fe0e106e03501a00c105065e2e884b81820ae05502a013406e01f00c005a00ecba1c506703200e206f017eaf09701c80dc06401f00c005e02d014808801c004e406a034018a0b0050026412208ef807283801a80c8062830416c0a004e8264122084e406a034018a0b0050027412208efc07c03b81c80d4062830417c0bc05c02d81600af04a0238109c20b805b028013c09904a022010d8a0b0050024411c085,0x19d019841938190618c7187b183117da1781170116c41678163915b91589152314b3144f13d21370132712b7123b116310bc1065101c0fd30f8a0f340ede0e950e250e030d790d090cc00c840c210bd80b170ab40a2a09ad096408e4088e083807ab071e0694062405c10575050504af040803af0308029801f4018400b900490000) else (0x71415e09102765c05d027813808002080f807003201800a8041c507f03e017c0b805b82c81600af053023bb817c0bb05b82c015e08e04265c09d02e813c09c01f00f006402acb80ba04f010407f2c03781ac07803001680935019e0c105b827c122084e506a033c18a0c105f02f01700b6050027c130084f4077039018a0c105f02f01700b0057825011c084e283941c20d40678330160091047013b8a0ce06603200aa04ef907803a01b00c102080c2000e206e026811408203e01e00e006002d01480835899702000ff07703901bc09e02080fc03f9a0c5058028013e0910470222f816c0b005782a815008e0437c83c41dc0d00648304161ac428207d03c818408203b01bf883841980c80628304123ac41f007d030810407c03b01c00c005402000efe83c41ca0e006a033018a0c104e71409c0318003f41ca0e006a033018a0bc04e7403041520a404c8247301900c1026012008202c0146b104001fc0fa07903701900c205402080f80798d815c0ac05401040637e018204101880bfe01c00d406403141820990488216000c105f02b41320918003c41dc0e1066830415bdc0de068033c1600ad050024411c04eee067832418a0b0050024411c04eee06f034019e0c505802a4140091047013a000fd07883901a80cc06283041600af0548212000f107203841a80cd062830415e0a90427403241600af05582a411fa20cba1c508003f41e20ee06682f016008003c81840bc03801065d0e2835419c04ebf00c104801040630007f83f01f00e405f02e816c0b0057823ae8830415c041018f141fe0fd06f0304177ac40c205f02a007ffc1f40f6078837817dbc0be05b828013e09a04ceed35787101820a003e81e40e00640308168040019e2030414007000f0073880ff060828013e09dc6c5d10e204a02300c105882000f206601600ac04c02401100800320160025d00e2027813003001680a4044020008801788179060df025808003e81e80e203c01800b403a011dda1c40788304152060e806ed2aa071025c12c01800bc05a011e046af0b802000e2066032014006002f01680880140060024400a003001780b4040011005eb103c81c40d4069d625d02aac7807c02f010007c026011be02000fa079038818407802d00edf80e20304050010d621c408083c0182060,0x1a471a17197d18f2188f181c17dd17861730168c15e8156a152014ca14261399133612d3127d121711c1112710b7109410230fda0f770edd0e910e520de20d980d410cc40c540bca0b320aa70a51098309440905087a083b07f107b207690713066c062205d804e30456043303a8035c02dc021b01b70178015300fc008b004c0000)) else (if page < 32 then (0x38a16007e03e01980c8060824410006102f01400416007e03e01980c804001840bc05002400834385801f00cc04001840bc0500100077e41e20c105f02f0140091cba0cc06402000fa079030813c08a02000e80675419c0cc06283041760ac04f8260122045020e3609403e01c00d5066032016c0ac05402000bc04502080f806c0300100022000ff07e03e01e20e406f03581980be05b02c0159fe0f106082ec1700a0048d550e2835419c04ed601c5066032000babcc680fc07a03901b00c506082ec15c0ac054028013c094040017808a04101f00f007403080030417c0bc0548280123c507f83841aa0c1048eb10bc05c01f80f8078039010006a02801140700308003f41e80f007203701980bc0564001f40f206c02e010407c03001065d0e28330190065ee07202f81760b0057827c109b80c10568274128091d6208003e81e40c20540278124052020c105f02801020318003fc1fa0ee06f02f8177c507f03c01980c803f01c38a0f007003301900700307141f80f9078033c182041aa812808c00dc060029013008003200ae283fc1fa0f1067833009dc507f83f41c204ee283fc1fa0f0070833c09dc508003841bc0d406783301600a0048813ae8027813805b00de5e05d02b013c09c04c02000b804101f00c0059740138098040017008203e01800800198a0bc05d02c015c0ad042e3405b02a013c09c04c024010004101f00e0060020e2820409d740aa80e106082840a003c01c00c00320110027e83e41c20de0680282e804001fe0fd07703901a80c100f65c0e284001fe0fd07703501820ae05600ae000fd07883b81c80c906283041230007e83c41dc0c9062830415b0007c83941ae0c5060c001fe0f807883b81c80e106f03641a80d00640304142041dda1c507e03e01c00cc0640204083bb41fc0fc0700204083c508003f81fa0f907203501980c105f82dc1600a0042eed07f03e01c0081020dd008003f41e20cd05000b402200d8003fc1f00f107203841bc0cd06403141820b00540106000ff07883901c20c80628304130091c6855408003fc1e20e1060804401e0048003fc1e20ec0680314161c5067033019009903f8138091ac416c07f03c81900bc05402080f006e0300107141f20ce066032013204ee283381980c802700176c1820a004e8250119ac4ba00d4060828413207f02281040700300027142f0170094033819007903881b409c02d014804001bc507703381920be05802bc15008e04001e40e204eed60ef072032418207c03c7c83c01d80e80648304082030,0x1cf61c511bc61b461af01a5619bf18ca182517cf17901751162815d1158714e0146f13ff13c0135d131412941258120111aa115310fc107c10250fe80f910f060ec70e2d0dad0d570cb00c8d0bf30baa0b370aaa0a3909d5098b08cc0859080d075b070f069c05ea056c04ec049504310397034002f602ad0213016100bc00630000) else (if page < 33 then (0xcb80df06a030417809d01d00db1b17e41820bb053025806d0007e837c1b20d405e028013b40040010407c03c01800800337e018204101600a35787101820b0bc02000f206803081540717804001e40e605801c70235783800be05400fc001fe0ee072037817c0bb05bd54022805c0140098e010403e01d00c80440177402000ff07203781a80c105f02e81600af047007b801800bc0520240100044018008003c001fe0ee06b82f81700b705900daaa04b80dc06701f00c005e02d00700138a0fa05f02f01760b204d7583841b20cf06082c41560850270106000ee07303841bc0d006783281900a00277f03301900ba02080fc05f1002280c00400110070017ab1c0c2220ce03201780a004f01f00c005e00eb500e0048018009e02f0078012fc87141e20d106682fc15c04ee284001fe0fd070030417c0bb04f0270075f40df05f02f01760b204f02700750007883b81d80e406a03141600910425d006d032418209d014804401374019e0c506082ec14009f0470073811abcaa808003c81840bc054028013404001d00c8013e81820bc05d82dc13403af905c813bf417a04eed60f6077030417c0bb03f01f3b583d81bc0c105f02ec0fc07c8003e81d00c205b02800ec04001fbf01c40bc04a012008003c81c4052019aa81c40bc046010007e03c81c80c205a02a014006002000f0074032011c681c406080b80517e0aa81c406081b807003001780a004802000e8064023abc3880e004001f40f207403881980c00560100074033ac438808003e81e40e206e02800c2000fa07903881940c205c01e00bc023c408c82000fa07903080e004001d00a7030be02000fa071033015407601de204b005e02d01200740237481820a10480078030010be02000fa079030816c077c409483040ee02f010007c0231801b807c0320110040016aa04400e2061018008003e0190088028009da438810107f83040f8078c681c409782b8158030016808003a019008f6b08083040fc07ce061c409403040fa07203881a80600290107101e20e006082400c0010b8038019c0cc04001c40d806801800475887101f80f807781c405e02c008f0235781f40c205d02b5d00e203fc1fa0f6060829003d7403880ff060827403dac438817807001e40ec055dc06682f017609d04a022e000fd07d035417809d,0x1a701a0a19b1194d18e918aa1878182117d7178b172716e8169115ea156f14fe147e142713aa131f12c9127211d81172110c108110110f930f2d0eba0e060db00d8e0d6c0d060ca00c300bb00ac80a8909d5092108ae083107b3074006e90690063905d5057e04f10498040b03cc033f02e8026a01f701ab014500f900a0004a0000) else (0xed66b10e285c02300fe07c83381980c104001fc0f007103081380980410180074033c507e83e419c0cc060827c13204ee203381980c102701338a0f9067033018207103481380999c0cc06081c40d20510270132000ff07d03e01ce0de06b02fbab1c0ccb814108003fc1bc0c104001f40f207103581980b004101800b7381980c906082000fe079038815009c04c0228107ab1ac4bf014106081fc0f207102481075897402820fd070837c1a00c906082f014008003c810407c03c01d80c35897e02e00fe064830410007102801380837402380fd070837c1b00d406803041780a0040010407c03c01d80c3801920c105d02dc13e07f02701040236009403c01c00ce06602000fe06102f013809804101f00f006002901000640234006703241820b704f818409c04c02080f8079ac42c008003f81840ac05402801340338207f027010407fa80c105f02ec16e0af054826410804101b7141820b7050027c13208ee2830417c0bb05b82bc13e08501d00dbf81c00df06a833b041760b2056827c10c08401d7883841820be05e02e015e0a0d405f02f01760b7057828013e08e04200e806d8d038a0c802700fc05c0108003c81d80e206e0308160092030cb80cf062830407402e00f007358071419c0c8060825009c03a00f00735885c01e00e407003501900c5060826010006e0320124082030d621c50b882000e206102801240400190045d0067030416c098027010407c02600fe362e8046019c0b6057026012004e01c008003e00fe283e81820bb05b826b8a10007f83ec1f00f1072035017c0b805b82c015f0007e83e41e20ee06802c2000f107203841a80c506082bc152084ff06a030414009f04e823810974038a0d406082ec13e09d0476700f7901be0d4062830414009d04c8213041780a004e826411e084ed473f07801c3b587141dc0d406082f017609d03f01f3b818a0c105d82bc15a03ac6c5d107703141820bb01d00b80598d8ba20ff072030417608401d00b8059e20e406a03141820ad04e8244110084ba01c506d83041780bb04e80e803c01cba01c506f03041780bb04e8078039fa0f9075036018a0c105c76b0e283501820be05d82700fc07c01d7142000fd07283801a80bc04e4001fe0fd07883901920c506082b6000fd07083781a80cc062830417809d8003f41c20d4068030417809d8003f41b80d1066831414009dd406082f81780bb04f827413409104200eafd174418204101600a37c1a80c9062830413a099cb80f60608258074036,0x1c941b851b141aca1a5919f6199218aa18061786169e1611153614b913b9132112a1126511db1184110610ca106710040f6d0f140ea40e3e0dbe0cf00c630be30b3c0af20a4d09f60978091508af089a082a07d407a2072206cc065905d9055c04dc046904130393032f02be024001dc017800ee00a2004c0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2172 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10308 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000100000000000000000000010000004200000000005002000000000000000181020002000050020001000022000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10309 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10309 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10309 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10309 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10309 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10309 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10309 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10309 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10309 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10309 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10309 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10309 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10309 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10309 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10309 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10309 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10309 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10309 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10309 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10309 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10309 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10309 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10309 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10309 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10309 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10309 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10309 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10309 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10309 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10309 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10309 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10309 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10309 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 60, refAt (2112+i.val)<10309 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2172) : refAt i<10309 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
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
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10309, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2172) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10309, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2172
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71903edc240c0fb70bb703edc19bc0fb710d703edc3afc0fb70f5303edc0df40fb708c903edc19940fb7066103edc19740fb7065903edc3c240fb7022b03edc087c0fb7022903edc08940fb7039303edc11940fb708dd03edc237c0fb7001d03edc00140fb7105703edc1ffc0fb709f903edc007c0e1102c3825d80b0e0c1e02c3818c80b0e118e02c3838c80b0e120602c385db80b0e0cde02c3815c80b0e024a02c382a480b0e015a02c3887980b0e0cf602c3886b80b0e208202c3816181f6e0fb6083f85e2820fe04c6083f8115820fe043e083f82ce820fe0e82083f81c9820fe08ca083f8195820fe003a0bd68307c0d7c0c1f05490307c069c0c1f01650307c43cc0c1f067b0307c231c0c1f07190307c240c0c1f0bb70307c19bc0c1f10d70307c41040c1f0ebf0307c3edc0c1f0f530307c23240c1f06650307c19840c1f065d0307c12dc0c1f0d870307c30440c1f10f10307c438c0c1f103f0307c183c107f0d7d041fc3dfc08c907db825d81f6e058607db819681f6e0a9207db809981f6e208207db887981f6e06fe07db846481f6e0cca07db833081f6e0cba07db832c81f6e063207db816c81f6e178a07db858481f6e0b3a07db81a881f6e04fa07db83c281f6e13e60c0c80e3c4104038f10f300e3c3d4c038f067b00e3c1444038f051300e3c10bc038f03d300e3c3e3c038f02c300e3c0b6c038f01c703edc3d9c0fb7031903edc08a40fb70af303edc166c13c905498879815260cf605498463815260e320549848181526176e054983378152621ae05498820815261d7e054987db815261ea6054988558152620f2054980528152607a605498288815261f1e0549816181526085e0549816d81526038e054987b3815260632054981148152615e6054982cd82792057310f3015cc19ec057308c7015cc1c6405730903015cc12ec05730bb7015cc19bc057310d7015cc3afc05730fb7015cc3d4c057310ab015cc101c057302b902a4c41e40a9300a502a4c0f4c0a93050b02a4c3e3c0a9310db024040ae6107e02b9823280ae6080e02b983ed80ae6096e02b9887980ae61ea602b9833d80ae606fa02b9846380ae6119202b9833280ae60cc202b9832e80ae60cb202b9878480ae6215602b9805780ae6016202b9815c8152604560549811481526044a054981c98152611ba0549846f815260a22054982798152613f6054984a081526143a05498405815260aa20549801e815260a9208a384ae8228e0e1208a3802782c82057301a7015cc20fc05730465015cc12ec05730407015cc1f6c057304b7015cc0c6405731041015cc43cc0573037f015cc0ae4114703930451c07ec114708a3052bc1d7414af02d9052bc0abc14af0bf7052bc295c161108a388798228e0cf608a384638228e0e3208a384818228e176e08a383378228e21ae08a387db8228e06fe08a381be8228e1ed208a3824d8228e11f208a3805d8228e14f208a385f28228e17b608a382408228e048a0c32815cc04cc057308c7015cc1c6405730903015cc12ec05730bb7015cc19bc057310f3015cc19ec05730ebf015cc3edc057302b90451c3da41147049b0451c3e3c11470ba70451c23e41147010b04b640ae6034e02b9809980ae6097602b9820380ae60fb602b9825b80ae6063202b9846380ae60e3202b9848180ae6176e02b9833780ae6208202b9887980ae60cf602b9875f80ae61f6e02b981bf80ae606fa02b9846480ae60cca02b9833080ae60cba02b9832c80ae60eba02b9813580ae6057208a381a88228e04f608a385ec8228e1cee08a384f98228e149a08a3825e8228e06e208a386058228e11f208a384488228e15ea08d4815cc12ec05730407015cc1f6c057304b7015cc0b64057310f3015cc0df40573037f015cc09ac05730621015cc069c0573019b015cc02a40573083f015cc0c640573067b015cc231c05730719015cc240c05730bb7015cc19bc057310d7015cc410405730ebf015cc3edc057308c9015cc199405730661015cc1974057310ab015cc2b2c05730f5d015cc2c2405730369015cc0dac05730f83015cc329405730357015cc0b0c057302b90451c228c1a5b095b0696c0f4c1a5b08f90696c23341a5b033f0696c200c1a5b05310696c41dc1a5b000503e8420fe0976083f8203820fe0fb6083f825b820fe0632083f8820820fe21e6083f81bf820fe1192083f8332820fe0cc2083f832e820fe0cb2083f87bf820fe0492083f810f820fe0726083f860f820fe107e0d2d8099834b613e60d2d81a8834b601f60d2d855d834b61cba0d2d8467834b60eba0c02841fc101c107f035f041fc43cc107f067b041fc231c107f0719041fc240c107f0bb7041fc19bc107f10d7041fc4104107f0ebf041fc3edc107f0f53041fc2324107f0665041fc1984107f065d041fc1964107f10ab041fc41e4107f083f0696c30241a5b03d30696c12041a5b0af50696c437c1f1d09f38463827ce0e3209f38481827ce097609f385db827ce0cde09f38820827ce21e609f3833d827ce1d7e09f387db827ce06fe09f381be827ce149a09f3847c827ce102a09f38309827ce06ae09f381ad827ce023e09f38560827ce097a09f3816e842520fb7035f03edc43cc0fb7067b03edc231c0fb7071903edc240c0fb704bb03edc2edc0fb7066f03edc435c0fb7104103edc3afc0fb70fb703edc3d4c0fb7037d03edc23240fb7066503edc19840fb7065d03edc19640fb710ab03edc0db40fb710f103edc361c0fb70c1103edc40fc0fb710f503edc0f4c0fb70d2d03edc02bc0fb7013303edc05940fb701a703edc43dc0fb7060f03edc11940fb70f7f03edc34840fb7039303edc35f40fb708dd03edc29340fb708f9086e4183e0c06060f80aa8183e13e6060f83fc8183e06d2060f807c8183e0f76060f84678183e06ea060f83ed8183e06e2060e887bc43cc21ef0fb7087bc19ec21ef08c7087bc1c6421ef0903087bc12ec21ef0bb7087bc19bc21ef10d7087bc3d4c21ef10ab087bc34b421ef0165087bc02a421ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x38001820fe0726083f87bf820fe055e083f87ae820fe1612083f87c1820fe194a083f81ab820fe04fe083f84ad820fe132a083f884d80fca000708c70001c1c64000709030001c2edc0007066f0001c0494000707db0001c43cc0007037d0001c19ec00070ebf0001c3edc000705490001c04cc00070a4f0001c02b4000700a90001c029c000710d70001c3d4c000708c90001c1994000706610001c1974000706590001c3c240007002b0001c0c94000707570001c007400070003041fc4074107f0465041fc1204107f0ab9072d400ae024a002b8478800ae20ae002b83ff800ae003e002b8011800ae0e12002b8015823ea0fb7054903edc02b40fb700a703edc43cc0fb7067b03edc231c0fb7) (ReplayFast.packedGroup 2 0x384638000e0e32000384818000e0976000385db8000e0cde0003815c8000e024a000382a48000e0266000388208000e21e60003833d8000e1d7e000387db8000e06fe000381be8000e0c42000383ae8000e04d6000383078000e06320003816c8000e0586000381e98000e0fb6))))
def a0 : List (Nat × Nat) := [(1,0x6703301920c103c018409c04c), (21,0x1ac4aa811e08801fc0c205402280f806002000f806402200e), (227,0x3e419c0cc0608138098039), (348,0x670330182078030813809801e), (676,0x5001f20ce066030409c04c), (1005,0x3e41e20ce066030416205e027013003e019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cf87db80b3e1ea602cf81bf80b3e118e02cf838c80b3e120602cf885580b3e05b202cf833780b3e059e02db886b8029205b30e05016cc16e411e502cf80d380b3e033602cf80bf80b3e059e02d9800180b66057e02d9825e80b660ac602d980aa80b661cda02d981ae80b6621e602d9833d80b660a2a02d987db80b66118e02d9838c80b66120602d9885580b660cde02d983cf80b6621ae02d982d980b660b9a02d982eb80b660baa02d9854a80b660f3602d9870180b66185e02d9812a80b6604b202d9825b80b661ade02d984fe80b661e16097a8167c000c059f02bf0167c12f4059f05630167c0554059f035d0167c43cc059f067b0167c1454059f0ebf0167c3edc059f0f530167c231c059f07190167c240c059f10ab0167c16c4059f05b50167c0d54059f02cf016cc172405b3066f016cc36a405b310d7016cc1eac05b300a5016cc380c05b3017f016cc066c05b301a7016cc12dc05b30a95016cc27f419f902bf846480afe0cca02bf833080afe0cba02bf832c80afe02aa02bf873680afe162602bf82d180afe21e602bf833d80afe000602bf828a80afe1d7e02bf87db80afe1ea602bf81bf80afe06fa02bf846380afe0e3202bf848180afe215602bf881f80afe1f8e02bf818b80afe0cde02bf864680afe21ae02bf884580afe014a02bf858880afe015602bf80bf80afe057e02d983cd80b6621c202d981ad80b661bd202d986fc80b660b8e02d983a080b66210202d9819480b66134602d980b680b66005202d98459823a2057f08c7015fc1c64057f0903015fc3f1c057f066f015fc40fc057f067b015fc1454057f0fb7015fc0adc057f02c1015fc38d4057f0f69015fc126c057f036f015fc2334057f016b044c4055602aa02bf825e80afe0e8a02bf847780afe056e0de880aac43cc02ab037d00aac0dfc02ab0155015fc126c057f00bb015fc3da4057f067b015fc000c057f0515015fc3afc057f0fb7015fc3d4c057f08c9015fc1994057f0661015fc1974057f08c7015fc1c64057f0903015fc12e4057f0df1015fc42ac057f0563015fc0afc05b3066f016cc435c05b301c7016cc029405b304b7016cc05fc05b3019b016cc0c7405b30899016cc1ca417c102bf828a80afe06e602bf875f80afe062602bf857480afe0f1a02bf83e980afe06ae02bf815b80afe06b602bf865e80afe1bc602bf805280afe0ba202bf82e980afe069602bf85e580afe1e4602bf885b83dd2038f051500e3c3afc038f10d700e3c439c014901558879805560cf601558001805560a2a0155875f805561f6e015587a98055606fa01558463805560e32015584818055621560155816080556114201558477805560c120155818980556063a0155825e8055606b60155833780556096e0155886b8055621d201558052805560a4e0cbc8001c43cc0007067b0001c0dfc0007037d0001c231c000704bb0001c000c02ab094300aac0554038f020700e3c3e3c038f0a3500e3c09ac038f0bd900e3c38b41f650155825d80556118e015580018055612860155818d805560a92015580548055621e60155833d8055606fe015581be8055607a6015580aa8071e080e01c780fe8071e1cda01c7815f8071e1cb201c7824d8071e1eb201c781c98071e000e01c780e380b6606a202d9806480b660fa602d983c680b6610e602d9815a80b661c1e03f280e3c0f4c038f04bb00e3c231c038f000300e3c250c038f015500e3c101c038f01fd00e3c39b4038f031b00e3c0afc038f0e5900e3c126c038f10f300e3c0dfc038f0f5900e3c0e4c038f000700e3c3e34038f01c7016cc152405b300a9016cc029c05b31041016cc19ec05b30ebf016cc3d4c05b308c9016cc199405b30661016cc197405b30659016cc3c2405b30b85016cc1fcc05b30d33016cc243405b305ab016cc119405b30249086540afe118e02bf800180afe128602bf873680afe03fa02bf825d80afe0a9202bf80b280afe176e02bf887980afe0cf602bf875f80afe1f6e02bf87a980afe06fa02bf825b80afe182202bf887880afe1f6602bf81a880afe14a602bf872781fe202ab03d300aac12ec02ab08c700aac000c02ab094300aac0c6c02ab01c700aac43cc02ab067b00aac1c6402ab090300aac2edc02ab066f00aac435c02ab104100aac3afc02ab0fb700aac3d4c02ab037f00aac0df402ab08c900aac199402ab066100aac0ccc02ab0155015fc1d74057f02bf016cc09ac05b302c3016cc0b6405b70c11016dc3d9c05b7103f016dc38b405b71095016dc31ac05b702db0178c423405e304e10178c0bc41f7102d9846380b66000602d984a180b66097602d980aa80b66057e02d9818d80b66208202d9887980b660cf602d9815580b6605b205358584814d604c6053583ed814d606ba078c8270c40fc09c30de905d740b0e1d7e02c383e280b0e15ca02c385e38304202ab08c700aac000c02ab094300aac12ec02ab01c700aac152402ab01a700aac02cc02ab00ad00aac029c02ab10f300aac19ec02ab071900aac240c02ab0bb700aac19bc02ab10d700aac3afc02ab0fb700aac3d4c02ab037f00aac0df402ab08c900aac199402ab066100aac197402ab065900aac3c2402ab10ab00aac3da402ab049b00aac3e3402ab095900aac02ec02ab02b900aac0e4c02ab0f7f00aac3d6402ab046500aac12dc02ab01550161c1ce4058708030161c29f4109502b9800380ae60eae02b983f880ae60ffa02b983ff80ae609c202b9800f81c22000704bb0001c1524000701a70001c04cc000700af0001c02a4000710f30001c19ec000708c70001c1c64000709030001c2edc0007066f0001c435c00070ebf0001c3edc00070f530001c0df4000708c90001c1994000706610001c1974000706590001c3c24000702b90001c049400070a4f0001c000c0587049b0161c3e3c05870f8d0161c2e9c058706fd0161c28ec0587010b0161c23ec058708150161c044c058705350161c03e405870cef0161c12f40587060d0161c12dc0587042f0161c0dc41889) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b7015fc16fc057f0e05015fc378c057f0c1b015fc1edc057f066f015fc175c057f0621015fc435c057f00a5015fc02a4057f017f015fc2f44057f016b015fc12f4057f103f015fc41ec057f10e5015fc2c44057f08d5015fc2744057f10430240405ae034e016b80cd805ae02fe016b828a805ae0e32016b865e805ae0a520a9680aac43cc02ab067b00aac000c02ab051500aac3afc02ab0fb700aac3d4c02ab08c700aac1c6402ab090300aac42ac02ab015500b5c0afc02d704bd00b5c0b3c02d7035700b5c0adc02d702bd00b5c0b0402d70e0500b5c3da402d7066f00b5c233402d710d700b5c05ac05b700a5016dc05fc13b102cf80aa80b3e21e602cf833d80b3e000602cf828a80b3e1d7e) (ReplayFast.packedGroup 2 0x15fc2324057f0665015fc1984057f065d015fc1964057f0e6d015fc2c4c057f035d015fc0554057f03d3015fc43cc057f067b015fc000c057f0515015fc0dcc057f0ebf015fc3edc057f0f53015fc0dfc057f037d015fc231c057f0719015fc240c057f04b9015fc0eb4057f0417015fc42ac057f0357015fc0b4c057f))))
def a1 : List (Nat × Nat) := [(1,0x19c0cc06081e009c04c), (170,0xe106803381980c1050026409c04c), (181,0x1ac42820e403f81f40f207203201780b004502080f8044012), (227,0x75635897e018208003f81e40e204e0248104078030), (348,0x2aa047822005e02480f806002000f8064022004), (351,0x1c20df06c834019c0cc060828009c04c), (353,0x8003e41ec0d806a033018a0c105c0210082030), (364,0x3fc1c20df06c034018a0a0), (624,0x4001fa0f907583841ac04e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c70000c12dc000302b10000c0e4c00030f8d0000c3afc000305150000c435c000300a50000c029c000303510000c0dfc0003037d0000c196400030f090000c00a4000303d30000c168c000302070000c0004057f0357015fc033c057f087f015fc2884057f0c4f015fc362c057f0757015fc1194057f0447015fc101c057f0249015fc16a4219501558879805560cf60155875f805561f6e015588558055600060155828a805561ea601558463805560e3201558481805560cde0155886b80556014a015580b280556003e015581a880556119201558332805560cc20155832e80556055601558871812da000310f30000c19ec00030ebf0000c3edc000310ab0000c000c000305150000c3d4c000310d70000c0294000300a70000c007c000303510000c0df4000308c70000c2324000306650000c19840003065d0000c196400030f090000c12e400030df10000c071c000304b70000c0ac4000303930000c000402ab0ccb00aac362c20ed000180bf80006014e0001805580006000201558068805561242015585ab80556100a0155844b805560a1201558271823b2005310f30014c19ec00530ebf0014c3edc005310ab0014c000c005305150014c3d4c005310d70014c0294005300a90014c02ac0053001f0014c0df4005308c70014c2324005306650014c19840053065d0014c196400530f090014c12e400530df10014c13b40053002900aac21cc02ab09d700aac41ac02ab082b00aac14a402ab0155015fc12dc057f01c7015fc43a4119d015581558055605620155824d8055614ce03928014c007c005300030014c43cc00530fb70014c19ec0053037d0014c2324005305270014c043c005308cf0014c0aac005310e9025b4007e21e6001f833d8007e0006001f828a8007e1d7e001f87db8007e1ea6001f81be8007e118e001f84648007e0cca001f83308007e0cba001f832c8007e1e12001f838c8007e1206001f88558007e0052001f80fe8007e040e001f81018007e0412001f85898007e07a6001f85888007e0726001f82768007e02aa001f83378007e21ae001f80528007e0156001f80548007e20d2001f84998007e10e6001f86998007e1516001f800f835b202ab002900aac082402ab039300aac232402ab066500aac198402ab065d00aac196402ab020300aac2c4402ab020700aac0f4c02ab01fd00aac2c4c02ab10f300aac19ec02ab026700aac1c2c02ab025d00aac094c02ab000300aac145402ab037300aac3afc02ab0fb700aac3d4c02ab037f00aac0df402ab08c700aac3c2402ab10ab00aac3f1c02ab04bd00aac0554057f00a5015fc338c057f00ab015fc02a4057f08cf015fc41a4057f026b015fc24cc057f0e05015fc21cc057f0e2f015fc0d64151501558330805560cba0155832c805561626015581bf8055606fa0155858d80556163a015587ba805560116015582c48055602aa02bf882680afe1c0a02bf818480afe060e02bf813880afe0b7a02bf82dd80afe04de02bf88508346202ab058900aac0dfc02ab072900aac397c02ab085100aac352c02ab0e01065d400a621e60029833d800a600060029828a800a61d7e002987db800a61ea600298464800a60cca00298330800a60cba0029832c800a6118e0029838c800a6120600298855800a602aa002981e9800a6005202bf815f80b060cde02c1818980b061f8e02c1857480b060f1a02c183e980b06097a02c181ab80b0606b602c1865e80b0620f202c181a580b06058202cb86f180b2e0f5602cb82e180b2e0b8a02cb819880b2e0b5602cb83c080b2e0efa02cb82fc80b2e10aa02cb839a80b2e212e02cb804884202058310f30160c3d4c05830fb70160c19ec05830ebf0160c42ac058303d30160c3f1c058304bd0160c000c058303570160c1454058308c70160c0d6c05830cbd0160c41e40583034b0160c0c4c058303730160c16d4058305d10160c174c058307b70160c39c40583077f0160c1884058310b70160c38040583048f0160c022408c902bf801480afe02aa02bf81e980afe21e602bf833d80afe000602bf828a80afe1d7e02bf87db80afe1ea602bf81be80afe118e02bf846480afe0cca02bf833080afe0cba02bf832c80afe1e1202bf885580afe21ae02bf805280afe015602bf805480afe057e02c1825e80b060e8a02c1847780b0606b602c1816580b0606ae02c1858880b0609da02c1843980b0613ae02c18415841aa057f10f3015fc19ec057f0ebf015fc3edc057f10ab015fc000c057f0515015fc3d4c057f10d7015fc0294057f01a7015fc066c057f017f015fc0554057f03d3015fc231c057f04b9015fc0eb4057f0417015fc2324057f02bf0160c2a2c058302c10167c14ec059f0533045f40afe000602bf82b180afe21e602bf833d80afe1d7e02bf87db80afe215602bf828a80afe1ea602bf886b80afe014a02bf80cd80afe02fe02bf801480afe06fa02bf846380afe17a202bf865e80afe13b202bf81ad80afe02d202bf83e980afe12ba02bf818e80afe13fa04b68014c0554005303d30014c43cc0053067b0014c000c005305150014c3afc00530fb70014c3d4c0053037f0014c0df4005308c70014c1c64005309030014c2324005306650014c12e4005303ad0014c105c005310ab0014c0d74005302bf0014c0b640053066f0014c435c005300a50014c05fc0053019b0014c069c005300290167c12f4059f05630167c2a54059f02c10167c2f44059f0cbd0167c05ac059f095d0167c0d6c059f026f0167c27f4059f0e03025b40b0606fa02c1838c80b060a4e02c1808780b06151602c1846780b0618e202c1831080b060a960a968014c3afc005305150014c1c64005309030014c0b640053066f0014c435c005300a50014c02a4005300ab0014c19840053065d0014c196400530e6d0014c2c4c0053103f0014c0c5c0053079b0014c32340053035b0014c37a4005302cb0014c37e4005310e10014c171c00530b110014c4204005304ed0014c1f9c005309d10014c00a41515) (ReplayFast.packedGroup 3 0x393015fc3e34057f0659015fc3c24057f0ccb015fc1fcc057f042f015fc1d5c057f090d015fc1684057f0229015fc101c057f09690232400a607e6002981c9800a621e6002987c6800a6093600298001800a60cf60029875f800a61ea6002981bf800a606fa00298463800a6119200298332800a60cc20029832e800a60cb200298784800a606ae00298087800a6019e002981e9800a60fe6002982d1800a60b0e0029843f800a60eae00298486800a612f200298203800a61a4204648000c007c000310ab0000c231c000304b90000c37c4000308c90000c1994000306610000c1974000310f30000c19ec00030f530000c3edc000300030000c1c64000309030000c19bc000301550000c126c0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10f30014c19ec00530ebf0014c3edc005310ab0014c000c005305150014c3d4c005308c70014c1c64005309030014c19bc005310d70014c0294005300a70014c0554005304b90014c37c4005308c90014c1994005306610014c19740053049b0014c071c005304b70014c0c74005302b10014c0004005303f30014c080c00530029015fc16ac057f) (ReplayFast.packedGroup 0 0x53001f0014c0d440053))))
def a2 : List (Nat × Nat) := [(0,0x7f038419c0cc060813809801d), (15,0x3841a00ce066030409c04c), (20,0x7f038419c0cc0608138098008), (170,0x7f038419c0cc064830409c04c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8df0140c098c05030f050140c42bc07e501f38000807ce005201f386be807ce096e01f38879807ce06fa01f381bf807ce04d601f38310807ce096a01f3833d807ce000601f3828a807ce1d7e01f387db807ce1ea601f38464807ce0cca01f38330807ce118e01f3838c807ce097201f386f8807ce08ca01f3858d807ce149201f38044807ce011e01f385cd807ce042201f380b3807ce030601f380d0807ce149a01f38140807ce027601f380f983c2a05030ac90140c1ccc050308cd0140c0dc4050301e70840407ce119201f38332807ce11aa01f382d3807ce0b3e01f38463807ce0e3201f38481807ce21e601f3833d807ce21ae01f38337807ce06fa01f381bf807ce04d601f386f6807ce0eba01f38310807ce069601f38001807ce1f6e01f3825c807ce1be201f38855807ce0a8601f380e3807ce145e01f386e5807ce04ce01f386b4807ce06ea01f3864b807ce03e60d6e8108c289404230a53037a400a621e6002981be800a606fe00298135800a6118e0029838c800a612060029833d800a621ae00298337800a6119200298332800a60cc2002987bf800a60052021186f682c6a001704b70005c43cc00170fb70005c3d4c0017037d0005c294c001500298879800a606fa002981bf800a604d6002983ae800a606960029833d800a6119200298332800a60cc2002987bf800a608ca0029858d800a60112002985fb800a603f60029871b82352001704b90005c37c4001708c70005c1c64001706970005c1a24001706f10005c000c001704b70005c3c2c001704bd0005c43cc0017067b0005c1454001703730005c3edc00170f530005c0df4001708c90005c1994001706610005c197400170a250005c3f8c0017060b0005c27a4001706f50005c15540017017b0005c0da4001704470005c41dc001709450005c1194001702110005c203c0017033705c94000621e60001833d8000600060001828a800061d7e000187db800061ea6000181bf8000606fa00018464800060cca00018330800060cba00018463800060e320001825c800061be20001820b8000621560001800f8000606a2000180008002e06f2000b81898002e1f8e000b825e8002e001600298467800a60c4200298140800a604d600298156800a604fa00298155800a61c0a0029825b800a6005202bd81e980af602aa02bd805280af6069602bd815880af6030602bd80bd80af6034602bd851280af614a602bd80e380af60dea02bd837780af61e1602bd82aa80af613d202bd858180af6067610768158c1454056307190158c041c056301a10158c071c05630f0b0158c1ccc05630a9f0158c0dc405630a8b0158c1e040563077d0158c31c4056305f90158c152c05630689034b4071e0ac601c781b98071e0e3201c782a08071e0a8601c780a38071e145e01c786e58071e0de601c786388071e06ea01c782948071e11d210ec8083c1454020f03730083c1c64020f0a250083c294c020f0fe30083c0dac020f05430083c1e04020f0a2f0083c0dc4020f02f30083c2764020f08b30083c041c11990155828a8055606e60155838c8055602ca015580bf80556033601558512805561fc6015582a1805560aba0dca8014c0df40053037f0014c09ac00530e050014c1884005303130014c1454005303730014c3afc005302070014c1d9400530ab70014c0d6c005307ab0014c174c0053002900aac029402ab0fdf00aac059402ab017f00aac051c1fc500298103800a60626002983ee800a60b6a002982d1800a60f0a002982c6800a60b2e002981a5800a61cea0029882f800a60fb20f748005c43cc001700010005c3f1c001704bd0005c007c001703510005c19ec001700030005c145400170ebf0005c3edc00170f530005c0dfc0017037d0005c2324001706650005c1984001708c70005c1c64001704b90005c37c4001710ab0005c0d34001700bb0005c002c005304b70014c1dac00530f7f0014c1194005306f50014c262400530a290014c0f4c005301650014c060c005300a50014c2f740053034b0014c2c6c00530a490014c0d5c1c11000b88798002e06fe000b81be8002e0172000b805e8002e0006000b80008002e1f8e000b825e8002e0ac6000b81898002e003e000b81a88002e0cf6000b828a8002e1d7e000b87db8002e1ea6000b84638002e1192000b83328002e0cc2000b832e8002e0cb2000b87848002e2156000b81588002e0726000b87cb8002e0016002983f9800a6014e00298012800a602ee00298052800a61132002981b8800a602aa002980148071e07a601c780878071e122201c783e88071e195a01c7854f8071e0a0a01c781958071e00da01c7883b8071e16ee01c783a684202005303710014c43cc0053067b0014c3afc00530fb70014c42ac005300030014c145400530f530014c029c005300a50014c0d2c005300010014c0c4c005308c90014c1994005306610014c231c005305a30014c00a4038f063300e3c23ec038f058b00e3c169c038f017300e3c25bc038f0f7500e3c077c0901015581a58055606260155810f8055605da0155858d805561cda07808014c43cc0053067b0014c3afc00530fb70014c42ac005300030014c145400530f530014c029c005300a50014c0d2c0053018d0014c00bc005300010014c3f1c005304bd0014c0c4c005308c90014c1994005306610014c1974005306590014c1cec005306330014c2c44005305a70014c283c091d000b828a8002e1d7e000b80678002e0012000b80688002e1242000b883b8002e153e000b8005800a602ee08968000c007c000310f30000c19ec000300030000c145400030ebf0000c3edc00030f530000c0df4000308c90000c1994000306610000c1974000308c70000c1c64000309030000c12e400030df10000c42ac0003066f0000c435c000300a50000c05fc000301550000c3da40003049b0000c071c000304b70000c0ac4000303930000c0004005303f30014c00a4057b0321015ec001c057b00d1015ec0f4c057b0765015ec0af41a6d) (ReplayFast.packedGroup 3 0xa2f0155c0d940557042f0155c086c05570e1d0155c083405570f3503d340a0600020281801480a061afa0281825b80a06096a0281800180a0606e60281887980a060cf60281875f80a061f6e028181be80a0611920281833280a060cc20281832e80a060cb20281846380a0602ce028180d080a06149a0281814080aae162602ab86ea80aae1e4e02ab859a80aae022606128140c43cc050306210140c231c050307190140c240c0503067b0140c435c0503066f0140c07cc05030e010140c12dc0503037d0140c0dfc0503026b0140c1d740503034b0140c0004050304b50140c000c05030fb70140c2324050306650140c19840503065d0140c42ac05030c030140c387405030e210140c3e140503))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x290005c0e4c001710f30005c1d74001706210005c231c001707190005c240c0017067b0005c435c0017066f0005c0d2c001700010005c12d4001700030005c3edc00170f530005c0df4001704b90005c37c4001704b70005c35f4001701f30005c3804001702810005c289400170a530005c002c055705570155c150c0557100f0155c320c0557) (ReplayFast.packedGroup 0 0x5c12f40017))))
def a3 : List (Nat × Nat) := [(0,0x1c20ce066030409c04c), (5,0xfc07803381980c9060813809803f), (131,0x75635885e02e010007f83f01e00e406f035017c08003e81e40e20500228104060019), (170,0xeac6b10a083f01e00e404001f40f20710280114082030), (227,0x3ab1ac42f810007f83901bc0be04001f40f2071035811408203c), (264,0x3ab1c0c2e00e404001f40f2071028011406002f), (344,0x75635885e02000ff07e03c01c80de06a02f810007d03c81c40a004502080f0060019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df88798077e1ea601df833d8077e1d7e01df88558077e001601df85938077e02fe01df80998077e015201df828a8077e1f6e01df81bf8077e06fa01df840a8077e12da01df81a88077e01f201df80658077e019a01df81c98077e096e01df84028077e199601df87bf8077e045601df83ad8077e085e01df87328077e07a601df82d08077e038601df84408077e040a01df82b6830aa001700010005c12d4001700030005c0dcc001710f30005c19ec0017037f0005c2324001706650005c19840017065d0005c1964001708c70005c1c64001709030005c12e400170df10005c0d2c001710d70005c19bc0017000b00efc126c03bf02ab00efc12f403bf01e700efc12dc03bf0b2300efc077c03eb0b1300fac2c6c03eb0b1d00fac3dd403eb009100fac3dfc03eb021f00fac0ba403eb059f00fac162403eb05a700fac1dbc03eb0abb00fac3d8c03eb106300fac3b7403eb05b303704077e118e01df88798077e0cf601df886b8077e097201df86f88077e0e3201df84648077e0cca01df83308077e000601df80008077e096a01df80058077e093601df81558077e097a01df80f38077e164601df825b8077e120601df83378077e069601df81b98077e06fe01df81be8077e0cba01df832c8077e066601df80ef807d60b6201f582db807d60b7a01f58137807d6055a01f58217807d60b4201f586c4807d6045201f5860f807d6113e01f581e9807d6181201f58592807d615ee01f586bc807d6149201f587f8807d603ea0f2c8156c43cc055b037f0156c231c055b067b0156c435c055b04b90156c37c4055b07190156c2324055b06650156c1984055b00030156c0004055b04b50156c002c055b049b0156c0aac055b04bd0156c079c055b0b230156c077c055b05bd0156c0df4055b02710156c16dc055b03330156c3afc055b0fb70156c3d4c055b065d0156c1964055b033b0156c330c055b03d30156c3024055b05a30156c2c94055b09790156c3dfc149101e780848079e06fa01e781bf8079e017601e787db8079e1ea601e7833d8079e0cba01e7807c8079e027e01e785ee8079e030601e780bd8079e1a8a01e784f48079e0c1601e7837a8079e20ee01e784a78079e218e01e782aa823fa03bf08c700efc1c6403bf090300efc43cc03bf067b00efc435c03bf066f00efc37b403bf033300efc0aac03bf04bd00efc002c03bf049b00efc0d2c03bf000100efc12d403bf000300efc0dfc03bf037d00efc232403bf066500efc198403bf065d00efc196403bf01e700efc164403bf059700efc1c2c03bf05a700efc095c03bf048f00efc307c03bf008700efc227c03bf048100efc0f4c03bf0ef100efc077c055b056b05fe4079e118e01e7838c8079e120601e788798079e0cf601e7886b8079e0cde01e786f68079e001601e787b48079e0d2201e780018079e000201e7825a8079e093601e780848079e069601e787db8079e1ea601e780f380ab6055a02bd83bf80af60efa02bd81b580af605d202bd81b880af6218a04b68156c0004055b04b50156c002c055b049b0156c43cc055b08c90156c1994055b06610156c0d04055b10c70156c03ec055b03330156c0aac055b04bd0156c231c055b07190156c240c055b067b0156c435c055b066f0156c000c055b0ebf0156c3edc055b0f530156c1974055b06590156c42ac055b03750156c339c055b01130156c047c055b08d70156c0fcc055b0c0b0156c3484055b0ca10156c161c055b08dd0156c330c07a501e784638079e0e3201e784818079e21e601e7833d8079e21ae01e783378079e069601e784648079e0cca01e783308079e08ca01e785248079e011201e780478079e11aa01e781568079e060201e786f18079e05ee01e780f384202055b08c90156c1994055b08d50156c37b4055b0d6f0156c1df4055b01ef0156c0bdc1bc502ab800580aae118e02ab838c80aae120602ab887980aae0cf602ab886b80aae0cde02ab81a580aae000202ab81bf80aae119202ab833280aae0cc202ab832e80aae0cb202ab881f80aae061a02ab801480aae03e602ab823280aae011202ab86a380aae11aa02ab844380aae1bda0f2880f9c0ccc03e7030d00f9c40fc03e7037f00f9c0df403e70f7f00f9c1dbc03e701f30155c0a04055702730155c3d4405570c030155c07e4215d0281818680a061c020fb080f9c0c3403e7027100f9c16ec03e705b900f9c09bc03e70c0300f9c380403e70e2100f9c3f8403e7021f072e400a6061a002981a5800a60cc20029832e800a60cb200298589800a61eea00298048800a6011600298827800a61e520029817d800a62002107e8005c231c001707190005c240c001710f30005c19ec001710d70005c19bc0017034b0005c00040017037f0005c0df4001708c90005c1994001706610005c1974001706590005c18840017026b0005c00a40017000b00f9c40fc03e7030d00f9c07cc05030e010140c3ec405030cb90140c0ccc050300910140c022c0503107f0140c413c1ee901f38014807ce001601f38879807ce06fa01f381bf807ce04d601f38463807ce0e3201f38481807ce0cf601f3886b807ce0cde01f38464807ce0cca01f38330807ce08ca01f3858d807ce011201f386f6807ce1e5208d48014c43cc0053037d0014c0dfc0053026b0014c1884005308c70014c1c64005309030014c19ec005310d70014c19bc005300030014c0dcc005308c90014c1994005306610014c0c4400530def0014c00a403e7046500f9c2c6c03e70a4900f9c022403e70ded00f9c32ec11a900298310800a61bde00298188800a606fa002981bf800a604d6002983ae800a6069600298330800a60cba0029832c800a6043e00298014807ce066601f386f6807ce180601f387ed8419a0053021f0014c188400530def0014c0c440053037d0014c0dfc0053026b0014c0d2c005306610014c1974005306590014c2c4c00530b1d0014c3dd4005300910014c022c00530f630014c167c005305890014c42d4005305a70014c41fc2099) (ReplayFast.packedGroup 3 0x2ab81b880aae0f0202ab83be80aae1bde02ab81ba80aae04de02ab87aa80aae1de604bc80fac231c03eb071900fac240c03eb000100fac12d403eb10f300fac0dfc03eb037d00fac02e403eb01df00fac23e403eb066f00fac3c9c03eb040700fac093403eb000300fac042403eb0f5300fac19ec03eb0ebf00fac42ac03eb000b00fac2c9c03eb017f00fac02a403eb00a700fac145403eb0fb700fac232403eb066500fac198403eb065d00fac239403eb066700fac198c03eb065f00fac196c03eb09d900fac226403eb07ad00fac12f403eb050900fac051403eb00d100fac032c03eb0a8300fac210403eb107700fac362c03eb01fb08114077e000601df80008077e096a01df80848077e069a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f5838c807d6120601f58000807d6096a01f58879807d606fe01f581be807d6017201f580ef807d611f201f58337807d61e4e01f58203807d6049a01f581ae807d61ea601f5833d807d61d7e01f58001807d6215601f58005807d6164e01f580cd807d6119201f58332807d60cc201f5832e807d60cb201f58188807d6183e01f58198807d603ea) (ReplayFast.packedGroup 0 0x7d6118e))))
def a4 : List (Nat × Nat) := [(5,0x19c0cc060813809803f), (20,0xcb81c507f83f41c00c105e027808203f), (239,0x3381980c102f0138098049), (243,0x75638198d038a0c806081f40f2071030813809203f), (249,0x5d00e283fc1fa0e006703301900c105f02bc13e04e), (250,0xf106703301820b80580138098049), (320,0x2e803fc1fa0e406a030415e01e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d3002ac168c00ab10f3002ac0df400ab0527002ac0dfc00ab08c9002ac077c00ab08cf002ac09ac00ab08c7002ac040c00ab08cd002ac0dcc00ab0b35002ac0d6400ab103f002ac188400ab0f53002ac19ec00ab0ebf002ac42ac00ab000b002ac2c9c00ab01a7002ac145400ab0fb7002ac199400ab0661002ac197400ab0659002ac1c6400ab0903002ac0dac00ab0def002ac19bc00ab08f9002ac200400ab0803002ac0af400ab0375002ac05b400ab00c3002ac353400ab0481002ac3e2414d9004f825e8013e21e6004f81be8013e06fe004f84648013e03be004f84678013e04d6004f83ae8013e0c42004f80008013e096a004f87a98013e0cf6004f875f8013e0006004f88558013e0016004f85938013e02fe004f80998013e016e004f80588013e0a2a004f87db8013e0cca004f83308013e0cba004f84638013e0e32004f84818013e0972004f86f88013e17a2004f80418013e149e004f88398013e149a004f84598013e06ca004f82a78013e21de004f81a88013e06e2004f84ae8013e145e004f825b8013e057e004f82328013e009e005581b5801561bde005582f98015603ea0055833780156193a0055809280156034a0055824080156080e005581228015612360055811a80156091e005581a28015600aa00808027c0c54009f0e310027c3eac009f07a30027c2374009f08df0027c0da4009f04f30027c013c101902bf817280afe043e0b788041c12f4010710f30041c2324010701df0041c233c010706210041c0004010704b50041c3d4c0107067b0041c3afc010700030041c42ac0107000b0041c2c9c010701330041c3edc0107037f0041c020c057f0815015fc0d44057f02bf0160c3dfc05830d7d0160c087c058303150160c37fc05830acf0160c2de4058302dd0160c0b541bc102bf804180afe000602bf887980afe06fa02bf833d80afe0a2a02bf87db80afe000202bf825a80afe1ea602bf875f80afe215602bf800580afe164e02bf80bf80afe17a202bf825e80afe06fe02bf846480afe03be02bf846780afe04d602bf831080afe034e02bf805880afe015e02bf833280afe0cc202bf832e80afe118e02bf838c80afe120602bf825c80afe1be202bf823280afe057a02bf833780afe202a02bf815f80b0611ba02c1816080b2e0dea02cb825b80b2e211e02cb846f80b2e09e602cb864c80b2e1ee6095c8160c1194058310f30160c0df40583037f0160c2324058301df0160c233c0583026b0160c1884058300010160c12d405830f530160c19ec05830ebf0160c000c058310ab0160c002c05830b270160c02cc058306650160c19840583065d0160c1964058302c10165c12dc05970def0165c423c05970faf0165c3ec405970fad0165c1fd40597001d01c940b06000202c1825a80b0621e602c187db80b061ea602c1833d80b061d7e02c1800180b06215602c1800580b06164e02c1809980b06102602c181ad80b06102a02c1881f80b0602fe02c180b280b060a2a02c1887780b06100a02c183fd80b0606de02c181b481f22057f0465015fc0004057f04b5015fc43cc057f0fb7015fc3d4c057f067b015fc3afc057f0003015fc42ac057f000b015fc2c9c057f0133015fc204c057f035b015fc2054057f0351015fc0df4057f0515015fc05fc057f0bd1015fc40fc057f037f015fc2324057f01df015fc233c057f026b015fc1d74057f0621015fc02cc057f0665015fc3624057f02bf0160c0b0405970def0165c12dc05970fe10165c43bc0597036f040240b060cf602c186c480b0606a202c1881f80b061ea602c181bf80b061f5e02c1871880b060c2202c186be80b061fc202c1819c80b060b360ad8815fc43cc057f037d015fc0dfc057f08c9015fc077c057f08cf015fc09ac057f075d015fc231c057f0719015fc12e4057f0df1015fc0dac057f06f5015fc38c4096d02bd853c82f52010700030041c43cc0107037d0041c19ec010705150041c3edc010700010041c12d401070f530041c3afc010710ab0041c002c01070b270041c05fc01070bd10041c12f40107103f0041c0dfc010708c90041c077c010708cf0041c09ac0107075d0041c1884010701650041c02dc010706650041c19840107065d0041c1964010708c70041c1c64010709030041c0d74010708f90041c3c9c0107066f0041c4054010704070041c3ec4010702810041c3ca40107024d0041c0dac01070def0041c123c010704b70041c07d401070083015ec10bc057b1077015ec394c057b0d7d015ec07ec1fcd008381268020e0a2a008388558020e194e008380a08020e1afa008384028020e17ee008380fd8020e14ba0083827c8020e1b02008385408020e065e008280fac119403eb000100fac12d403eb10f300fac3d4c03eb067b00fac3afc03eb000300fac42ac03eb000b00fac2c9c03eb00b300fac02bc03eb00a900fac231c03eb08c900fac199403eb066100fac197403eb065900fac3c2403eb059f00fac168403eb05a300fac234c03eb0a4700fac237403eb03d300fac20b41f9501df80008077e096a01df88798077e1ea601df833d8077e1d7e01df80018077e215601df80058077e164e01df87db8077e06fe01df81be8077e119201df83328077e0cc201df832e8077e0cb201df84638077e0e3201df84818077e069a01df805c8077e021201df80ef807d611f201f58793807d60cde01f58203807d6049a01f58156807d6097a01f580f9807d608ca01f580fa80af60b4202bd82d180af611ba02bd866180f4a055b017f0156c1454055b05630156c32f4055b08350156c14cc11f501f58879807d606fa01f581bf807d6017601f5805e807d6000201f5825a807d61ea601f5833d807d61d7e01f58001807d6215601f58005807d6164e01f580b2807d6014e01f58463807d6119201f58332807d60cc201f5832e807d60cb201f58784807d60e3201f5825c807d61be201f58155807d6096e01f580fa80ab6045602ad811480ab6072602ad846e80ab601f60ce08155c1bd41a89) (ReplayFast.packedGroup 3 0x8380418030e09aa00c3826b8030e113600c383f28030e1f5e00c380958030e057a066e8041c3c24010707190041c240c0107090d0041c243c01070a790041c19bc01070fb10041c0ccc01070f270041c346c01070fc103fe40206119200818332802060cc20081832e8020611be008182328020621e6008180ef80206119e008183ae8020600020081825a802061ea60081833d802061d7e008180018020621560081800580206164e008180588020606fe008181be80206118e0081832c802061e12008182a6802060a96008180618020613f60081850280206174200818403802060d0a008181f98020606460c4a802ac12f400ab0315002ac000c00ab0001002ac12d400ab004f002ac043400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5584648015603be005584678015604d600558310801561ea60055833d801561d7e005588558015600160055859380156034e005580598015601620055805680156014e005587db801560cca00558330801560cba0055832c801560e3200558481801560972005586f88015608ca0055802a802061f56008187d68020611be008181c9802060102) (ReplayFast.packedGroup 1 0x156097a0055818a8015600060055800080156096a0055802780156021a005581e980156118e005588798015606fa005582938015606e60055859a8015606fe))))
def a5 : List (Nat × Nat) := [(39,0x3381980c103e016009c04c), (42,0x7883381980c105701f009c04c), (239,0x19c0cc0608138098049), (341,0xeac7030b801e40e2064030812406002f), (342,0x6b10a082000fa07902f81600a8041), (350,0x1ac42fc0d404001fc0f206402f015007c02f), (351,0x3f41e20e807383401820af)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81830d802061d7e008185738020612ae0081838c80206021a008180db8020606ee008182958020602e6008182988020602de008184a7802061b960081863980206023e0081806280206165600818040811f2018b061b0062c0df4018b010d0062c0d7c018b08e50062c05e4018b01810062c2b84018b08150062c0334018b0bb50062c1a0c018b03eb0062c3dfc018b0d310062c19841635008181ba8020606fa00818573802060e320081828b8020606ee008184728020617a200818595802061b3a008183418020607d60081846a8020603d610b6802ac22ac00ab0f53002ac0df400ab0ebf002ac23ec00ab08e9002ac255c00ab0719002ac043400ab0563002ac06dc00ab0517002ac239400ab10ab002ac02a400ab00b1002ac04cc00ab017f002ac0ab400ab0b75002ac32ac00ab0bd1002ac2a7c00ab0837002ac205400ab0371002ac05bc00ab07ed002ac032c00ab095d002ac141400ab0683002ac11f400ab0661002ac091c00ab065d002ac013c00ab04a7002ac050400ab094f002ac2b1c00ab080d083b4013e0622004f86f782f4a000710ab0001c2324000704b90001c231c00070df10001c1c64000709030001c43cc0007037d0001c0dfc0007067b0001c3d4c00070fb70001c3afc000700030027c1454009f00010027c12d4009f000b0027c2c9c009f01330027c05fc009f019b0027c077c009f08cf0027c1884009f026b0027c013c00ab0563002ac331400ab00c3002ac19bc00ab00550040c0f4c0103010d0040c32ac01030bd10040c2a7c01030cbd0040c0ab4010308150040c0dc4010303650040c153c010310ef0040c044c010303510040c28bc010304b70040c2c8c010308e90040c0b8c010307890040c094417a500558463801560e320055848180156215600558879801560cf6005587db8015600060055800080156096a005587a9801561d7e0055800580156164e005580bf80156033600558027801560a2a005586628015601860055833780156010200548061c308c01870e670061c061411f50081846380206000600818879802060cf60081800080206096a0081828a802061ea60081875f8020621560081800580206164e0081802780206198a008181be8020606fe008184648020603be008184678020604d6008180cd80206015a00818055802061f6e00818332802060cc20081832e802060cb200818784802061e4e008180408030e11f600c384668030e022600c3815d8030e159a00c3845f8030e0a7e00c3830a8030e0ffa00c381958030e09b200c380418030e1b5203f28041c18dc01070a8f0041c1ce4010707570041c1484010704df0041c031410410081846380206000600818879802060cf60081800080206096a0081828a802061ea60081875f8020621560081800580206164e0081802780206198a00818793802060ac6008180bf80206026600818056802061f6e0081808180206106e0081865e80206132a0081830a8020606b6008181f980206065e0638802ac168c00ab032d002ac231c00ab0003002ac43cc00ab067b002ac000400ab04b5002ac145400ab0f53002ac3afc00ab10ab002ac002c00ab0b27002ac013c00ab0cc5002ac158c00ab037d002ac0dfc00ab08c9002ac077c00ab08cf002ac09ac00ab075d002ac05fc00ab0133002ac3edc00ab0665002ac198400ab065d002ac196400ab0407002ac389400ab0c09002ac093400ab00550040c2b44010308cd0040c040c01030c650040c20d4010304810040c2654010309cb01f9401560cba0055832c80156065a005586048015604fe005585fe801561ca2005580f08015611a60055863282332009f10f30027c0df4009f037f0027c2324009f01df0027c233c009f026b0027c1d74009f00010027c12d4009f00030027c3edc009f067b0027c1994009f06610027c1974009f06590027c231c009f07190027c240c009f004f002ac149c00ab0103002ac043400ab08cd002ac0f4c00ab05a3002ac0154010304b70040c43a40103066f0040c0204010704070041c389401070c090041c0934010701e10041c2ff415a1008180018020600020081825a80206009e008180868020607a6008184638020621e6008181be802060a4e008181b980206166a008181ac802061192008180ef80206119e008187a9802060cf60081875f8020621560081800580206164e00818055802060cca00818330802060cba0081832c802060666008180408020e1d52008381028020e038a008385888020e1f820083858f8020e022a0083819481f9a010308c70040c43cc0103037d0040c013c010305270040c0004010304b50040c3c9c010300810041c1194010700550041c000c0107010d0041c0f4c01070f530041c19ec01070ebf0041c42ac0107000b0041c2c9c010701330041c02b4010700a70041c0dcc01070fb70041c0e4c01070d7d0041c007401070c290041c346c07e500818463802060e32008184818020621e6008181be80206009e00818293802060006008187db802060cf6008184648020603be008184678020600aa0081825b8020621d20081880a802060cde0081800080206096a008180868020607a60081825e8020606fe00818135802060c42008187a9802061d7e0081885580206001600818593802060266008181b9802060cca00818330802060cba0081832c802061efe0081814080206049600818700802061afa008187938020619720081861480206210603f2802ac000c00ab0001002ac12d400ab004f002ac043400ab03d3002ac0d5c00ab04bd002ac43cc00ab037d002ac0dfc00ab08c9002ac077c00ab08cf002ac09ac00ab075d002ac188400ab0f53002ac19ec00ab0ebf002ac42ac00ab000b002ac2c9c00ab00b1002ac199400ab0661002ac197400ab0315002ac015401030f7f0040c087c01030dff0040c0e4c01030acf0040c3ce401030fab0040c0da4010302dd0040c2374010308df0040c3784010304f30040c0b54010302bf0040c28140103027d0040c1d9407e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc58330803160cba00c5832c80316069600c581be8031606fe00c5813680316115a00c5875f8031607d600c58095803161e4e00c5801180312025702c70095c16ac02570b130095c302c02570e250095c07a402570c390095c2e7c17cd011584558045606fe011581be804561d7e011584ab804560e320115808680456036e0115832f8045601760115850980456113e0115809f8045601f2011581558045613d2011586ea8045620ee0115884280456162601158605804560d6a0115858880456180610ae8081c3afc020708ab0081c2394020706830081c11f4020706610081c0244020700870081c20cc0207065d0081c2354020704ed0081c1964020705a70081c426407d5008184b0802061156) (ReplayFast.packedGroup 2 0x10308ab0040c0df40103037f0040c09b4010308ad0040c3d4c01030ebf0040c0434010301b70040c2edc010308e50040c199c010306630040c2584010300810062c2764018b01790062c060c018b01810062c0454018b00c500b6c265c13ad00c58455803160c3600c58472803160d06))))
def a6 : List (Nat × Nat) := [(1,0xce066030409c04c), (39,0x7f83d81e20e406b03501820be), (42,0x6b10be05041fe0e406a03381900c103e81e40c205a02a0138082019), (64,0x6b10be03fc1e00db067033418207d03c81840ae054027010407e019), (65,0x2aa04700c805c02a013809804802280f004001f00e806801e006), (97,0x1ac42f817804001fc0fa079030815008203c), (129,0x11806d83381900c105b01840ae04e024010407e019), (149,0x17401fe0db06a03341820be04e821003c01c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8181b5802061c02008186f7802061a8a008184688020616fa0081804a80206025606928036c197400db06590036c0d7400db0e250036c25b400db00950863401560066005580898015600460055834e801560cca00558330801560cba0055832c801561156005581be801560c360055846780156113e005585888015611b6005581bf8015604da0055805c801560d1e0055805d80156115a0055831180156021a005582b180156036e0055828b801562156005586558015620e20055854f8015617ba0055843a8015606e2005581b2801560a9e0055883b8015611ba0055801c8015612fe005580a58015611aa005584a6801560486005581ba8015600a200558805801560d26005586328015603d60055885b8234a00a303790028c1d4400a30b7d0028c37dc00a30def03de400e606f20039846d800e60dce0039838d800e613fe003986fb800e61bde00398114800e61c620039814681e92006700230019c1a74006706650019c19840067065d0019c1964006708ab0019c0df40067061b0019c233c0067089f0019c2c440067037f0019c02ec006706230019c3d4c00670ebf0019c0434006705630019c06dc006705170019c0de4006708db0019c1b9c006710ab0019c1d2400670c730019c0114006703690019c00cc00730cab001cc2a7c00730bdd001cc21d400730365001cc153c007308dd001cc1c6c007309ff001cc37dc00730def001cc08a40f49003380bf800ce02f2003380c0800ce014a00338408800ce102600338066800ce01f6003383e8800ce163200338019800e61a620b128011c0434004701b70011c145c004703790011c2394004706670011c198c004708db0011c42ac00470023001cc148c00730525001cc0464007304f1001cc00e400a3037d0028c0dfc00a3067b0028c3d4c00a300c10028c3afc00a30cbd0028c029400a30051002ac05e400ab0181002ac068c00ab0b37002ac2a3400ab0a4f002ac22fc00ab0045002ac00cc00ab0825002ac062c00ab0127002ac1ee400ab008704364014609e20051808c801460a4600518086801460ac6005180db801460a2e0051865580146153e005182a78014612ba0051802280146031e005180cf80146166e0051854680146149e005180198014600da005184368014602ea086e8022c31cc008b0559045f400e60232003984ab800e60e3200398086800e60ac6003980db800e60a2e003981af800e60ce20039833a800e61e2e0039883a800e6200a0039854f800e60686003980b8800e60072004584a883b9a00730671001cc3c5c0073035f001cc401400730171001cc19cc00730071001cc01bc00730073001cc376400730675001cc13c40073010d001cc145c0073018f001cc065c00730893001cc2e24007306d3001cc276c00730823001cc2f4400730335001cc366c007300390022c011400a3095d0028c3c7c00a3095f077f4008e021a002382b18008e036e0023828b8008e11ca002383338008e0cc60023846d8008e2156002380118014602260051802a801460cf600518338801460ce60051833a801461e2e0051883a80146172e005180398014613da005180c480146153e005181a18014600de005180388014602e2005180c8801460326005180cb8014618ce005185e18014600a20081819a802061b360081878f802060282008187858020612be0efe8028c064c00a30bc30028c19d400a301910028c319c00a301990028c067c00a301950028c063c00a30f170028c376400a306730028c19c400a309570028c255400a307190028c043400a30cf90028c2e2400a308130028c0ca400a304ef0028c14f400a30efd0028c18ac00a30f1b0028c01440103004d0040c1bc40103013d077f4015600460055808980156021a005580db8015621560055875f8015600aa008180c080206034600818409802060a7608be802ac3afc00ab01b7002ac42ac00ab0517002ac22ac00ab0f53002ac008c00ab0113002ac043400ab0cbd002ac029400ab034b002ac188c00ab061b002ac0df400ab0359002ac255c00ab0719002ac158c00ab035f002ac0ddc00ab08e5002ac32ac00ab0a9f002ac2f4400ab0371002ac153c00ab0a2f002ac257400ab05df002ac061c00ab08bf002ac268400ab0191002ac067c00ab00cb002ac204c00ab0683002ac0d7400ab0f27002ac14f400ab0661002ac100c00ab09cf002ac197400ab03eb002ac196400ab05ab002ac425c00ab0d31002ac215400ab0f2505da4008e021a002382b18008e036e0023828b8008e06be002384728008e2156002384748008e11f600238011801560336005580cf8015603460055865580156153e0055863280156106a005581b8801560ce2005581be8015606fe0055833d801561ea60055830d801560c4600558136801561d7e005580528015617320055840a8015606960055806580156009e005583418015607d6005585da801560cc2005587bf801561a620b1a8011c008c00ab067b002ac3c5c1dc50023847d8008e11d2002380868008e0ac6002380db8008e0a2e002388558008e11560023875f8008e06fa002381bf8008e1ea60023830d8008e0c46002384568008e04da002386f18008e00aa002380528008e0696002380408008e0622002386f78008e009e002381b88008e13b2002380bc8008e018a0023844f8008e004600c786f68031e0efe00c781ba8031e060200c7817e8031e129a00c786f08031e06d200c7817a8031e0fbe00c7810f82a92004701790011c0c440047026d0011c2554004708e50011c199c004706630011c197c0047065b0011c008c018f035d0063c3c9c018f052d0063c1dfc018f0b0b0063c2714018f0ae10063c1744018f06550063c001c018f09470063c176410ed002380bd8008e02f2002380868008e0a2e002384238008e06a2002380638008e19de002387188008e112a0023801180ff2018b034b0062c22ac018b08e50062c1a0c018b01030062c0bd4018b0de10062c0bf4018b077f0062c37b4018b05d70062c42dc1ee9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d80c0801b6014a006d81a5801b600da00c1804080306018a00c180638030605ee00c1817a803061bc600c186f080306025600c180608040e0506010381998040e0f82010380f583dd2018f0b1d0063c2924018f01f90063c300c215d00c581a580316115600c581be80316113e00c5875f803160cc200c5832e803160ac600c580db803160f7e00c583c08031606ea00c5818880316018200c583498031616fa00c5841480316142610768060c0d2c018306610060c1974018306590060c2c44018308ab0060c0df40183037f0060c09b4018308ad0060c0c040183012b0060c0ccc1ee9008181a5802060cba0081832c802061622008184558020606fa008181bf8020604da00818456802060c46) (ReplayFast.packedGroup 2 0xce00460033834e800ce0cca00338330800ce0cba0033832c800ce1156003381be800ce0c3600338467800ce113e00338588800ce11b6003381bf800ce04da0033805c800ce0d1e00338456800ce0c46003387a9800ce1d7e00338086800ce036e0033828b800ce2156003380198015606b6005580898015600aa006d80bf801b60306))))
def a7 : List (Nat × Nat) := [(17,0xd620ff067033418207d03c818409c019), (25,0x5f01fe0ce06683040fa0790308138082019), (28,0x7f83a01c80d4067033418a0c105482100e407003501980c804e), (34,0xbe02000fa079035817008203c), (40,0x70307f83e81ec0e406082f80e4070), (64,0x1b64c6817007f83bc19a0c103c81840b404902080fc06001c), (99,0x63407f83501820b604e821008203f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9030020c1c640083069d0020c1994008306610020c1974008306590020c3bec0083037d0020c0dfc0083061b0020c12ac008300bd0020c09b400830e050020c0c4c0083067b0020c144c008306230020c3d4c008310ab0020c3dfc0083024b0020c380400830b190020c1e04008300310020c260c008302630020c3ed4008303510020c03f4008306090020c132c0083029107ca400c60b8607b68011c2edc004700030011c236c004700230018c19fc006309030018c1c640063069d0018c1994006306610018c1974006306590018c3bec006300310020c0df40083037f0020c19ec00830f530020c3edc0083061b0020c188c008308ad0020c09b400830ebf0020c12ac0083010b0020c02f40083004b0020c2c64008300fb0020c010400ab00550031c103400c707570031c291400c7012d05a0401561c020055812580156176e0055833f8015612060055838c801560d3a00558332801560cc20055832e801560cb200558199801561806005587108015611be005586768015607f200558605842ba0083037f0020c0df4008304ab0020c02e4008300bd0020c19ec008305130020c3afc00830fb70020c3d4c0083067f0020c236c008309030020c1c640083069d0020c1994008306610020c1974008306590020c3bec008310ab0020c234400830041002ac243400ab0333002ac3b6c00ab0b41002ac0ca400ab04ed002ac029c00ab10c1002ac02240149004b81bf8012e06fa004b85db8012e0006004b80118012e0c36004b82558012e0172004b805e8012e0cf6004b875f8012e04da004b84568012e1f6e004b87a98012e0cfe004b84818012e0e32004b834e8012e0cca004b83308012e0cba004b832c8012e2156004b87bf8012e11a2004b80208012e150a004b80fd8012e049a004b86988012e1bda004b86c08012e1622004b871b8012e065e004b808f8012e11aa004b8044833da008305130020c19fc008308db0020c240c008307190020c1a74008306650020c19840083065d0020c196400830efb0020c0d7c008310ab0020c103400830b1b0020c41bc008300a50020c04cc00830a3b0020c402c0df9003b866e800ee0e7e003b80af825ca00630bb70018c19fc006308db0018c240c006307190018c1a74006306650018c19840063065d0018c196400630efb0018c107c006310ab0018c19c4006306750018c41d400630d9b0018c1434006303430018c00c4007703f9001dc401c00770021001dc00e400770435001dc3c0c00770e45001dc40cc00770221001dc08a40077004d001dc357400770a87001dc03fc00770d9f001dc3c34203500398199800e611b60039883a800e6068600398481800e60e320039834e800e60cca00398330800e60cba0039832c800e61b360039877d800e6145a0039845b800e6128a00398724800e6043e0039858c800e61aba0039878c800e601fe003983ab800e61a0a0a908018c236c006310750018c19fc006309030018c1c640063069d0018c1994006306610018c197400630d2b0018c1b9c006300410018c00c40073039b001cc3b940073021d001cc391c00730d5d001cc234400730a17046f400c6008200318276800c60cfe00318481800c60e320031834e800c60cca00318330800c60cba0031832c800c61b360031833b800c60cea0031846d800c61df600318695800c621560031801d800c600620039801c8012e1952004b81bd8012e0372004b803e8012e1c8604ca801dc13b40077067f001dc240c00770719001dc1a7400770665001dc19840077065d001dc196400770d9b001dc19c40077082f001d4010609da0041846d8010620ea004181a1801060cfe00418481801060e320041834e801060cca00418330801060cba0041832c801061b360041877d801061a560041837380106086a00418781801061c8a00418819801061b5a004181108010600220041880b80106104e0041802d83c42007708db001dc41d400770343001dc19fc00770903001dc1c640077069d001dc199400770661001dc197400770659001dc3bec007710ab001dc344400770d0f001dc36640077004b001dc113400770945001dc391c00770cc7058c400e609da0039808f800e60ce200398286800e60cba0039832c800e61b360039883a800e61bb20039833b800e60cea003981af800e60dce00398018800e600f200398097800e6031e00398633800e6143e00398413800e6195200398368800e600fa0039803f800e60ace003983e1800e6118600398496800e6020a003984ca800e60a560039803b800e6006600398781800e600220e448019c00ec006700410019c24c412890023846d8008e0a2e002380db8008e021a00238011800ce0d3a00338332800ce0cc20033832e800ce0cb200338019800e60cf600398338800e60ce60039878b800e61b36003985cb800e600e60039801c80156200e0055858880156117600558276840a20073010d001cc145c007301b7001cc3c5c00730a9f001cc19c400730b97001cc19cc0073006f001cc01cc0073065d001cc196400730d9b001cc19d400730563001cc1b9c00730bbd001cc00e400ab0141002ac04f400ab0f21002ac370400ab0b19002ac356411890039883a800e6068600398086800e61e2e00398338800e6172e00398339800e600e200398037800e60cba0039832c800e61b360039833a800e6036e00398781800e61c8a00398819800e6003a003986e6800e614e2003986ab800e600c60039803382db2006700230019c1a74006706650019c19840067065d0019c19640067010d0019c158c006701b70019c145c006710ab0019c22ac00670ebf0019c0df40067037f0019c3d4c0067061b0019c188c006708ad0019c09b4006708cf0019c02ec0067089f0019c2c4400670033001cc066c0073018f001cc068c007300a5001cc32ac00731071001cc2a7c00730bdd001cc21d40073034b001cc031c00730371001cc0d940073054f001cc0344007308dd001cc1d1c007307d1001cc00e400ab032b002ac0d9c1b09) (ReplayFast.packedGroup 3 0x2d8206800b6090e002d8056800b60e72002d80168018e004207f6802ac1b9c00ab037d002ac0dfc00ab00bb002ac1a5400ab0d2b002ac3afc00ab0377002ac1e0400ab077d002ac0dac00ab0def002ac17e400ab0d5d002ac1a1c00ab0855002ac051c00ab0735002ac25cc00ab1081002ac059400ab008f00524012e0cfe004b846d8012e1206004b838c8012e0d3a004b83328012e0cc2004b832e8012e0cb2004b877d8012e06fa004b81bf8012e017a004b833d8012e0a26004b875f8012e1f6e004b87a98012e2156004b80fe8012e0406004b81048012e081a004b858d8012e1622004b858c8012e014a004b86838012e000e004b80548012e019208728020c2edc0083067f0020c236c0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8855800b60cfe002d8263800b60956002d8481800b60626002d8702800b6017a002d805c800b60e32002d834e800b60cca002d8330800b60cba002d832c800b61df6002d8020800b611a2002d8025800b61306002d83db800b60b8a002d8018800b60b6a002d8460800b600aa002d81a5800b60486002d8126800b6048e002d8052800b611aa) (ReplayFast.packedGroup 1 0x2d833d800b60a26002d875f800b606fa002d81bf800b604da002d8311800b60c36002d87db800b61ea6002d85db800b611b6))))
def a8 : List (Nat × Nat) := [(17,0xff067030413007d0308138098019), (22,0x7141fe0ce066830413007d03c018009c019), (24,0x1f00f706c8350190098), (25,0xe806ed31a030416207d03680dc052027), (28,0x1da83880ce06082600c204e014808803e019), (29,0x3a01bb4aa808404001c40d8064028012408a03001780b4040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8016801060ac6004180208019e1286006782628019e0d42006782528019e0d3a006786f88019e0ea20067805d8019e0cca006783308019e0cba0067802a8019e06760067883b8019e00da00678033801e60622007986fb801e616560079809f801e6029e007980bf801e60306007985b5801e60ff600798052801e60dea10c68036c250c00db069d0036c199400db06610036c197400db067b0036c3d4c00db0fb70036c3afc00db00550036c0cec00db10770036c0ec400db041b0036c196400db0b0f0036c195400db0bef0036c0df400db037f0036c02ec00db00bd0036c42ac00db035d0036c37b400db0e250036c01b400f30f7f003cc092c00f30e01003cc0e5400f30e1d003cc213400f30077003cc3dd400f30b1d003cc082c00f305890452401de0a2600778052801de014e0077805680ae200db03b10036c106c00db09430036c1a7400db06650036c198400db065d0036c196400db0b0f0036c195400db0bef0036c11b400db0b1b0036c1ce400d9006784a18019e0d3a006783328019e0cc20067832e8019e0cf6006787a98019e1f6e0067875f8019e094a0067802a8019e06760067883b8019e07620067820d8019e0cb2006785878019e0caa006785f78019e06fa006781bf8019e01760067805e8019e11b6006783738019e0d42006782628019e0ac6006782898019e06ee006785db8019e215600678033801de08da0077803b801e600f2007d8052801f619c6007d8036801f602fe007d81fa801f60e72007d8486801f61656007d8605801f61d560394803cc11b400f30943003cc1a7400f30665003cc198400f3065d003cc19ec00f30f53003cc3edc00f30ebf003cc015400f3033b003cc41dc00f30659003cc043c00f3037d003cc0d2c00f30b1b003cc022400f30493003cc42b400f30e37003cc0fd400f30bbb003cc07ec00f3099b003cc33b4072900778236801de12860077834e801de0cca00778330801de094a007782b1801de064a00778036801de06960077858d801de149200778044801de17ee00778249801de20da007781b5801de1bde00778261801de176a09888036c0ec400db041b0036c250c00db069d0036c199400db06610036c197400db06590036c2c3c00db06550036c2fbc00db04c50036c37c400db08db0036c1b9c00db06a10036c144c00db10ab0036c029400db00a90036c02c400db00b30036c05fc00db090f0036c226400db0d090036c154c00db05050036c3dcc0ded0067875f8019e0496006787008019e1c26006783c08019e1806006781b88019e00c60067844c8019e02fe00a4802ac330c11b9004182b18010606fa004181bf8010604da004181bb80106176e0041831180106109e0041833d801060a260041875f80106115a0041830d801061f6e004187a98010611ca00418333801060cc60041832f80106215600418189801061c0a00418020801561efe00558125801561c02005583bf801560f02005581ba8015606e200558018801561306005581318015604ba005583858015603fa005581018015610a2005587b680156064a0055802a8019e1132006780bf8019e02ee006780d18019e014a0067845f8019e1036006781ad8019e0096006780318019e0cca0067834e8019e12c2006785098019e029e0067851e8019e210a0b188031c198400c70f750031c41b4163900558136801561c0a00558189801560a260055875f8015611ca0055885580156119e005583418015608060055834e801561ec6005580528015602fe00548020c0df40083037f0020c09b400830e050020c0c4c0083067b0020c144c00830ebf0020c188c0083061b0020c3edc00830f530020c2edc008308e50020c42ac008300410031c1a0c00c704590031c018c00cf00a50033c05fc00a9006383308018e1636006380478018e0112006380fe8018e1306006383db8018e0b8a006380188420200ab08e5002ac1a0c00ab0661002ac197400ab0659002ac12a400ab0df1002ac233c00ab069d002ac09b400ab0e05002ac0c4c00ab0513002ac3afc00ab0bb7002ac42ac00ab00a5002ac015400c703570031c2a2c00c709830031c07f400c702030031c0fac00c70fc10031c045c19ed00558330801560cba0055838c801561c0a00558189801560ac6005584ec8015617a20055840280156197a005582a78015606b6005584ae801560096005584b08015621d6005580a0841da00970e050025c0c4c009702a50025c37bc0097072f0025c3e9c0c1100418189801060ac60041833d801060a260041875f801060c460041830d801061f6e004187a98010606fe004181be8010606ee004185db8010611ca00418333801060cc60041832f8010621560041808780106009600418330801060cca0041834e801060e32004185738010600aa00418052801060082006380bf8018e100a006386568018e1656006381b28018e0d62006381528018e04520e38802ac02ec00ab0719002ac1a5c00ab010f002ac09b400ab0e05002ac0c4c00ab0ebf002ac198c00ab065f002ac196c00ab034b002ac015400c703710031c00c400c709d90031c260c00c701830031c07f400c702030031c082400c70d930031c018c00cf0cbb0033c2a8c00cf0aa70033c19641625006384ab8018e0e32006382b18018e06d6006386f78018e12c2006384c48018e126e0063869d8266a00ab0ae7002ac255c00ab0719002ac0ddc00ab0781002ac1df400ab0def002ac17e400ab0961002ac2cac00ab0689002ac068c038d004b81be8012e06fe004b81368012e1c0a004b81898012e0c46004b830d8012e0cba004b84688012e0cb2004b80208012e0696004b80478012e1636004b85248012e03fa004b84c18012e0f6e004b82e28012e0062004b86dd8012e168a004b83c08012e0bf2004b82f983782008305630020c144c00830ebf0020c0df40083037f0020c09b4008300a50020c338c008300a90020c05fc00830b110020c3424008305ab0020c080c008302c90020c30dc008303290020c0a3c0f9d) (ReplayFast.packedGroup 3 0x6783738019e0d420067883a8019e0686006782868019e0cea006783398019e205e006780a08019e129e006781fa8019e153e006783998019e200e0067863d8019e00de006780398019e1322006786e78019e0c3a006784a28019e0a660a2a8020c2edc008304c70020c19c400830f170020c25f4008309430020c1a74008306650020c19840083065d0020c1964008305630020c236c008310750020c0d0c008306e70020c0cec00830f130020c40cc008304c30020c1d3c0083102f0020c26440083100701fa400b606ee002d85db800b606f2002d846d800b60dce002d8855800b606fa002d81bf800b60cf6002d87a9800b61f6e002d830d800b60c46002d8456800b604da002d875f800b60a26))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8dd0033c019c00db04c30036c3bac00db0ee50036c087c00db10110036c237c00db0c8702364019e1e2e006785db8019e098e006783388019e12860067834e8019e0cca006783308019e0cba006780208019e11ba006784c08019e12fa006781d88019e08360067832c8019e161e0067832a8019e17de006782628019e1be2006782b18019e11b6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9430020c1a74008306650020c19840083065d0020c196400830b0f0020c195400830bef0020c236c008306e70020c1a84008307510020c41d4008303430020c010400cf) (ReplayFast.packedGroup 0 0x8303b10020c106c0083))))))
def a9 : List (Nat × Nat) := [(22,0x38a0ff067033418209803e818009c019), (32,0x7101fe0e0067030410007d0300138040019), (37,0x3fc1f00f107203841b80d40668320182041), (42,0x2fc02a010007902480c0040019), (49,0xcb810007f83b81c80de05f027808203f), (59,0x554040017809204101f00f006002000f8064022004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d832e800b60cb2002d8016801b60836006d81d8801b60d42006d8264801b6161e006d8481801b6136e006d8186801b61362006d856d801b610f2006d832a801b6072a006d819a801b60b36006d8302801b617de006d8033801b607ea006d86b0801b61bba006d86f6801b62012006d85bd801b605ea006d86f1801b61bc2006d8162801b6050609e28033c19dc00cf030d0033c21e400cf06050033c167400cf02fb0033c26c400cf05a70033c19cc00cf059f0033c1be400cf07370033c0de400cf02cd0033c368400cf0da30033c400c00cf07630033c17c400cf05f30033c380400cf0b5b0033c40ec00cf0df5011e400b60d3a002d8332800b60cc2002d832e800b60cb2002d8189800b61886002d80168019e135e0c3c8020c0dc4008302f50020c20e4145d002d834e800b60cca002d8330800b60cba002d832c800b60ce6002d82cf800b60df2002d8455800b60626002d8621800b61512002d8530800b6135e002d858c800b600ce002d845b800b62066002d877a83bba004707190011c250c00470b670011c19b41205002185db80086000600218472800860cce00218331800860cbe0021832d8008611b60021885580086004600218016800860ce200218339800860cea00218455800861e2e0021837c8008620ea00218286800860b3e002181a180086008200218189800861886002185448008614c2002184d780086066a00218010801b600da006f8037801fe00ce007f832c801fe0cba007f8330801fe0cca007f834e801fe12a6007f84aa801fe12ae007f85c5801fe161a007f8039801fe138a007f834d801fe17de007f803e801fe1b2e007f809d801fe1072007f854f801fe203e007f8545801fe133a007f80c4801fe15da0dae803ec1c6400fb0751003ec41d400fb0343003ec3be400fb0eeb003ec1ac400fb0c870359401ce0ce2007384be801ce0ac60073838c801ce0a1a007386ec801ce0cea00738339801ce09da007384c6801ce15160073847d801ce103e00738402801ce1712007380b8801ce13a600738813801ce13ce007382a3836da00df08e50037c199c00df06630037c197c00df065b0037c0e6c00df0b190037c0e1400df09c90037c196400df0dd10037c197400df069d0037c19940cc1006d8010801b6005a006d8020801b61512006d819a801b60626006d84d7801b61156006d8339801b60b3e006d837c801b614c2006d8621801b611b6006d883a801b60686006d878b801b61bb2006d833a801b60ce2006d85db801b611ca006d8333801b60cc6006d832f801b60cb6006d8855801b600de006d86d6801b6136a006d877a801b61b7e006d8036801ce0716007381cb801ce071a007381cc801ce0706007381cd801ce1a76007381c2801ce139200738279801ce029e007382b1801ce12fa007383a7801ce131a00738539801ce141a007383a681b5200df04710037c22dc00df03e70037c374c07fd006d8016801b60082006d8621801b61156006d8189801b60ce6006d82cf801b60df2006d8530801b611ca006d8333801b60cc6006d846d801b620ea006d8544801b600f2006d8039801b60042006d819a801b61b5a006d877a801b61b7e006d8036801be1dfe006f81fe801be07be006f81d1801be1bba006f8587801be0caa0bee8036c0cd400db08db0036c41d400db03430036c3c5c00db06750036c19c400db10ab0036c001400db0eef0036c197400db06610036c199400db069d0036c1c6400db09570036c2e2c00db05630036c1d3c00db01410036c36cc00db094f0036c282c00db0a8b0036c06241035002180168008600820021818980086135e00218455800860ce6002182cf800860df20021853080086151200218621800860ce2002182868008611b60021883a800860cea002185db8008611ca00218333800860cc6002180368008600de0021803c8008600e6002180da80086081a002181fc8008608e200218010801f61b5a007d877a801f6086a007d8226801f6000a0cd8803cc26d400f30eed003cc34f400f306b50777401ce0ce200738286801ce0cea00738205801ce07ee00738237801ce0042007386d6801ce1dea00738219801ce0896007380028336200df039b0037c0e3c00df01b50037c26d4072d006d8020801b61512006d819a801b60626006d84d7801b61156006d8339801b60b3e006d837c801b614c2006d8621801b611b6006d883a801b60686006d85db801b611ca006d8333801b60cc6006d832f801b60cb6006d8036801be0706006f81cd801be070a006f84e4801be0712006f80da801be161a006f81cb801be1a3e006f8446801be12ca038c8036c236c00db10750036c0d0c00db06710036c239400db06670036c198c00db065f0036c196c00db00670036c196400db065d0036c198400db06650036c1a7400db07190036c254c00db09550036c2e2c00db0ee90036c1d4400db0b0d0036c3be400db0eeb0036c1ac400db06b30036c2efc00db0c870036c280c00db0bef0036c017400db1025034d4019e1626006785888019e003a006786318019e1bba006786448019e1e12006780028019e0d3a006787228019e0cca0067833081972008308db0020c41d4008303430020c2edc008306e70020c250c008304c70020c106c008303b10020c1a840083069d0020c1d44008306650020c19840083065d0020c196400830b0f0020c195400830bef0020c010400cf037b0033c06d400cf09af0033c130c00cf0eeb0033c0e5400cf0f130033c087c00cf08df0033c237400cf0c8702364010612860041834e801060cca00418330801060cba0041832c8010600820067819a8019e00ce006d845b801b61c92006d81ca801b6187a006d878e82bba00cf03790033c131400cf08db0033c1b9c00cf06a10033c1d4400cf03350033c2b0c00cf0df70033c250c00cf069d0033c199400cf06610033c197400cf06590033c2edc00cf04c70033c41d400cf03430033c264400cf10070033c2bbc00cf03950033c3c0c00cf0e470033c27dc11bd) (ReplayFast.packedGroup 4 0xb30ac3002cc0cd400b309af002cc236c00b31075002cc0d0c00b30671002cc143400b306f9002cc3c5c00b30bb7002cc0de400b306e7002cc248c00b30dd7002cc42ac00b30333002cc01b400b30719002cc241400b3069d002cc199400b30661002cc197400b30659002cc2c6400b30c0b002cc01bc00b3066d002cc1a0400b30efb002cc043400b300c1002cc26ec00b301bd002cc1d2c00b300ff002cc355400b30d53002cc230c00b31035002cc2f0400b30049002cc0164018b05070062c1594018b10370062c245c018b10330062c36ac018b0f73081840306135e00c1834e803060cca00c18330803060cba00c1832c80306163200c1846d8030620ea00c1810f803061c8600c18623822da00ff0673003fc0bd400ff0671003fc08c400ff02f7003fc19dc00ff05a7003fc167c00ff06f9003fc1cdc00ff0ded003fc378c00ff0301003fc07bc00ff0b4b003fc1ea400ff023d003fc084c00ff0b3f003fc17f400ff085f003fc22340fa9006f8199801be0cee006f8339801be1362006f843c801be0b36006f8302801be2012006f817b801be05ea006f86f1801be1bc2006f8162801be050609e28036c19dc00db06710036c240c00db067f0036c19b400db010d0036c38ec00db08790036c0bec00db0b7d0036c0dbc00db06050036c22f400db0ded0036c0dc40ef9002d846d800b620ea002d8455800b60cee002d8339800b60dce002d8011800b60d3a002d8332800b60cc2))
def a10 : List (Nat × Nat) := [(16,0x7f833818209803e8138098019), (17,0x6b10e203fc0f8060), (22,0x3880ff067033418209803e018009c019), (32,0x3ab1c0c2f00ff07b839016e08003c81c40cc038), (44,0x7102000ff067033418209f03e018409c019), (51,0x76b0e203fc1fa0cd06082c413a07c), (57,0xd621c40bc02000fa07901e008003a019), (60,0x18d83880f107083041620a104f026005c011), (62,0xd626af2fd1744aa81c406081c005e011), (63,0x1c408003fc1ee0d4067030416209f), (96,0x3581550388100078833818204e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67b0040c0944010302630040c0994010305130040c3afc01030f530040c2394010310ab0040c0204016304a50058c12a4016308cf0058c0e44016306830058c043401630df10058c1a7401630f7f0058c089c016302230058c1984016307190058c1164016304270058c11040163065d0058c196401630f090058c040c016300890058c031401630b270058c054c016301510058c02bc016300b106294040e0cda010381be8040e06fe010381368040e0c36010381bc8040e0916010388498040e10f2010382ce82b72018b04f30062c0504018b0fb70062c3d4c018b067b0062c42ac018b00890062c286c018b0b270062c29dc018b00af0062c05fc018b0f8703fd402060cf60081875f802061f6e008187a980206021e0081850980206010200c585da8031601f200c58113810c2010300810062c03140207037d0081c0dfc020700bb0081c02e40207067b0081c3afc02070fb70081c3d4c020700d10081c089c02070b190081c0e54020706590081c01b40207065d0081c1a740207066503304034611ba00d18218803460cba00d18036803460cc200d1834e81992018b038f0062c089c0845008187bf802060436038a8036c255c00db07190036c0aac00db06f50036c059c00db10c50036c33cc00db0ccd0036c14ac11f5005987e3801660cf6005981288016604ca005981be8016606fe0059813680166115a00598311801660c36005987db801661ea60059847280166064e005985da8016600b2006d85be801b600da0081832c802060cba00818330802060cca008183418020600de069c8036c3f1c00db03270036c2ed400db067b0036c094400db02630036c095c00db02650036c3afc00db0fb70036c3d4c00db08e50036c42ac00db006d0040c1a74010309430040c3c240103010d0040c01bc010306830040c19840103065d0040c030401030f290040c32e4010300810062c122c018b036b0062c3804018b00050062c24cc018b08d10062c41dc018b0089066b403061d7e00c181ae803061bda00c1801482cca010308e50040c1a0c010306610040c04340103067b0040c3afc01030fb70040c3d4c010310ab0040c3ca401030cb90040c122c01030e010040c2344010300890040c345401030ed50040c0c9401030a310040c42bc1621006f84a1801be1d7e006f81bf801be06fa006f805d801be000e006f850a801be217a006f81ae801be217e006f81b5832e200db02630036c3afc00db06650036c233c00db06610036c001c00db0a130036c2d2400db065d0036c41dc00db08dd0036c362c00db0a3d0036c086c00db0b110036c0c9400db08d10036c42bc00db001d058940166064e005985da8016604c600598132801660a260059875f8016604da0059846d801660dce00598855801660e3200598483801660d420059834e80166021a0059833280166119e005983308016601720059832e801660d1e0059832c8016600aa0059819d8016604360059883b80166116e005986768016616220059802c801b6083a006d8587801b60caa006d85f7801b61b8e006d866e801b6148a006d840a801b61022006d8053801b602be006d87d8801b60a66006d80408029200b30007002cc285400b30b49002cc277400b30a3d002cc2c4c00b303250857400e60cf600398289800e61d7e003987db800e61ea6003981bf800e606fa003985db800e611b600398373800e6124600398481800e61a5600398852800e60e320039834e800e60cca00398467800e60cc20039805e800e60cba0039832c800e61df60039801c801661632005980038016601fa0059802c801b609a2006d87e3801b6098e006d8085801b600da006f8486801be179e006f868a801be0652006f8276801be0112006f804a8430200db07190036c1a7400db06650036c198400db065d0036c196400db08db0036c22dc00db09450036c0a0400db0a450036c04b412750059807e80166000e0059834e801660cca00598330801660cba0059875f801661426005985a48016600aa0059883b8016619ba0059810d822da0073069d001cc199400730661001cc19740073037d001cc0dfc007300bb001cc19ec00730ebf001cc3edc00730f53001cc2edc007308db001cc1b9c00730f7f001cc089c00730223001cc22dc007308dd001cc0154007308df001cc1cfc00730c8b001cc134400730163001cc3f1c00730cb70263400b606f2002d846d800b60dce002d8491800b61bae002d8338800b61e2e002d883a800b6005a0039802c800e606f600398116800e604c20039880c800e6202a00398186800e6120600398852800e60e320039834e800e60cca00398330800e60cba0039832c800e61b360039801c801b61632006d8781801b6043a006d8723801b60282006d845b801b6089e006d8620801b6009209d4801cc236c00730903001cc1c640073069d001cc199400730661001cc197400730659001cc3bec00730d9b001cc133c007306e7001cc248c007310a5001cc34ac0073010d001cc41d400730343001cc19c40073050d001cc3c5c00730675001cc0de4007310ab001cc0c9c007300ff001cc00e400db03330036c3c7400db03fb0036c13b400db0d530036c363c00db10350036c230c00db00490036c2f0400db10370036c141c00db05650036c40cc00db073f0818400e612060039838c800e60d3a00398332800e60cc20039832e800e60cb2003986cd800e60ce200398207800e61ae60038802cc00b400b3035f002cc236c00b31075002cc19c400b309af002cc2b0c00b30335002cc016400db0e550036c0cc400db00670036c240c00db07190036c1a7400db06650036c198400db065d0036c196400db0b190036c302c00db0d730036c3bec00db00c1001c4019e00ce066c801cc1974007308db001cc41d400730343001cc19c40073050d001cc19d4007306e7001cc248c007310ab001cc2424007300390036c3bec00db10a50036c40cc00db08dd0036c36ac00db00ff0036c088400db004d0036c367c00db0a870036c3c342035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbd0058c02e401630fc70058c2df4016306a10058c40fc016310ab0058c3dfc0163046f0058c0204016300290058c2c4c01630b270058c41bc016307390058c28ec016300ad0058c04cc016306fd0058c1ff401630537046140206049a008180fd82a0a00b300ad002cc1b9c00b306a1002cc41bc00b30739002cc23d400b30a3b0461400e6005a0039833d800e61d7e003981be800e606fe00398136800e6115a00398311800e60c36003987db800e61ea6003985db800e600720059833f801660cda0059802c80206010200b181cb802c6094e00b18113802c6198604328040c186c010306230040c22b40103037d0040c0dfc0103026d0040c00e40103066d0040c3f1c01030bb70040c19fc0103) (ReplayFast.packedGroup 2 0x16303b30058c1074016309610058c1a74016306650058c19840163065d0058c196401630b0f0058c195401630bef0058c3d4c01630fb70058c19ec01630ebf0058c236c016306e70058c248c01630bb70058c3174016300550058c16840163037d0058c0dfc0163))))
def a11 : List (Nat × Nat) := [(22,0x1c407f833819a0c104c01f009c019), (28,0x1fe0f006703341820b104c01f009c019), (44,0xe046af2aa05041c005402480f807602f010007c032004), (51,0x3b587101fe0cd06082c413a07c), (54,0x6b104001e40e206403081600a805002480c005e020), (55,0xd621c508003fc1fa0f007203801a80c806082f813008003c81c40a004902080c0032011), (64,0x3fc1fa0c105c02c013e091), (88,0xe283fc1fa0f006703041600910380138092019), (96,0x32e07141fe0fd070037c1a80c105e01e40c20580280104078030), (104,0x70033815008003c81c40c805802a014009c04901800bc050020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65d002cc198400b30665002cc1a0c00b3069d002cc02e400b300bb002cc1c6400b30943002cc240c00b300f9002cc042c00b3067f002cc284c00b3006d002cc1ac400b306b5002cc168400b30f7f002cc092c00b30e01002cc2a0c00b3006f002cc387400b30cb9002cc300c00b3035d002cc0e1c00b30783002cc2ccc00b310a3002cc022c0d510019800180066004200198016800661f8e0019881f800660c36001981be8006606fe0019813680066007200198058800660cf60019875f800660c46001987db800661ea6001985db800660032005981998016600b200c1858c80306176a00c1805b80306049600c18700803060182010380148040e0cca0103869c8040e02060105834e804161e1207568060c19ec018305130060c3afc0183061b0060c3edc01830f530060c0df4018310ab0060c0294018300a70060c04cc018300c10082c28f4020b03250082c189c020b0e1f0082c0ce42175010384728040e0cca010383418040e0d3a0103805c8040e147a0103809680342016f0fc7005bc2ed4016f0b19005bc0c34016f067b005bc144c016f0ebf005bc3edc016f0f53005bc0dfc016f037d005bc2edc016f10ab005bc02dc020701030082c0294020b00950082c22dc020b04710082c01bc08b1010380538040e0266010380608040e0172010380688040e147a0103800e822da018304a50060c12ac018308cf0060c29340183010d0060c37540d3900b7858c802de0a2600b7875f802de176e00b78472802de0cce00b78331802de215600b781a5802de048e00b78052802de014e00b78054802de026600b7885c802de147a00b78252802de095600b78467802de149a00b78086802de1baa069c802cc0c3400b3103f002cc186c00b3067b002cc0dfc00b30f7f002cc006c00b300c1002cc362400b30059005bc0734016f02cd005bc0804016f0877005bc4224016f0883005bc2fe40f21005987e3801660cf600598289801661d7e005987db801661ea6005981bf8016606fa005985db801662156005985888016609da0059805b8016606960059812180166048e005980528016600b20103823c8040e0152010382498040e1902048a805bc2c44016f0333005bc3f1c016f067b005bc144c016f0ebf005bc3edc016f0f53005bc0dfc016f037d005bc2edc016f08e5005bc199c016f10ab005bc0414016f0115005bc0294016f0165005bc0164016f0493005bc125c016f048b005bc1154016f08d5005bc3a3c1a8900598855801660a26005980528016602660059805b80166016600598054801660156005982768016611b60059801380166169e0059831b8016616a200598587801660caa005980818016601760059841d8016601a200598274801660d3a0059845b8016617de005983328016600b20117839c8045e16be011786f883142020700a90081c42ac020704a50081c12ac020703a70081c11040207010d0081c3b5402070bef0081c229c0207106b04eb403061efe00c1819980306061a00c187e3803060cf600c18289803061d7e00c187db803061ea600c181bf8030606fa00c185db8030611ca00c1833380306215600c180608040e12e2010385888040e020a010380528040e0156010380548040e02fe0103808a8040e022e010385a78040e0206011982528046609560119846780466084e0119863380466021a0119834e804660282011983d68046613ae01198298823ea022f0493008bc122c022f0c6d021240456061a0115839a8413a020b03330082c0c34020b008b0082c413c1ae9010380548040e0266010380688040e0d3a010383328040e0cc20103832e8040e00aa0103846e8040e18da04c68068c250c01a30f270068c03e401a3010b040a403060a2600c1875f8030611ca00c1885580306069600c1812180306048e00c18052803061a9200c18099803060cca00c18341803060d3a00c1805c80306128600c187938030601f200c1808582052003708ad000dc186c0037037f000dc164c003705a1000dc097400370ccf000dc1f240037028d000dc0a540e050019801080066000600198016800660c36001981be8006606fe001981368006600720019805880066115a00198311800660cf600198589800661c4a00198126800660032001b858c8006e0102001b85428006e03f6001b82d08006e1ec2001b876c81dea00330e25000cc3ca40033030d000cc3ec40033036b000cc0a0400330fc7000cc19ec00330513000cc3afc00330fb7000cc3d4c0033037d000cc2edc003308e5000cc42ac003309df000cc0064003704ab000dc233c00370683000dc11640037048b000dc1a7400370661000dc02240037065d000dc029400370165000dc294c00370ca7000dc394c20ed001987e38006613be00198712800661e5200198186800661f62001981b5800661626001981268006605020019833d800661d7e001987db800661ea6001981bf8006606fa001985db8006601720019805e8006601760019800c8006e1206001b833f8006e00de001b80878006e1426001b809f8006e116e001b80688006e1b4e001b82d08006e02c2001b85338307a00330007000cc144c00330ebf000cc236c003306e7000cc42ac00330719000cc1a840033069d000cc22dc0033010b000cc199400330661000cc23540033065d000cc0224003300a5000cc33ec00330d15000cc02cc00330165000cc41dc0033001b000cc0064018306eb0060c24fc1e1d00b1833d802c61d7e00b187db802c61ea600b181bf802c606fa00b185db802c611b600b18373802c6124600b18855802c6099a00b181d9802c618ba00b185be802c612c200b1820e802c6094e00b1881f802c61f8e00b18186802c60d4200b1834e802c6017200b1805e802c6021e00b18332802c60cc200b1832e802c60cb200b1802a802c6161e00b1819d802c60b4200b1832a802c620ee00b185f7802c6016200c1858c80306176a00c18676803060182010387948040e11aa010380628040e1626010381268307a018b106f0062c022c00ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7190037c1a7400df06650037c198400df065d0037c196400df0efb0037c0df400df037f0037c02ec00df00bd0037c04fc00df010f0037c34ac00df067b0037c144c00df0fb70037c3d4c00df06e70037c42ac00df03330037c016400df039d0037c3dfc00df04730037c2c6c00df073f0037c1ce400df00a50037c29dc00df07fb0037c02cc00df1061063740166000e0059807e801661692093a800cc008400330003000cc00b40033061b000cc0df40033037f000cc09b400330039000cc02c40033067b000cc3afc003308ad000cc188c00330fb7000cc3d4c00330bb7000cc0de4003308e5000cc199c00330663000cc197c003310ab000cc40fc00330fc7000cc0c3400330019002cc196400b3) (ReplayFast.packedGroup 2 0xc181be8030606fe00c18001803060c3600c1825680306017600c1846d803060cda00c18695803061f6e00c187a9803060cf600c18373803061efe00c1869880306150a00c180fd8030608e600c181fd803061ec200c185f4803060e7e00c181908030606a200c184398030602c207f88037c19b400df08db0037c240c00df))))
def a12 : List (Nat × Nat) := [(12,0xff07e83c019c0c104c0138098019), (13,0x7142000fd06683041780b90580260122041), (44,0x1550100079038812406002d010007c032011), (55,0xe283f019c07c03c81c409c049016808003e019), (88,0xe283fc1e00d406703201820b003e01c009c019), (91,0x5d00e283fc1fa0f0072035019c0c806082b8130090038813803e019), (96,0x7141f80ce06082c015209f04881f00e206802c0138098019), (98,0x3811abcaa80e0040015009204101e00ec06002000f8064022004), (104,0xd6216007002000e2054024808003e019), (138,0x1c507f83f41c00c105f02ec13c09c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9af0037c271c00df0ac30037c236c00df10750037c0d0c00df06730037c167c00df06f90037c22ac00df0b150037c196400df065d0037c198400df06650037c1a7400df07190037c240c00df066d0037c0e7c00df03b70037c2c3400df06990037c2fbc00df0bb70037c0f6c00df036b0037c01bc018b03d50062c310c018b0a610062c0ed4018b09c30062c031401f303c5007cc01e401f30eff007cc3bdc01f30e01007cc0f5c01f30141007cc053c01f30361007cc06d401f30d5b03fd4031600fa00c5863184032018308e50060c199c018306630060c197c0183065b0060c26bc018309c70060c2b0c018306710060c143c018308db0060c41d401830f170060c2c54018300790060c3bfc018303d70060c0504018301b50399402c6169600b183c0802c6060200b1817b8378a00df08db0037c41d400df03430037c2c5400df06590037c197400df06610037c199400df069d0037c0e7c00df08e50037c199c00df06630037c197c00df065b0037c0edc00df0b0d0037c1a6400df0bef0037c2edc00df03db0037c0dac00df00390037c0f5c00df007d0037c0ba40789003980db800e601fe102c8016c2c54005b06590016c1974005b06610016c1994005b069d0016c1c64005b09030016c0de4005b08db0016c0ddc005b030d0016c00b400730677001cc1be400731075001cc019c00730b67001cc21e400730e55001cc181400730ded001cc01fc2075002d84d8800b6061a002d858a800b60cb2002d832e800b60cc2002d8332800b60d3a002d81cf800b611ca002d8333800b60cc6002d832f800b60cb6002d81db800b6161a002d834c800b617de002d85db800b607b6002d8855800b606fa002d81bf800b60cf6002d87a9800b61f6e002d830d800b61e62002d87e3800b61d7e002d81e5800b607aa002d805c800b60176002d8084800b6005a003981eb800e601f200398036800e6078a003987bf800e6049600398700800e6138e0039865c800e606ba003986f6800e612da00398599800e6076a00398096800e601160039849d800e6213e03c88016c2edc005b03db0016c186c005b03cb0016c3f1c005b03d50016c0424005b067b0016c1454005b0b150016c1964005b065d0016c1984005b0f310016c3edc005b0f530016c26c4005b030d0016c2394005b06670016c198c005b065f0016c196c005b0def0016c01bc005b02510016c08a4005b022b0016c32e4005b03bb0016c271c005b035d0016c2ecc005b0cc1064940066176e001980018006611ca00198855800660042001980168006606fa001981bf800660cf6001987a9800661f6e0019830d800660c46001984568006604da0019875f800660a260019800c800e60622003986f7800e6007200b1881f802c61f8e00b18170802c6016200c187d880306066600c18060803160f1600c58825803160f4a00c5814580316163200c581b28031616e600c5839e8031605f200c586f08031605ae00c580628040e020601058252804160d060105821380416021a0105801480416000a010586588029202070bb70081c0df40207037f0081c19ec02070f530081c3edc0207061b0081c3afc02070fc70081c02c40207026d0081c0c44020706230081c37bc02070fb10081c22b4020702e10081c03040207104b0081c2c640207078b0081c0a2c02070b730081c0314020707a50081c1cf4020702f90081c3784020702d70081c144c020708e50081c015402070cc30081c01bc086100c5846d80316215600c5833f80316095600c5824b80316120600c5877d80316017200c5805e803120183037d0060c0dfc0183026d0060c0c44018306230060c37bc018300b10060c3ec401830fc70060c40fc0183067b0060c3afc0183061b0060c3edc01830f530060c2edc018310ab0060c09440183021f0060c08a40183022b0060c32e401830b190060c0d74018301030060c1994018300c10082c1a74020b067f0082c240c0e31010381158040e1632010381128040e04520103810f8040e04c6010381be8040e06fe010381368040e0622010383118040e1bde010387d88040e0666010382898040e1d7e010383308040e00520103832e8040e11a2010380528040e11ba0103846f8040e003a010380538040e1f3a0e628060c3edc01830f530060c19ec018308e50060c199c018306630060c42ac018306650060c34e4018306830060c1a74018300550060c3c24018306b50060c025400ed00b187e3802c60cf600b18289802c61d7e00b1830d802c61f6e00b187a9802c6176e00b18472802c60cce00b18331802c60cbe00b1832c802c60cba00b18330802c60cca00b18341802c60d3a00b1838c802c6128600b18481802c60cfe00b18037802c6045200b1866181ac200df065d0037c198400df02e10037c40fc00df06230037c37bc00df03110037c19ec00df0ebf0037c0df400df037f0037c09b400df0fb70037c1e2c00df0f330037c0d7400df0cb90037c092c20a100398188800e61d7e00398136800e6176e0039846d800e60dce00398491800e61bae00398336800e60d0200398256800e6120600398087800e601720039838c800e60d3a00398332800e60cc20039832e800e60cb20039802a800e60676003982d0800e6045200398718800e620ee003981a8800e6055200398152800e6051a0039858c800e60992003983d2800e6000e00398676800e606ca0039866a800e613ba00398589800e6049a0c1e800cc000c00330021000cc00b40033067b000cc3afc0033037d000cc0dfc0033026d000cc22b40033061b000cc3edc00330f53000cc2edc003308db000cc1b9c00330923000cc375c00330039000cc02c4003300190037c19b400df06810037c12b400df09030037c043c00df0a130037c04fc00df07190037c10dc00df069d0037c362400df06650037c113c00df06610037c197400df06590037c3bec00df006f0060c2c4c018300c10081c2c64020700070081c03f402070ced0081c2d24020709f10081c3544020703fb0081c0c94215d) (ReplayFast.packedGroup 3 0x1075007cc0d0c01f306f9007cc19dc01f30675007cc19cc01f30bb7007cc0f6c01f30563007cc2c5401f30659007cc197401f30661007cc199401f3069d007cc0e7c01f303b7007cc2c3401f30699007cc2fbc01f300b1007cc0d7401f30e05007cc37b401f303d5007cc0ed401f301b7007cc031401f3007d007cc03fc01f31039007cc33c416e100c580db8031611b600c5883a80316068600c5878b803160ce200c5858a803160cb200c5832e803160cc200c58332803160d3a00c5838c8031607b200c586f88031611ca00c58333803160cc600c581e2803161dfe00c5877b80316043e00c584c0803160ea600c581eb803161ac60c828037c239400df06670037c198c00df065f0037c196c00df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xff81cf803fe11ca00ff8333803fe0cc600ff832f803fe0cb600ff81db803fe161a00ff834c803fe17de00ff81ec803fe1be200ff8855803fe036e00ff8632803fe018a00ff847d803fe00fa00ff8089803fe007200ff881581bd201f30ac3007cc0cd401f308e5007cc199c01f30663007cc197c01f3065b007cc26bc01f309c7007cc236c01f3) (ReplayFast.packedGroup 1 0xff846d803fe20ea00ff81a1803fe1e2e00ff8338803fe162a00ff832c803fe0cba00ff8330803fe0cca00ff834e803fe0e32))))
def a13 : List (Nat × Nat) := [(12,0x3fc19c0c104c0138098019), (22,0x7f83f419c0cd060826009c018), (28,0x6b10e201f40f20710370184060011), (55,0x38810007f83f01de0ce060826009c018), (88,0x8003fc1dc0de06a02f81760b7), (96,0x1c4080038419c0c104f02600fa07903b013805c018), (98,0x71019c0c104c01f40f206102700b8030011), (124,0x7102000ff077035019c0c104c01f409c018), (127,0x71019c0c104c01f40f206102a0138030011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff8702803fe040e00ff84c1803fe1d2600ff815b8384201f30659007cc087c01f308a9007cc3e5401f3073b007cc237c01f302e1007cc2c4401f30105007cc0c9416a5007181bc801c61286007184b0801c6164600718702801c621620071810f83e6a005b0bb70016c0de4005b00030016c2394005b06670016c198c005b065f0016c196c005b00190016c2c54005b03db0016c1964005b065d0016c1984005b06650016c1a74005b07190016c240c005b002d0038c19b400e305630038c017400e3037d0038c0dfc00e3067b0038c3d4c00e30fb70038c186c00e306230038c22b400e30f310038c0f2c00e300b90038c02ec00e30071007cc271c01f300c1007cc0f1401f3024b007cc380401f300ff007cc0f5c01f30b23007cc087c01f30103007cc0ed401f3010f007cc03e4022f0351008bc03ec022f0f95008bc0f54022f029100254043e176e010f81ed8043e0a2a010f875f8043e2156010f80538043e02ee010f80528043e1132010f80488043e0116010f81b88043e078e010f81e48043e17a6010f82cf8043e0b121062807cc3afc01f3039f007cc239401f30667007cc198c01f3065f007cc196c01f303b7007cc2c3401f30699007cc2fbc01f3093b007c404161c0201058713804161c460f2c8081c380402070c030081c3f6c02070e270796403fe07b600ff828a803fe162a00ff832c803fe0cba00ff8330803fe0cca00ff834e803fe0e3200ff8481803fe0cda00ff81ec803fe1be200ff809f803fe01fa00ff8062803fe01f200ff80a7803fe13d200ff80c1803fe034200ff8564803fe18e208fa807cc3afc01f30b15007cc239401f30667007cc198c01f3065f007cc0efc01f31085007cc388401f3032505ce4031601fa00c581b6803160e3200c58481803160cda00c580af8031602ee00c5849b803160c1600c582ab83f8a018308e50060c199c018306630060c197c0183065b0060c01c4018309c70060c00b40183005d0060c0df40183037f0060c186c018303cb0060c02ec01830b150060c19640183065d0060c198401830d390060c22b401830fb70060c3d4c0183067b0060c19940183069d0060c1c64018309030060c19b40183039f0060c0edc01830b0d0060c1a6401830bef0060c0f6401830df10060c0304018b0e8f0062c03f4018b09370062c057c00f900c1858a803060cb200c1832e803060cc200c180168030600ba00c1869c8030611ca00c18333803060cc600c1832f803060cb600c1803880306138e00c181cf80306076e00c18586803060d3200c185f780306121a00c1830d80306079600c185db8030607b600c1833d803060a2a00c1875f803061e6200c18456803060c4600c187db803061ea600c181bf803060cca00c1834e803060e3200c18481803060cda00c181bc80306215600c181eb80306164600c186f780306018200c581ea80316054a00c587a0803161a4600c5871880316077e00c584e180316077600c585df80316002200c585d980316028a0b868060c145401830ebf0060c158c018300fb0060c01f4018300a70060c04b4018301770060c029401830ce50060c22640183034b0060c0d740183037103c0401f61d7e007d866e801f619c210848038c00b400e3005d0038c188c00e30b150038c196400e3065d0038c198400e306650038c1a7400e307190038c0df400e3037f0038c186c00e303cb0038c02ec00e306970038c2edc00e303db0038c19ec00e305150038c3cc400e308ad0038c3edc00e30f530038c240c00e3066d0038c158c00e303d90038c37c400e303790038c239400e306670038c198c00e3065f0038c3dfc00e303c50038c01c400fb03d7003ec2c8c00fb0def003ec08ac00fb0f99003ec0aa400fb087d003ec1e2c00fb03d5003ec1e2400fb0e31003ec0efc00fb02df003ec042400fb0365003ec2efc00fb0689003ec201400fb017d064d401c6005a0071802e801c61efe007181e2801c60c36007181e5801c6176e007181ed801c60cf60071828a801c61d7e0071858a801c60cb20071832e801c60cc200718798801c61f6e007187a9801c60cca0071834e801c60e3200718481801c60cda007182b1801c6215600718747801c6027e00718037801c607aa00718189801c61c0a00718153801c6041200718386801c60f1a007181ad801c606ae00718018801c6100a0071865e801c6034600718052801c61032007181a5801c606ea077c8037c27bc00df018306a240176162a005d832c801760cba005d8330801760cca005d834e801760e32005d8481801760cda005d85db8017607b6005d81bc8017611ca005d8333801760cc6005d832f801760cb6005d846d8017620ea005d802e801be06f6006f8116801be1646006f8780801be00de007184e3801c6043a007186af801c61c8e007181e2801c60776007184fb80efa00df08db0037c41d400df03430037c19c400df050f0037c3c5c00df0b150037c196400df065d0037c198400df06650037c1a7400df07190037c0f6400df0df10037c00e400df00c50037c03fc00df06f50037c04ec20e5005d846d8017620ea005d81a1801760ce6005d82cf80176176e005d81ed801760ce2005d8287801760df2005d8455801760cea005d858a801760cb2005d832e801760cc2005d8332801760d3a005d838c801761206005d8336801760ac6005d81cf8017611ca005d8333801760cc6005d832f801760cb6005d81db80176161a005d834c8017617de005d81ec80176135e005d856180176138e005d819a8017600de005d807c8017606a6005d807f8017607aa005d86218017614c2005d81da801761386005d803e80176078a005d803c801761dfe005d877b801760182005d81eb8017609e6005d80a78017600e2005d80da80176140a005d83a68017600ba0e4a803ec2d6400fb1075003ec0d0c00fb0671003ec143c00fb0f17003ec19d400fb0563003ec1c6400fb0df1003ec01f40207001d0081c318c020701b50081c269c02070d950081c36bc020708390081c407c2025) (ReplayFast.packedGroup 3 0x61b0065c3d4c0197067b0065c2edc019710ab0065c0d44019700c90065c03ec019700fd0065c032c01f30071007cc1a7401f30665007cc198401f3065d007cc196401f300ff007cc03e4021f00570087c05dc021f010f008bc087c022f0e31008bc22a4022f0f95008bc1cec022f08dd008bc237c022f0369008bc2c44022f0011052a4043e1f6e010f833d8043e11b6010f83738043e1246010f85da8043e18ba010f86ae8043e1f8e010f828a8043e153e066c807fc0c4c01ff03110261403e6176e00f981bf803e60cf600f9830d803e60c4600f98456803e606fa00f98136803e601f600f9807e803e600e200f9834e803e60cca00f98330803e60cba00f981a8803e61efe00f9807c803fe176a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x710087c1a74021f06650087c1984021f065d0087c1964021f0b110087c03e4021f02a50087c1a84021f04c70087c240c021f05150087c1eb4021f0a9f0087c0294021f03710087c40f41ee900f9875f803e61c6200f98454803e611ba00f9846f803e60a2200f980048393201970f7f0065c0df40197037f0065c09b4019708ad0065c188c0197) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x36d0087c19ec021f0ebf0087c0df4021f037f0087c09b4021f08ad0087c188c021f061b0087c3edc021f0f530087c2edc021f03790087c236c021f06e70087c42ac021f) (ReplayFast.packedGroup 0 0x87c05dc021f00a70087c0c44021f))))))
def a14 : List (Nat × Nat) := [(22,0x1fe0ce060826009c04c), (46,0xe203fc1f80ce060826009c018), (55,0x3c81d00e206e0308124070030), (56,0xd620ff07c03901a80cd06403141820af04201c00c0041), (62,0x2fd1744aa811006082100a004902080bc022004), (96,0x7f833819a0c104c013805e018), (98,0x1d58d6211107e03e01c808003881a00c804902280e0060011), (101,0x1c507f83b819c0cd06082f815e0990288138092011), (124,0x5f808003c41dc0d4068033418a0c104201a00a004902080c003a011), (127,0x4041fe0ce06081c00c004e), (129,0x2000ff07e03e01c80be05802bc13e084), (130,0x2000ff07e03e01c80be05802bc11c084), (135,0x7142220ff07883b819c0cd06082f815e09e04e01a00c00580280138092011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2a8066c17a40ee100c9806480336019a0cca8065c0b842095009180cd8024602fe0091805580246141e00918564823ea00e301450038c27a400e30cdb0038c060c00e300cf05ee4002606fa000981bf80026017a000985db800260cf60009831180026115a000981368002602760009875f800260c36000987a9800260b4600098472800260cce00098331800260cbe000980658002600e20009809580026029600098048800260012010f80878049e0822012781d18049e0d62012783ab8049e17de01278587819520013037d0004c0dfc001300bd0004c19ec00130ebf0004c3d4c00130bb70004c0024024f0b9d0093c0c94024f07570093c3884024f0127009ec04f402a7014f00a9c362c02a704f300a9c0fdc02a703e900a9c282402a700af038e4053e11ca014f83338053e0cc6014f832f8053e0d66014f81d28053e0826014f85878053e0caa0bee809ec19ec027b0ebf009ec2e74027b0325009ec3884027b0341009ec3d4c027b08e5009ec199c027b0663009ec0544027b0e23009ec04f4029f0ef700a7c0e94029f041300a7c2c3c029f065505f7404f60012013d86c5804f607ee013d866d80fea024f03f90093c362c0899009185db802460cf6009180a58024606820091875f802461f6e009187a98024606fe0091885580246014e009180238024602be009180bb80246024e00918052802460122013d8045804f6027a014f88508053e02a2014f80a78054e0996015382268054e086a0153827982822029f0fb700a7c3d4c029f014f00a9c002402a7014500a9c1ebc02a70e4d00a9c267c02a7033900a9c10ec02a7037100a9c16240469014f87db8053e1ea6014f84728053e0cce014f83318053e0cbe014f82198053e1196014f821b8053e027e014f80a78182a02a30fc7008a4052e0a2a014b8288810d2027b015f009ec011c027b037d009ec0dfc027b00bb009ec3edc027b0f53009ec19ec027b0425009ec1254027b0497009ec2354027b0141009ec0024027b07af009ec261c027b060b009ec1994027b0555009ec155c027b095d034e4049e02be012780538049e0cf6012785db8049e11ca012783338049e0cc601278093804f607ee013d8588804f607f2013d819f804f60e3a013d884e80fa2027705a3009dc16ac027701ff009dc161c027710a9009dc04640277013b009ec0994027b0781009ec1dfc027b0b47009ec32841bc5013b8541804ee1c4e0e848095c19ec02570ebf0095c3edc02570f530095c168c02570bb70095c36240257021b0095c38740257011f0095c029c0257015f0095c04ec0257012b009ec049c027b05ab008c4049e0cf6012785db8049e07ee012781fc8049e024e013d838e804f6109e013d81f4804f61f8e01148095c029c025703250095c3dfc02570fb70095c3d4c0257067b0095c42ac0257012b009ec0044027b0337009ec13ec027b0505009ec1b8c027b00a5009ec2694027b061f009ec0244027b008b009ec0cbc027b0581009ec1e9c027b020b009ec0834027b0479009ec3784027b02ff0557404ee1b12013b875f804ee11ca013b8333804ee0cc6013b8855804ee0896013b846f804ee089a013b828a804ee0e3a013b8052804ee087a013b8048804ee21aa06b68095c015c0257002f0095c3dfc02570fb70095c3d4c0257067b0095c42ac025700110095c28140257083d0095c0da40257033d0095c1e9c025705770095c08340257061f0095c3784025705830095c1f1c025703750095c0be4025702ff0095c04ac0277008b009dc009c0277084503f4404ae031a012b802b804ae1f6e012b87a9804ae2156012b824a804ae1e2a04988093c3edc024f0f530093c19ec024f0bb70093c0fdc024f03e10093c0fe4024f013f0093c1c74024f060b0093c27a4024f03e90093c0da4024f0d9101fd4047e064a011f86c48047e1d7e011f82d18047e11ca011f83338047e0cc6011f832f8047e0cb6011f83f98047e022e011f81908047e15fe011f82ca8047e0232011f81ee8047e07c2011f85868047e0742011f834d8047e17de093a808cc07fc214d00718065801c60cf60071875f801c6115a00718311801c60c36007187a9801c6176e00718472801c60cce00718331801c60cbe0071832d801c606220071810f801c60e7600718084801c600e20119808080466064a011985ce80466021e011986c480466022e011981d08046607ba011981f080466161a0119849d804660d360bee808bc3afc022f0b9d008bc225c022f08e5008bc199c022f0663008bc197c022f0a21008bc0044022f1085008bc0e94022f0413008bc2c3c022f065505f74043e11ca010f83338043e0cc6010f832f8043e0822010f81d18043e0d62010f81ef8043e161e010f85108043e0caa0bee8080c3834020306270080c17bc0ee100718188801c6043e00718084801c606ca0071839d801c60196007181bf801c606fa0071805c801c60b46007185db801c60202007180388043a021307a50084c0a5c1c710101801b80406014e0101810f804060e760101833d804061d7e010181be8040606fe0101813680406115a01018311804061f6e010187a98040611b60101885580406014a01018285804060a2a01018288804060cfe010181fc80406090e0101821a8040612060101872d804061e6e0101886a8040620de0101819280406132604968038c087c00e303110038c0db400e3037f0038c0df400e300b90038c09b400e308ad0038c188c00e3061b0038c19ec00e30bb70038c024400e3008b0038c040400e300710084c1a74021306650084c1984021300630084c3dd402130b1d0084c169c021305890084c42d420990101846d804060212010180808045e0cfe0117824b8045e090e011784818045e0b12011788318045e0cd6069e8087c05dc021f012d0087c0c44021f067b0087c3afc021f037d0087c0dfc021f026d0087c188c021f0fb70087c2edc021f08db0087c043c022f0a45008bc25b4022f0903008bc0d74022f067f008bc32e4022f0515008bc2a7c0cd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16187278058612ba01618511805860172016180b48058603560161847d80586103a0161829d8200a02a706e700a9c248c02a7036b00a9c2f8c02a7066300a9c3afc02a7037f00a9c378c02a70e3300a9c37a402a705d100a9c304402a7084f00a9c3b7402a70dc300a9c1edc02a7034500a9c3a0c02a7061900a9c364c02a7014500a9c2bec02a708d100a9c198402a70abf00a9c3f741c9d0145862e8051612c20145828a80516157e0145854083df2027b0299009ec0a6c027b05c1009ec173c1bc5012b8150804ae1bf6012b8067804ae0cf2012b8104804ae06fe012b8759804ae0e02012b87b5804ae1e7a05ae8093c0a84024f02090093c089c021f0eb3079d4033e0c4600cf84568033e17e2) (ReplayFast.packedGroup 2 0xb0c1e0402c3067900b0c19ec02c30ebf00b0c3edc02c30f5300b0c1c6402c3095700b0c240c02c3067f00b0c1d8402c306e900b0c435c02c30a7700b0c2d5402c308e300b0c058402c7066100b1c197402c708d100b1c237402c70cd300b1c08cc11a5016184ab805860e32016181bf8058606fa016187ee805860d06))))
def a15 : List (Nat × Nat) := [(4,0x38a0ff077033819a0c105f02bc13c099027012403e011), (56,0x1e007d03c81c40a0049022810405a029), (72,0x1ac428208003e81e40d005401d80e004001d), (100,0xa082000f20510248114060029), (101,0x4001fa0f107703901a80cd06282c0122084), (102,0x1f00ef07483901900a8), (103,0x1c507703781a80d0067833412204e), (128,0x3e01e20ee07483901900be05802bc11c084), (132,0x4001fe0f107703a019a0b0), (135,0x1dc0de068033c18a0b0054828012204e), (139,0x11006703041580840280138092041018007402200e), (140,0x1820bc04e826411e084), (143,0x4401f00f007203381900c105802a413208f042014009c04902080c003e011), (147,0xee070837819e0c506082a412204e), (149,0xe283b81c20d406782c012204e), (157,0xff07c03b81c80d4062830417c0af04e8264108041), (158,0xee06f03741b20d4068033c11c04e), (162,0xe7e1c507c03c01980c805d02b815809e04e02000e004101f00c8060020), (165,0x1f00ce0540138082039), (167,0x55506702b009c02c), (168,0x1c507f83f41820be05d827813804e), (169,0xd5e1c508003c01c80e106e83641ac0d406783301900c105f02f01700ae056029014009e04a023011008604001bc082030), (176,0x1ac438a10007d03e01ec0ee07203781980c805f02e015c0a805302580e206a02c015809c00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf80e78003e03ae000f84758003e04e6000f82b78003e0dce000f86f58003e1246000f86eb8003e001e007585d6801d6115e00758846801d6065e0075872f801d6068a007582c4801d61486007586bf801d610c60075803a802b6014a00ad8280802b60a3e00ad828d802b60d0200ad8221802b6084200ad865980f0200eb0735003ac02b400eb00b3003ac02d400eb0161003ac059c00eb0165003ac1fdc00eb007500b4c25241625016784458059e2102016784738059e157e016787ee83a9a02cb0d7300b2c196402cb094900b2c205c0d690161832f8058611960161846f805860c2e0161835a805861316107c8007c0dfc001f037d0007c09cc001f0deb0007c0d6c001f06790007c19ec001f02510007c095c001f03570007c0dac001f0be30007c198c001f065f0007c3edc001f0f530007c1eac001f08570007c0584001f05df0007c17cc001f085f0007c058c001f000f00b2c364c02cb0a4300b2c1cd402cb0589011d4058e0a3a0163828d8058e0d660b108007c3afc001f000f00b1c029402c7107900b1c14540e21000f85f18003e0cc6000f832f8003e0166000f80078058e11960163846f8058e0c2e016387df8058e0d6a016384c5841f2001f00b30007c02a4001f0ebf0007c2f8c001f037d0007c3a44001f0b150007c2c4c001f0b110007c3ef4001f0d770007c21cc001f09d70007c2744001f000f00b1c420402c7106b00b1c3c24157d016181bf8058606fa01618139805861bd60161833c805860cf6016181288058604ae0161812d8058604ca016181ab8058606d6016185f1805860cc60161875f805861f6e016187a9805860f96016184308058620ba016182fc805860bea016185d8805860f76016186c9805861f7e01618697805860b1e0161811c805861afe0161805280586015201618059805861d220161858a80586162601618588805861f7a016186bb8058613a20161800b811da02a70dfb00a9c19e402a7020900a9c0a8402a7067b00a9c051402a7026500a9c1f4c02a7037f00a9c049c02a702b300a9c170402a7012b00a9c3d6402a702b700a9c16d402a7006500a9c3dfc02a707e100a9c0a7402a705af00a9c17ec02a705db00a9c1b7c02a707cb00a9c3ab402a70fc503d5405161bf601458093805160b820145809580516056601458150805160cf2014581048051606fe01458759805160e02014587b5816ba025702a10095c19e4025702090095c19ec0257037f0095c22b402570bf10095c0a74025702890095c0a1c02570c1d0095c09940fa5012786fd8049e05420127833c8049e0412012781af8049e0cf6012781bf8049e1bc6012780958049e024e01458311805161c2a014586758051610e20145813283a52025702a10095c19e4025702090095c19ec0257037f0095c1d74025702770095c09fc02570bf10095c1e5c0257029d0095c0994025705cf03e94049e1bf60127833c8049e04120127833d8049e0256012787e18049e04a2012786fd8049e0cf2012781048049e0542012780958049e0fa6012786f48049e1c1e0127833d8049e1f86012781118049e18b2012781ad8049e044e012781bf8049e1eb2012781ab8049e00ca012781b58049e1d7e012787bf8049e1f6e012787a98049e1dc20127809380516157e014587f5805160cc20145832e8051611a20145858d805160cb20145846e8051611be014585898051616220145828880516014a0145805580516016601458519805160dd601458587805160caa014585f78051609ce0145827581f9a024f067b0093c19e4024f0ebf0093c3d4c024f0dfb0093c0824024f02a10093c1f4c024f0de90093c3044024f0de30093c174c024f05d10093c3f0c024f02570093c2f8c024f06630093c3dfc024f07190093c240c024f012700a2c435c028b0d9300a2c19bc028b073500a2c410c1ce1012b8150804ae0cf2012b8104804ae0cf6012b81bf804ae04ca012b818d804ae1d66012b83db804ae1ed60e8a8093c1c64024f09030093c37ec024f02a10093c19e4024f02090093c19ec024f0ebf0093c3edc024f0f530093c3f0c024f07d30093c088c024f035b0093c37a4024f0e0f0093c3044024f0c590093c19b4024f067f0093c1454024f0cbd0052401961bf600658150801960cf200658104801960cf6006585f1801960cc60065875f801961efe006587db801961ea6006581bf8019606fa0065809580196019e006580938019604ca0065812d8019604ae0065812880196044600658115801960f1a006583e9801961dc2006581ad80196027a006581928019617e2006580e880196039e006580eb8019603b200658475801960eba00658139801960ae2006582b7801960dce006584918019600ca014586f1805161c66014586f48051602a6014582e780516160a0145860880516109e0145876e8051620b6014583db80516068a014581b1805161d060145830c805161b26014580a280586010a0161855f805860e32016184ab8058612060161833f805860cda016184a783f7a010b0a810042c2b8c010b008507bb4019611d600658373801961246006583ae80196063e006586fd801960f1a006583e980196027a006581928019606ae006587a9801960cf20065833d8019606fe006581aa801961d720065815a801960b82006582e2801960b860065814f8019619ea006583c0801961a4a006584308019606ce006582ff8019602c20065862e8019612c2006585be801961fa20065855f8019614de006584828019621ae00658330801961be20065832e8019611a2006583458019611ba0065846f80196124a006584b1801960e3600658279801961d1a006580328326202c3078100b0c0dfc02c3037d00b0c09cc02c3075d00b0c23ac02c3067900b0c19ec02c30ebf00b0c3edc02c30f5300b0c058402c70abf00b1c29bc02c7066100b1c197402c708d100b1c2c6c02c7065900b1c237402c708df00b1c28e402c70b1500b1c144402c7051b00b1c3d9402c7107900b1c1a3402c700af00b1c322c119d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x67b003ac0df400eb037f003ac003c00eb026b003ac09b400eb0679003ac16dc00eb0209003ac0a8400eb05b9003ac1e6c00eb0317003ac2c1400eb0265003ac307400eb0323003ac182400eb035d003ac0c6c00eb0259003ac095400eb0271003ac2fc400eb0b01003ac3f9400eb0353003ac2f8c00eb0663003ac3afc00eb0f7f003ac3d4c00eb0883003ac15ec00eb01c9003ac15f400eb0a4b003ac0dac00eb06d7003ac2ec400eb0d93003ac019400eb0661003ac235400eb0a81003ac197400eb0659003ac237c00eb0b13003ac2c4400eb00270681401960cf20065833d801961d7e006587db801961ea60065855f801961fba0065838c80196120600658336801960cfe00658337801960a2a006585ed80196034e00a48007c0a84001f06790007c0824001f067b0007c0dfc001f0dfb0007c003c00cb08ef0032c1e3c00cb078d0032c099400cb0c1d0032c3acc00cb07010032c1e5c00cb02930032c3dac00cb05af0032c3a1c00cb02790032c305c00cb07ab0032c0a140539000f80328003e06d6000f86fd8003e0542000f833c8003e0412000f833d8003e17c6000f83318003e1d7e000f87bf8003e1f6e000f87a98003e06fe000f81be8003e024e000f82da8003e056a000f81598003e056e000f82e08003e0b8a000f82e18003e0256000f87ac8003e028a000f81328003e04b6000f812b8003e04a2000f81138003e0446000f83e98003e1802000f80a98003e064a000f85f88003e03a2) (ReplayFast.packedGroup 0 0xeb))))
def a16 : List (Nat × Nat) := [(7,0x38a0e106a033c12204e), (50,0x65d0e283f81f80f806603200dc05e02a013807c03c), (58,0xe2838419e0c604e024411604e), (66,0x32e02e815c0ac04f02700dc03e01e00c806000e), (177,0x5fa056027008203d), (178,0x31b04b815c0a804f02600dc03e01b80c002e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b80fd805ee0666017b833e805ee2156017b81be805ee1f6e017b874b805ee0006017b85d5805ee176e017b84a1805ee0c0e017b8330805ee0956017b832e805ee0cb2017b80bd805f604e2017d82b5805f61f62017d858f805f6095a017d84ec805f603460db880bdc3dfc02f7000300bdc181c02f7045900bdc2eac02f7066100bdc2edc02f70fb700bdc3d4c02f7024d00bdc07ec02f7067d00bdc3afc02f710ab00bdc0dfc02f705af00bdc2fdc02f705b700bdc1dec02f7077700bdc0cac02f7017900bdc167c02f705a100bdc168c02f70ab100bdc11f402f70a4700bdc2e9c02f7107900bdc02d41569017982d8805e6049a01798188805e603f601798115805e6147e017987f7805e6010201798134805e61fe20179844283b5a02ef079500bbc39fc02ef088300bbc168c1831017581ae805d60cf201758115805d606fe017587ac805d60546017580ba805de02a6017780b9805de02de01778092805de158a01778475816ba02df037f00b7c19e402df022b00b7c054c02df02a300b7c19ec02df0fc900b7c0c4402df016f00bbc043c02ef070100bbc094c02ef0a1100bbc1e0402ef05eb06f0405d60546017581ae805d60cf201758115805d606fe017587ac805d60cf6017581be805d61be601758173805d6156601758139805d604de0175855d805d617e20175812a805d604be0175812c805d604ce01758092805d61ee20175873783dba024b037f0092c0df4024b01750092c02fc024b00b90092c1274024b04a30092c0494080101758095805d60cde01758481805d620de01758204805d60c0e04048095c278402570b130095c19640257065d0095c198402570abf0095c23e41285010f81bf8043e0bc2010f86f98043e0546010f833c8043e0456010f833d8043e17e2010f82d78043e0532010f814d8043e0256010f82f68043e1bc2010f83b88043e0bee010f8087805d604ce072280b9c075402e701fb00b9c30c402e707e100b9c0a6402e7029b00b9c307402e7057300b9c15f417cd0171874b805c61ed201718578805c611f2094280b7c08ac02df02a300b7c1e2402df015300b7c1e8402df025f00b7c099c02df071500b7c043c02df0eb300b7c1c0402df0f3f00b7c1e5c02df029900b7c18a402df057300b7c1cc402df07430318405b606a6016d8562805b615fa016d87e7805b616fa016d849c83f4202d30afb00b4c234402d3066100b4c2afc02d30fdd07274059e116a0167857f81dca02c30ae700b0c1c6402c30b6500b0c29e402c3055300b0c234402c3089103544054e05460a9c80a2c16a4028b022300a2c3eec028b05af00a2c178c1a81012b81be804ae06fe012b8137804ae0b62012b833c804ae0cf6012b87e6804ae1d96012b8115804ae0546012b85bf804ae14b6012b82fb83782024f06e70093c248c024f066d0093c2734024f0d2b04b1402b60e3200ad84a1802b6120600ad8336802b60cfe00ad828a83d5a00eb037d003ac0dfc00eb026f003ac0d4c00eb0679003ac19ec00eb0ebf003ac3d4c00eb0abf003ac3f7400eb0719003ac254c00eb0955003ac2b9c00eb0943003ac240c00eb066d003ac19fc00eb066f003ac2c9c00eb017f003ac066c00eb01a7054b4003e0cf2000f833d8003e1d7e000f87bf8003e1ea6000f81bf8003e06fa000f81048003e0542000f8007801d60b62007582d9801d606a6007587f2801d604d600758136801d604e2007582db801d60b7200758580801d61eb2007585f8801d60f3600758304801d604aa0075812c801d604ca0075818d801d6062e007581ae801d6183a007583cb801d6064600758056801d6160a0075803a8049e0ae6012785f38049e17f6012783188049e1106012782bd8049e0bbe01278093804ae10b2012b85d8804ae004e012b855f804ae00ca012b857c82582004f06610013c2354004f0a810013c1974004f06590013c237c004f0b130013c2c44004f00270681402b6054200ad81bf802b606fa00ad8007802b604e200ad85f8802b60cf200ad8104802b60cf600ad82db802b60b7200ad83cd802b604ca00ad83cb802b6158a00ad8373802b6124600ad86eb802b60c1200ad81ae802b6062e00ad818d802b604b200ad812f802b604d600ad8136802b61eb200ad8580802b604de00ad82dd802b60b7a00ad87f2802b606a600ad82d9802b61d7e00ad87bf802b61f6e00ad87a9802b61aca00ad875a802b6111200ad8756802b60dba00ad85fc802b616c600ad830c802b6148600ad8056804ae15fa012b8095805160a020145828f805160a36014583408051608860145821080516196603c08095c19ec025706790095c0dfc02570b630095c186402570a430095c1cd402570fb70095c3d4c0257037d0095c3fa4025700650330402b60e6a00ad8373802b6124600ad81bf802b606fa00ad84b0802b6137600ad855f802b60a3e00ad833083fa200eb02a1003ac0dfc00eb037d003ac003c00eb0271003ac2fc400eb0679003ac082400eb067b003ac16dc00eb05b9003ac1e6c00eb0265003ac1e5c00eb0321003ac307400eb0323003ac182400eb035d003ac0c5c00eb031b003ac096400eb025f003ac095400eb0ac5003ac1b9c00eb0923003ac09ac00eb026d003ac3d6400eb0b01003ac16f400eb0fe5003ac0d4c00eb05b3003ac3afc00eb0f7f003ac3edc00eb0f53003ac2c1400eb00750056c2fe4015b0be70056c3064015b08670056c049c015b00ad0095c0dac02570afd0095c292c02570c5d0095c258402570b7d0095c3f44025709bb0095c1b7c025705150095c2afc025709050095c17fc025706010095c0294025706610095c37c402570bb10095c066c025708d10095c1a2c025708d50095c321412c5012785f18049e0cc6012786c98049e1dbe0aac8056c19ec015b0b050056c19e4015b0ebf0056c3edc015b0f530056c0194015b06610056c1974015b06590056c2374015b0b130056c2c44015b0b150056c1444015b10790056c360c015b00ab0056c234c015b0e610056c1d5411a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10ab00bec074c02fb056b00bec09c402fb08eb00bec1c5402fb0f5900bec0c4402fb024d00bec05ec02fb0bf300bec32e402fb078100bec1dfc02fb0f4500bec0dd402fb017d00c1c198403070abf00c1c259c1285017d81b8805f60dce017d87d2805f606fa017d81bf805f6017e017d8303805f61d7e017d832e805f611a2017d832c805f61e8e017d858a805f60a26017d80be8060e11b2018383878060e0962018386dc8060e0ac6018380cd8060e03460183841a8060e014a0183834f8060e05ee0a4880bec23dc02fb090300bec19fc02fb066d00bec2c7c02fb0db900bec068c13b1017b8188805ee049a017b83bf805ee06ea017b83c0805ee06e2017b81bf805ee0456017b8392805ee0e2a) (ReplayFast.packedGroup 2 0xbec0df402fb037f00bec08ac02fb01fb00bec3a0402fb070100bec0a8c02fb067d00bec2a1402fb00bf00bec181c02fb08eb00bec3d6402fb018300bec37bc02f9018380b88060e127a0183863b812ca02fb037d00bec0dfc02fb022b00bec07ec02fb0e8100bec1c0402fb02a300bec19f402fb0a8500bec02fc02fb))))
def a17 : List (Nat × Nat) := [(7,0x1c5070833c12204e), (19,0xcb80ba05702b013c09c01f00c004000c), (58,0x65d0e283f81f80f807003541980c802f013807c03c), (86,0x1ac41f80f8070010407c03b01800a804001d), (135,0x7141f80f1074837819e0cc064024410804e), (146,0x35787141fc0e0066032013c05f), (147,0x1abc1fc0fc03e01bc0c802f), (149,0x6af0e283801980c804f01fc0be054), (162,0xd4066032018a0c105d02b815a091), (169,0x3c41dc0e50678314160091), (176,0x35899782fc0ba05701fc0fa06f03501900bc041), (179,0xf807803a41c80c806082c0148088), (180,0x35787141fc0cc06402b80e206f), (182,0x38a0fe07803801aa0cc06402b80de05f), (183,0x38a0ff07883b81bc0cf066032012204e), (184,0xe283f81c00ce06603200be04e), (185,0x1dc0de068033c18a0c1058027c12204e), (186,0xe283c419e0cc06402440be04e), (187,0x6c034018a0c1058028013609704a024411c084), (188,0x3fc1f00f107203781b00d5066030417009f04d824408202f), (189,0x1c507f83c41dc0e006f03381980c8060827c12204e), (190,0x7141e20e406f03301900c104f824410a05f), (193,0xd5e1c507f038019c0cc064017c0a8048)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x971006dc28fc01b706a5006dc1a8c01b70b61006dc162c01b70595006dc347401b706ad006dc193c01b706db006dc1af401b706bb006dc1b0401b7064d006dc1b0c01b70649006dc1b2401b70643006dc1b2c01b70647006dc1b3401b7064b006dc038401b706ab035c4035e045600d780fd8035e062200d781268035e116200d7875f8035e06a600d781998035e06fe00d780998035e0c2600d7840a8035e01b600d7808e8035e01ae00e5855f803960cc200e5832e8039611a200e5832c80396183e00e5864880396162200e582c8803960b4600e5876b8039603960c34806dc02d401b70def006dc0c4401b7024d006dc1e0401b7022b006dc07ec01b708b1006dc238c01b70683006dc036c01cb02ef0072c2ea401cb0ec30072c21ac187500db84718036e0d0600db822b8036e026600db805a8036e045600db80fd8036e062200db81268036e116200db875f8036e1bde00db81bf8036e0b6e00db824f8036e1ffe00db80bc8036e0a2a00db86648036e1fa600db82d0830ea01af0719006bc240c01af011b006bc044401af0c33059a4034e02fa00d380598034e1bde00d68059c0df40167037f0059c08ac016701fb0059c3a04016707010059c0a8c0167067d0059c2a14016700bf0059c181c01670ebf0059c42ac016703510059c3d64016700b30069c3d4c01a70fb70069c3a5c01a704a50069c2bc401a710d70069c3e4c01a70ba70069c41e401a701330069c249c21b100b38115802ce03f600b381bf802ce1d0200b38380802ce054600b3833e802ce150a00b38303802ce215600b3853a802ce03a600b38192802ce06a200b38475802ce0dce00b382b5802ce0e2a00b38199802ce1eb200b38069802ce128600b3862a802ce0d4200b3822d802ce096600b3855f802ce1be200b38372802ce012e00b38330802ce0cba00b3832c802ce1e8e00b3806c802ce01b600b380598039601d600e5862680396165a0816806dc3afc01b71079006dc029401b70ef1006dc142c08fd00d98475803660dce00d981bf803661eb200d9835080366120600d981158036603f600d98740803660e0200d98151803660cfa00d98542803660c0e00d982598036614ea00d980e9803660ae200d981be8036604e200d981bd803661f3e00d987d180366035a00d982d280366179200d986198036615ea00d987d080366174a0eb08069c08ac01a701fb0069c0dfc01a70e810069c1c0401a702a30069c19f401a70a850069c3afc01a70a750069c074c01a703250069c0d4401a708eb0069c1b9c01a705710069c0df401a702710069c3d6401a700d3006cc169401b30bc9006cc0c6401b30af5006cc2e9401b300d9006dc3e8c01b705ad006dc180c01b70ff9006dc39ac01b70fa10703403660cfa00d98598803660cc600d987a4803660c0e00d981be8036601b200db82318036e0e4e00db82298036e087200db80468340201b3037d006cc0dfc01b300bf006cc181c01b3067d006cc42ac01b308eb006cc416401b300d9006dc04cc01b700e3006dc029401b705110216403660c0e00d9833e8036611d600d981bf8036606fa00d9869a803660c2600d981ab8036601b200db843f8036e01b600e581dc803961a0203bc806dc42ac01b70a27006dc41e401b70903006dc03ac01b7066f006dc056c01c900d380fd8034e06fe00d387408034e0cfa00d385428034e0c0e00d384678034e06fa00d3805f8034e1d7e00d3853a8034e03a600d381928034e0e0200d381a88034e11d600d383738034e0ada00d382b88034e04e200d3818f8034e0e2a00d385988034e0cc600d3832f8034e0cb600d387cf8034e1e8a00d3806d8034e0b5a00d380c08034e01a60185869a806160c26018587fd8061606b6018583e78061607da018580868270a01a706e70069c248c01a701350069c038c01a7066f0069c315c01a70c610069c0f4401a709030069c2cec01a710450069c039401a703f10069c034c030b08c106fe4038e026a00e380d48038e012e00e380ad8038e120200e384d48038e01ca00e38071806161006018580698061601aa018582978061616ca08c280c0c0df40303037f00c0c02fc0303060700c0c2cc40303066300c0c2344030306b500c0c118c030303c300c0c11740303045f00c0c19840303065900c0c043403030df100c0c2afc0303081500c0c1c6403030f0900c0c04d4030306e505544036e06fa00db81bf8036e017e00db83038036e0cfa00db875f8036e215600db87ff8036e035200db809a8036e030200db80cf8036e030a00db82b08036e030e00db806d8062e11a2018b82318062e08be018b83308062e01860abe806dc046c01b70ebf006dc062401b70b83006dc31cc01b70369006dc036c03170dc500c5c03940317015b0222406260dce01898491806260cfe01898630806261a560189804b833fa030f013500c3c1b9c030f092300c3c19b4030f09cd00c3c1184030f0b3b00c3c025c030f00e500c3c26a4030f00d5047e406160dce0185849180616030e0185833680616139a018582308061616760185804b8200201af017d006bc08ac01af01fb006bc0dfc01af0e81006bc1c0401af02a3006bc19f401af0a85006bc181c01af0ebf006bc23ac01af06e7006bc248c01af0dd7006bc29d401af01d3006bc0c9401af0351006bc0df401af0271006bc3d6401af0311006bc093401af0bf3006bc05ec01af0cb9006bc1e0401af077f006bc3d1401af0fa5006bc0dc401af0375006bc061401af0ffd006bc04d401af019f006bc061c01af0681006bc19b401af0461006bc0eac01af03cf006bc270401af0b3b006bc312401af0655006bc039401af00e3006bc136c01af0bef006bc035c0e09018788558061e1a160187808d8061e0cfe0187822f8061e0f860187859d8061e01b600e480c2c1b9c030b067d00c2c3e94030b060700c2c42ac030b03cd00c2c3154030b06a100c2c1c3c030b045b00c2c12c4030b0df100c2c36e4030b0b2f00c2c0674030b01a300c2c0394030b09d900c2c034c18f5) (ReplayFast.packedGroup 3 0xc490070c2c4401c303230070c263c0d0100db81158036e03f600db81888036e049a00db84588036e1e5600db81978036e1bde00db83bf8036e06ea00db875f8036e06fe00db82db8036e066600db85988036e0cc600db80408036e147e00db860f8036e1e9200db85ae8036e1ffe00db80bc8036e187e0460806bc0c4401af063d006bc0dfc01af0f59006bc37bc01af022b006bc07ec01af0715006bc2fdc01af05af006bc16dc01af024d006bc1dec01af0777006bc05dc01af02a3006bc05ec01af10ab006bc0d4401af032b006bc334401af08b1006bc3afc01af05bb006bc16cc01af05b1006bc035c01b700a5006dc0d1c01b704f7006dc13ec01b704fd006dc13fc01b70fef006dc09a401b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24d006dc1dec01b70777006dc05dc01b70351006dc0cac01b70def006dc0c4401b70781006dc0dc401b70cd1006dc22c401b70ebf006dc2b1401b706e7006dc248c01b70dd7006dc16e401b705bb006dc2cc401b70663006dc3cac01b700db0070c169401c305a10070c168c01c30f490070c3b6401c30b150070c3f6401c3072b0070c1e4c01c3) (ReplayFast.packedGroup 0 0x6dc0dfc01b7022b006dc07ec01b70715006dc2fdc01b705af006dc16dc01b7))))
def a18 : List (Nat × Nat) := [(89,0x7141fc0f107203301900c104f824410a05e), (105,0x38a0f107203781980c8060827c122085), (107,0x1c507f83c41c80de066032018209f048821010006102f012007c030), (108,0xe283f81e20e4066032018209f0488214102060), (109,0xe283fc1e20e406f03301900c104f82441080800308178090031), (113,0xd5e16106702000fe06402f01500a004f026810405e00e), (196,0x1abc2fc0fe07c01f40f0064030815008202f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb833f803ae1eb60ff28054c06ec015303530054c3afc0153035d0054c0cac015303210054c2cc4015306630054c197c0153065b0054c2afc015307190054c240c0153037f0054c3b6401530b5d0054c19fc015300eb0054c2c9c015300a90088c066c02230ae10088c4084022309c30088c2cd4173100eb80dd803ae157e00eb838c803ae120600eb8598803ae0cc600eb81be803ae011a00eb8044803ae0cde00eb835a803ae05a200eb832c803ae175600eb8588803ae1fee0b148026c01340f3900e5832c80396167200e5869980396015200a48070c07ec01c30e810070c1dec01c3017703bb4035e045600d780fd8035e062200d781268035e116200d787728035e06fe00d781a78035e0c3600d781548035e150a00d783f183e52002f022b000bc07ec002f0311000bc0934002f08b1000bc3b94002f037f000bc035c002f00db000bc005c01c3034f0070c0aa401c30a850070c1f8c1f2900db86f68036e049a00db80fd8036e1dca00db81bf8036e045600db83ae8036e055e00db85fb8036e1cde00db86c08036e1cfe077a800bc035c002f0ded000bc3b94002f037f000bc0df4002f0017006dc09cc01a5001787728005e06fe001787ac8005e12860017855f8005e0cc20017832e8005e0cb2001787f58005e01ae001786f68005e0456001780fd8005e0622001781268005e11620017875f8005e0b5e001785fb8005e1cf60017871b8005e0bba001785598005e0e4a001784478005e1b02001783bd8005e1eaa001785888005e0e5a001784348005e0dce001781b58005e05d2001788558005e1d2e001781978005e1e4a001783508005e11a2001780a28005e0b96001784d68005e1e8e001780448005e11be001785408005e1bc6001785878005e1a1a001786818005e03da0017832a8005e0d0a0017800b8036e075e0bee806bc08ac01af01fb006bc0c4401af024d006bc22c401af0ee5006bc0dfc01af037d006bc3f9401af026b006bc09b401af0271006bc16dc01af05bd006bc09bc01af0ecd006bc39cc01af0bf7006bc37bc01af05a3006bc3d0c01af0c2b006bc30b401af0af7006bc434c01af0661006bc3fbc01af0ec5006bc0c8401af086b006bc0cac01af09b3006bc197401af072d006bc13d401af08dd006bc237c01af0087006bc3af401af0339006bc189c1295004381158010e03f6004381888010e049a004384588010e1bde004385fb8010e06fe004382d78010e1eb2004386688010e0ef6004381958010e008600d787668035e1ce600d782d18035e1e8600d786158035e185a00d788698035e0cc200d787f78035e1d8a00d781908035e10d600d785588035e136600d7832e8035e148e00d783968035e09ea00d7846e8035e1d7a08de8021c0dfc00870f590021c37bc0087022b0021c07ec008707150021c2fdc008705af0021c16dc0087024d0021c1dec008707770021c05dc008702a30021c05ec008710ab0021c0cbc00870cd10021c0c44008708b10021c2b14008706e70021c16e4008705bb0021c035c008700a10021c3f54008701bb0021c06fc00870043006dc036c01c305a50070c168c01c30fa50070c117c01c30fd30070c3b241dad00db81158036e03f600db81888036e049a00db84588036e1d7e00db87f78036e010200db84b88036e147e00db82508036e091a00db82308036e07de00db82218036e002e00db80268340a008701fb0021c093400870fd50021c08ac008703110021c22c4008700a10021c0cbc0087077f0021c0dd4008707810021c2b14008706e70021c0dfc00870f590021c0df4008706070021c02ec008700db0021c3fbc008700810021c28fc008704910021c3e94008708690021c11ac0087066d0021c1124008702ef0021c0d9c00870b3b0021c376c008704850021c010c123100db81268036e062200db85628036e0dce00db81bf8036e0b7200db82dd8036e0b4a00db82d18036e1f4a00db82348036e1fa600db876483b5a01af037f006bc08ac01af01fb006bc1c5401af0bf7006bc16bc01af05b7006bc093401af077b006bc1ddc01af0177006bc0a8c01af10ab006bc0d4401af032f006bc37bc01af0cd1006bc0c4401af08b1006bc3afc01af05b9006bc16ec01af05b1006bc2cc401af00d7006dc181c01b700db0070c2ac401c300e10072c164401cb03470072c169401cb05a10072c168c01cb0ed90072c214c01cb07930072c0c8c01cb00e50075c3f6401d7072b0075c3ffc01d701310075c04cc01d700a50075c3cac01d70b150075c22e4162100e582b480396156200e5830380396215600e5875f8039603f600e583318039606fe00e581be803961fea00e58769803961e9200e58768803960d6a00e5802a811a201c3022b0070c07ec01c303110070c093401c308b10070c37bc01c30cd10070c0dfc01c305af0070c2ac401c30f590070c1c5401c30bf70070c16dc01c3077b0070c1ddc01c301770070c0a8c01c3017b0070c42ac01c3032b0070c3afc01c303530070c16cc01c305b10070c2cc401c306630070c0df401c30fef0070c020401c309710070c28fc01c30d1d0070c3fc401c308530070c2d7401c3086b0070c3d2401c300a50070c38f401c300b50070c04cc01c30c3b0070c2994157d00db81bf8036e03f600db838a8036e17ee00db82d78036e0b6e00db81268036e0ef600db83bb8036e02ee00db81a88036e0efe00db81ba8036e19a200db83c08036e116200db875f8036e0b3e00db86648036e20da00db88698036e05de00db84b88036e147e00db87ff8036e1dae00db80cf8036e08d200db81f28036e1de6046a806bc0dfc01af022b006bc07ec01af0715006bc2fdc01af05af006bc16dc01af024d006bc1dec01af0777006bc05dc01af0351006bc37bc01af0cd1006bc0c4401af0781006bc22c401af0ebf006bc036c01af00d70070c2ac401c3059f0070c332401c3106d0070c434c01c302ef0070c25c401c30a3f0070c3ffc01c30ed70070c04c401c304570070c10e401c303e30070c327c0785) (ReplayFast.packedGroup 3 0x6630054c197c015301630054c3afc015305c90054c0d740153022b0054c07ec0153037f0054c30c401530d8d0054c1bfc0153032b0054c0c84015306610054c2afc015307190054c240c01530f590054c250c01530bf70054c0df401530abb0054c2bd4015302690054c16bc01530e5d0054c1aa4015305990054c16b4015303530054c16dc0153066d0054c06ec015300a90055c30b4015710d30055c2a840157086b0055c0294015700ab0057c02d4015f019b0057c02bc01d70ecb0075c309c01d7075f0075c382c01d708650075c0dc401d7030b0075c0c1c01d707c70075c2edc01d70e3d0075c27d401d703690075c299401d70ce9023d402be015e00eb84a1803ae037600eb838c803ae1206))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa987ac802a60cc200a9855f802a6128600a980dd802a60a3e00a982d1802a61d7e00a98598802a60cc600a980fd802a606da00a98191802a60e2a00a982d7802a6185600a981a9802a60b6e00a98616802a603b600a983a0802a61e9200a980fb802a6164e00a98099802a602fe00a980cd802a6015200ab806182c8a01530ee50054c2cc40153) (ReplayFast.packedGroup 0 0xa98772802a606fe00a982b6802a617ce00a982be802a60af600a985fd802a61d6e))))
def a19 : List (Nat × Nat) := [(11,0x1fe0f1060827c122060), (33,0xe283fc1e20e406f03301900c104f824410805e), (38,0x4b00d803b01800bc05a00c), (84,0x63507883901be0cc064030415c09f04c824411a08603e81e408203e), (107,0x1fe0f1066830413e091), (109,0x3fc1e20d4064830413e091), (112,0x3781b00d0062830417c0b004f825012208e), (114,0x2fc034016009f04e026012208e040010407c03c018008002c008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e7008dc178402370b4d008dc237402370265008dc178c02370c79008dc237c023704f3008dc16240237009f008dc097c02370255008dc3afc0237037b008dc0df402370273008dc177402370f79008dc044402370d87008dc046c023b0305008ec0c0c023b0bdf008ec085c18d1011b81b58046e0cba011b81bf8046e0bce011b82f08046e169a011b846e8046e013a011b804f8046e1566011b83738046e1246011b83118046e0c42011b81be8046e0bba011b82ed8046e0c4a011b87e88046e18c2011b87bd8046e0702011b80a08046e0672011b88638046e1722011b84f58128a022305890088c0994022302590088c097c022302550088c0c64022303110088c0c5402230f7b0088c085c02230d6b0088c25d410b100b58310802d60c4600b5855f802d60cc200b58469802d606fe00b581be802d604e600b58137802d604aa00b5812c802d604ce00b5805a80446013e0111818880446063a01118116804460cba0111832c80446015e011182f2804460bce01118559804461d46011186a18044618ee011180888046e1cca011b84688046e0ede011b882c8046e17ee011b830c8046e215a011b886982142022303110088c2acc022306e70088c248c022303190088c3184022303150088c2734022302670088c096402230ebf0088c08b40223037b0088c19640223037f0088c1784022305e70088c0df40223026f0088c09cc022306230088c188402230c030088c1c8402230cbf0088c434c02230be70088c2c54022300550088c128c02230b830088c237c0223020f05c7402d60cc200b5832e802d60cb200b5804c802d6011a00b5804b802d6012600b58589802d611aa00b58468802d611a600b5860184322015f06230057c1884015f037f0057c0df4015f00bf0057c02e4015f068d0467402a6016a00a98772802a606fe00a98311802a60c4200a987ac802a606fa00a98137802a604e600a981b0802a6045600a981b6802a60cc200a985a1802a61a7e00a9838c802a6128600a98481802a6015200af86e4802be015e01118336804460a3e011180888046e0632011b85918046e0cfe011b87a58046e06d6011b80a98046e1756011b80ac8046e02ae0e788088c3b94022306610088c2d0c022307190088c240c022300b50088c19b40223051f0088c02bc0223037f0088c188c022306210088c3d64022309430088c0df40223026f0088c02a402230dc90088c34fc022302730088c2fdc022305e10088c179c022303610088c2f8c022306630088c3afc022301fb0088c08ac02230abb0088c223c022307250088c0d44022301db0088c2eac0223036b0088c29fc022300eb0088c19fc02230abd0088c145402230f4b0088c04cc022300a50088c19bc0223024d0088c37b4022302e90088c38dc0223014507a4403ae0b4a00eb87d4803ae0f66062e805ac3b94016b037f005ac0df4016b0273005ac2fdc016b0623005ac1884016b0f59005ac1794016b05e3005ac09bc016b05db005ac07ec016b022b005ac16b4016b0f55005ac0c54016b0e69005ac1f24016b10af005ac1c94016b00ab005ac1744016b01f1005ac2a64016b0249005ac1cd4210d00af8772802be06fe00af81be802be04e600af85fb802be0c4600af8310802be1eb200af82f2802be0bc600af8137802be0bba00af82ed802be03f600af81a5802be015e00b582d6802d61eaa00b5818a802d61cd200b583e4802d6215e00b58757802d615ae00b586fc834a2015f0ee50057c1984015f0b430057c1c64015f09030057c0dfc015f06230057c1884015f0f590057c250c015f037d0057c09bc015f00a90057c3724015f09550057c09cc015f0bf70057c1794015f05e10057c07ec015f066d0057c02d4015f0ba30057c02bc01d7067f0075c169401d7031903c3402d6069600b58772802d60cc200b585a1802d60e3200b58481802d606fe00b581be802d604e600b585fb802d604de00b58311802d60c4200b582ee802d617c600b580fd802d606da00b583bb802d61c6e00b58757802d610d200b58354802d6011a00b58337802d60af200b583b4802d6164600b583bf802d605d201448057c1984015f0ebf0057c2f8c015f037d0057c37b4015f0de50057c19bc015f0bab0057c0234015f00930057c1aa4015f0ea10057c1964015f0b150057c2c3c015f10ad0057c3fdc0e2500a98772802a60cc200a985a1802a60e3200a98481802a606fe00a981be802a604e600a985fb802a60c4600a98310802a61eb200a982f3802a60bc600a98137802a60bba00a985f1802a60cc600a980fd802a6045600a98869802a61d3200a98337802a61d3a00a9874d802a61d1200a98336802a6015200af81a5802be011a00af8520802be1cde00af8354802be1cfa00af84bb802be18f200af86a781da2015305a30054c198401530ee50054c2afc015307190054c240c0153037f0054c3d640153056d0054c2fdc015301fb0054c0df40153067f0054c02a4015f05690057c0774015f0c7f0057c0704015f0c2b0057c1e64015f026f0057c1ed4015f05bf0612402a61dca00a980fd802a606fe00a982b6802a617ee00a98869802a60b4600a98115802a617ce00a982bd802a6015200af8124802be171a00af87af802be1bfe00af80e182da201530ee50054c0dfc0153056d0054c2f9c015305790054c2fec015301fb0054c2fdc015310d30054c168c0153022b0054c02a4015f07770057c093c015f02550057c0904015f024d0057c381c015f00ab0057c16bc015f0d710057c30b410b900ab82ed802ae0bba00ab8392802ae111e07cc8054c2fec015305150054c3b940153037f0054c3d64015306610054c2afc015309430054c06ec0153051f0054c07ec0153056d0054c2fdc015310d30054c3afc015307190054c240c01530b310054c198c01530fdd0054c0df40153035d0054c02a40157026f0055c179c015705e10055c34fc01570ded0055c379401570f4f0055c19bc01570bab0055c3d2401570f910055c345c01570f4b0055c056c08a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf38481803ce1df600f3851b803ce01e60159856f805660e32015980af805661fd60159848980566143204a28091c0dfc0247037d0091c09cc02470bed0091c0c940247008b0091c027c024702650091c099c0247025f0091c095402470ebf0091c0dec024706230091c1884024703610091c0c4c02470a830091c047402470f750091c1cb402470c7d0091c2d0c0247012300acc1c6402b3095700acc258402b3090300acc1bb402b3066d00acc297c02b30cdf03414047604ca011d812c8047604be011d812a804760b12011d808e805660262015982c080566042a015985f3805660aea02368098c1e9c0263023b0098c15dc0263057f05f3404760432011d8181835aa0237065d008dc0dfc0237) (ReplayFast.packedGroup 2 0x3ce0cba00f3832c803ce06fe00f381be803ce04e600f3858d803ce17d600f3858c803ce17da00f382f3803ce0bc200f38469803ce169a00f3846e803ce162600f3804c803ce013e00f3875f803ce06f600f38559803ce0dce00f38491803ce0c4600f38310803ce06c200f386c3803ce024600f38337803ce1fa200f38630803ce15e2))))
def a20 : List (Nat × Nat) := [(84,0x31a83c41ca0c104f824411a041), (85,0x4001fc0f107283141600ae), (87,0x35807141ca055), (90,0x1ac038a101078839418209f030810407e036), (117,0x10007c83941c00d40640314182098), (121,0x18d038a101078039418209e047810407e036), (136,0xe284041e20ef07503041760b7057823808203a), (141,0xc681c508083941820bb05b82bc11c07e02080fc07402e), (142,0x4041fe0c105d82dc15e08f0420104074036), (152,0x3b817c0bc05d82c81600af055023c10803a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37b0046c0284011b00a30046c06bc011b01b30046c06c4011b01ad0046c395c011b09430046c3f3c011b070f0046c2afc011b0feb0046c1984011b00690046c2344011b10530046c01ac011b071f0046c181c011b00bf0046c03b4011b08cf0046c12bc011b03a90046c1054011b06690046c37c4011b0b0f0046c1b9c011b01830046c1954011b06a10046c2fbc011b10550495401ae11c2006b824e801ae097e006b8373801ae0172006b805d801ae01de006b84b5801ae1be2006b8350801ae127a10548034c087c00d30abb0034c37fc2165000782898001e065a000781938001e1156000781be8001e06fe000781c08001e21560007875f8001e02f200078003801a6093a006984a1801a60832006981d7801a6017a0069855f801a6161e00698330801a60caa0069832e801a617de00698797801a6123e00698485801a6014e00698052801a606960069804c801a6011a0069804b801a6012600698589801a60e5a00698233801a6090600698766801a60b4e00698868801a60b12006982cf801a60b5e00698601801a61a960069885682142000f01790003c144c000f08ab0003c0dfc000f037d0003c3afc000f00f10003c0484000f01130003c04bc000f012d0003c01a4000f034b0003c027c000f00990003c0234000f00970003c024c000f0b130003c01ac000f00bd0003c2b4c000f090b0003c001c0267010b0099c13b4026703250099c247c026707e50099c1f4402670b110099c302c02670f090099c0c8c0267032b0099c16ac02670abf0099c30d402670bff0840401ae11c6006b8455801ae06fa006b875f801ae119e006b8341801ae0912006b822b801ae08f6006b8346801ae0cc2006b8868801ae1e12006b832e801ae1a26006b84d5801ae000a10768034c04cc00d308ab0034c0df400d3037f0034c0e0400d310ab0034c3afc00d301350034c029400d300b90034c01a400d7006b07a64044e0242011380788044e1d7e011384218044e0226015782d68055e0b52015782d58055e09420157821f8055e15aa0b10809ac0484026b00f1009ac0c9c026b08ab009ac0df4026b037f009ac0e04026b10ab009ac3afc026b0133009ac04d402af00a500abc3cbc02af006900abc01ac02af065d00abc3d3402af066100abc02f402af00bb00abc2afc02af0f0900abc247c02af09a900abc29ec02af015704ae4044e0242011384708044e06f2011384558044e06fe011381be8044e1d7e0113869a8044e0c26011384218044e06ae011380868044e06b6011384678044e093e011383468044e0b4a0113838c8044e1b6a011384818044e0226017b8336805ee0df6017b85d78425202f308ab00bcc0df402f3037f00bcc0e0402f310ab00bcc0de402f30ebf00bcc181c02f300bf00bcc03b402f308cf00bcc19a402f3093d00bcc05e402f70a9b00bdc2c4402f705ab00bdc05ec02fb017d00bfc04cc02ff0a0700bfc36c402ff0d3500bfc184c02ff090300bfc0d5c02ff010d00bfc0d6c02ff066d00bfc1bec02ff067f00bfc169402ff0baf084a405ee1156017b81be805ee06fe017b81c0805ee2156017b805f805ee0c0e017b8467805ee0cd2017b849e805ee02f2017b854d805ee1622017b82d5805ee06f2017b875f805ee013e017b8046805ee0126017b80bd805fe157e017f846a805fe0132017f884b805fe219e107e80bec03b402fb08ab00bec0df402fb037f00bec02fc02fb071f00bec2dbc02fb051300bec0c9c02fb038100bec42ac02fb0ebf00bec029402fb0f2f00bec197402fb066100bec2afc02fb0f0900bec056c02fb091f00bec04d402fb09a900bec2aa402fb015704ae405ee01da017b8784805ee02b6017b8096824aa02f308ab00bcc181c02f3051300bcc0cb402f3032700bcc0df402f3037f00bcc0e0402f310ab00bcc3afc02f3094300bcc0ea402f3041500bcc2afc02f30b0f00bcc198402f3065500bcc197402f30bef00bcc3cbc02f3092b00bcc029c02f300a500bcc0d2c02f3009900bcc023402f3009700bcc024c02f30b1300bcc235402f308d100bcc234c02f30ecd00bcc169c02f310d100bcc162402f3059f00bcc300c02f305af00bcc352c02f310ad04284057e0a26015f84558057e06fe015f81be8057e04e2015f86f28057e2156015f86f68057e1cda015f81ae8057e04e6015f84568057e0eba015f875f8057e1ea6015f87db8057e1d2e015f80018057e1ed2015f80528057e1286015f83038057e0266015f84678057e02b6015f807a8057e1af6015f805982c6202b70927086c40566115a015983ae805660cc20159835480566157e01598046805660e32015983378240a024708ad0091c1d74024708eb0091c3c2402470efb0091c2afc0247066f0091c023411a9011b84558046e04ce011b88698046e0e8e011b81bf8046e06fa011b81328046e04b2011b812f8046e04aa011b85418046e061e011b808d8048e1c02012387138048e0c4e0123870f8048e0eba012381388048e1dba012386f68048e045e077a808dc09cc0237026f008dc42bc02370cbf008dc360402370ded008dc214402370be7008dc16140237077b008dc352c0237022f0693403ce0cba00f3832c803ce11a600f3804d803ce013e00f3875f803ce06f600f381bf803ce0bc200f382f3803ce0c4600f38310803ce162600f3858d803ce012a00f38045803ce013200f385a6803ce11ba00f380798046e0236012387ba8048e16860123869f8048e0e32012384ab8048e1646012384818048e06da012383378048e202a012386c38048e06260123833f8048e0e5a012382b18048e1e4e012384c28048e0912012387eb8079a01e7065d0079c196401e70b130079c026401e7008b0079c2c6c01e708d30079c099401e702590079c095401e7037f0079c0df401e702730079c188c01e706210079c177401e70bed0079c2fac01e700f30091c0db40247031d0091c0c44024703150091c2c8c0247076f0091c2afc02470a9d0091c3dd4024702190091c162402470d6b0091c25d410b1) (ReplayFast.packedGroup 3 0x70708614026606fe009981be80266017e0099805c81272012f037f004bc0df4012f071f004bc02ec0939007b8330801ee11a2007b832e801ee11ba007b8469801ee0cb2007b8589801ee1ae6007b8752801ee1316007b803d830ea012702ef03164014e09660053830381302002b00e9000ac011c002b071f000ac2dbc002b00ed000ac13cc002b00150029c202400a7080b0029c154400a70b650029c035400a7014d0029c039c00a70bcd0029c137400a7005303844023616de008d848f802360e3e008d81be8023601da008d833e802360142008d882a802361b4a008d8489841da000f08ab0003c0df4000f037f0003c0e04000f03270003c1dbc000f06570003c0de4000f0ebf0003c001c011b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd8336802f60df600bd8820802f61f0200bd8531802f6212a00bd85c0802f6093a00bd82e1802f6058a0de2805dc1fd401770817005dc156c0177003f05dc402e61d7e00b9833f802e6158200b981bb83042014707f90051c240c01470a290051c04fc158100a1827a80286135a00a186f880286126a00a1852c8028614d206ee804fc1464013f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbd80a0802f606ca00bd81b6802f61f6e00bd87a9802f60cf600bd81bf802f606ce00bd80a3802f61d3e00bd80a4802f60dce00bd8350802f6120600bd833f802f60172) (ReplayFast.packedGroup 0 0x2f602ba00bd81b4802f60286))))))
def a21 : List (Nat × Nat) := [(3,0xba00e0066032018207f0278104032011), (10,0x381955038a11103901b80bc04f02680e006002d014804401c008), (41,0x7141fc0e006603200fc060), (52,0x8003f41f20f106803141820af), (53,0xe006703301900c503f818009e04c02280f806002f010006402200e), (61,0x19701c00ba05b02b815009e04c01b80c004f01f00e0060004), (70,0x1d58e065f82aa071419c0c1040817809e04d01800bc040011), (73,0x4001fe0f907283141700b7), (75,0x38a0e006603200ca060), (76,0x38a0e006603200c0055), (79,0x65c067831418204e02080f405c01e), (80,0x38184e826c0ba05b01c80e206f032013807c03c01d80e006e02e), (81,0x3ab1c0c2e00ec06e03041000710370140092030), (92,0x3b583c01d80dc06081e0082030), (93,0x35784b81c006e03681900c003e01800bc05200e), (94,0x1c50b803801820a803881b80da06b034818009c029), (121,0x6340e284041ca0c104f010407e036), (141,0x8083fc1820b7057827c11c041), (145,0x2e8155438a0fe05d021408203f), (172,0x32f18d438a0fe05d021408203f), (173,0xd6216004001fc0c20540280134040019), (175,0xba00df060827c10a07f027010407c019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3c8008c004c0023051d0008c00bc002300570008c2cf4002300df0500400160cba0005832c8001600c20005858c800160cf60005804d8001621ae000581a5800161d7e000587a98001606fe000581be8001604d600058136800160b6e000582de800160b76000582dc8001604de0005801f8001611be00058594800160ece0005858880016002200058024800161c360005846e8001610ba00058575800160eea0005827980016162a0005827680016000a0025831d800960d4e00258357800960d7e0025832080096004a008784698021e163a00878043802261d8200898045802260112008f807a8023e123a008f80178362a0117010b0045c03ec19d9008982518022618b60089846780226176e00898555802261c320089834680226093e0089825080226043e0089865782582004b065d0012c1964004b00610012c2c64004b034b0012c0df4004b037f0012c09bc004b0e1b0012c2374004b0b150012c0014004b08df0012c13cc004b085d0012c2fb4004b0de70012c2c44004b00110012c16ec004b05bd0012c09b4004b026b0012c19ec004b009d0012c026c004b10d70012c3afc004b0fb70012c167c004b0e270012c1864004b06c50012c0994004b02570012c087c004b06c70012c18f4004b06450012c194c004b06510012c009401130b130044c3dd40113008b0044c2afc011309610044c266401130cb5062d40096000a002581bf800960b72002582db8009606fa002581368009604d6002585628009606a60025833d800961d7e002587a980096160200258760800960eda002583ac800961b160025836780096005e00258012802261c820089864f8022618da008981688128a0093065d0024c1964009300610024c00fc00930b290024c2c440093037f0024c0df40093026d0024c09ac00930b190024c19ec0093009d0024c026c009310d70024c3edc009308d10024c292400930b1b0024c2fd4009310d30024c2c5400930ecd0024c011c009304ed0024c32540093035d0024c0b4400930a9b0024c2b4c0945003f81be800fe06fe003f8137800fe0b7a003f82db800fe04da003f8135800fe0cba003f832c800fe00c2003f858c800fe0cf6003f804e800fe0136003f886b800fe0696003f87db800fe067e003f86c4800fe1c2e003f883b800fe15d6003f8468800fe1492003f858d800fe162a003f8766800fe17ea003f8002800fe007e0049864a80126208e004981ae8012605a200498276801261536004985698128a007f067b001fc0224007f037d001fc0dfc007f026f001fc09b4007f026b001fc16cc007f034b001fc3afc007f0f53001fc2354007f0c5f001fc4164007f0abf001fc2edc007f0deb001fc0b44007f0719001fc255c007f0717001fc1dec007f0903001fc28bc007f032b001fc19fc007f003f0024c04e400930ae10024c01240f5d0061832e801860cb2006181a5801861ea60061833d8018606fe006181be801861efe006185f88018611a2006185248018616360061804480186011e006180fd801861ee200618869801860b66006181358018604da0061858a80186006e006181988018609da00618030802561b120095811180256012a00a5882c8029605a200a583bb802960ef600a5842d802961db200a580e481e4a012b0223004ac3624012b0f71004ac16c4012b01fb004ac167c012b0589004ac3254012b10cd004ac0b44012b01e5004ac3984012b096f004ac35a4012b02a3004ac3b1c0db1006187b880186158a006183738018612460061833d8018617e2006180fd8018621a6006187668018606fa006181bf8018604de006182dd801860b7a006181368018604d60061804480186013a0061886b8018606960061875f801861f6e006187a980186008e006182c480186192a0061830c8018606ba006181688018616c600618767801861d86006185f380186160e00618630801860ef2006180868018606560061848a8018606a2006182d3801861d76006182bd82122008f034b0023c4164008f0ed70023c0b440eed003782dc800de0b7a003780fd800de162200378648800de0b5600378444800de18ea0ed6800ec1964003b0349000ec42ac003b051b000ec1c1c003b08df000ec2c44003b0223000ec0804003b01cb000ec3054003b0c0f000ec30d4003b0d6702d7400360cd2000d83328003611b6000d847580036158a000d85598003614d6000d833d80036012a000d8288800361d7e000d87db800361ea6000d81bf80036003a000d8006800de125e0037807e800de173a00378053800de008e00378052800de0a020a088006c0074001b06610006c1974001b06590006c0254001b05110006c3afc001b034f0006c03dc001b05af0006c039c001b0b110006c0034006f0635001bc1fcc006f0a91001bc0c8c006f1049001bc2c54006f0c0d001bc161c1f15000d8330800360cba000d832c800361622000d82d580036069e000d82d780036012a000d8288800361d7e000d805380036004a000d801b80036008e000d803080036014a000d8783800361b7a000d8280800360a06000d828c80036161e000d846a800360caa000d85f780036001a00e9801e803a609a600e9831f803a604ea00e98074803b6064200ed8002803b6209200ed858a803b6181a00ed80f5803b60b0e00ed83b2803b6215200ed808c803b60fae00ed813d803b60b9e029c8074c197401d306590074c0d0401d3033b0074c202401d30b950074c0ce401d30a470074c167c01d3023f0074c162401d302370074c0cac01d301e30074c1fac1629003d84a0800f620ca07088006c24a4001b000d001ec00f4143900e7828e8039e002600e780528039e014e07ee806ac2c4c01ab0b15006ac30241c5100bf82a2802fe161e00bf832a802fe17de00bf8486802fe0eae00bf823a802fe162600bf81248385a017b0369005ec050c017b0141005ec04dc017b0365005ec0df4017b0fb7005ec3d4c017b0a51005ec0db4017b067b005ec02f4017f0bb9005fc2274017f0669005fc3e04119d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1383848004e18420013800980096153600258418800960a720025801a80096104a0025809481ec20027037f0009c0df40027002f0009c00fc002700250009c1d74002702730009c315c002700130024c087c1c7d003f801f801260cde004986028012612060718801fc3fb4007f003f0024c12b4009304c90024c304c009306210024c3814009303130709400fe0b5a003f8186800fe1f8e003f8848800fe0862003f810d838fa005f0c070017c26f4005f0fc704df40096194600258009800960c420025870d80096162e002584dc800961f8a0c128009c315c002702eb0009c21ec002704290009c3f140855001180098004609da0011828e800460022002586478009615260025806e8009600b6) (ReplayFast.packedGroup 0 0x4e1bbe001383ce8004e09ca001382838004e067a0013802f8004e0abe))))
def a22 : List (Nat × Nat) := [(2,0x6340e2835419e0c1050021009c03f), (6,0x6ae0e283040e204e01780a403e011), (8,0x9a04502080c005a0290100074032011), (9,0x2e907142c012c06082f813809004702000fc06c02e014009c04d025812007e03c01800b405002000e8064028011007803000c004), (14,0x2fc0314182091042013808203d), (23,0x2aa871415c07e03e018009c02e), (27,0xba00d5062830413e098048810405e01c), (30,0x155007003001780a40480200088030014004), (35,0x1aa0cf06603201820ba056028013e098047010407e02f), (48,0x31a071419e0c1048821009c03f), (69,0x3081240820300168074032011), (94,0xe285c01c00c105401c40dc06d034818009c029), (95,0x5d007c039019e0c105682100f0073009004401e004), (106,0x2e8035019e0c105f021003c018), (115,0x2000a004d02080f8070030010007402200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2172 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2172 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2172 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2172 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2172 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2172 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2172 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2172 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2172 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2172 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2172 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2172 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2172 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2172 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2172 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2172 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2172 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2172 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2172 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2172 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2172 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2172 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2172 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2172 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2172 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2172 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2172 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2172 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2172 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2172 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2172 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2172 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2172 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2172 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2172 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2172 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2172 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2172 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2172 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2172 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2172 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2172 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2172 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2172 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2172 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2172 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2172 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2172 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2172 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2172 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2172 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2172 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2172 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2172 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2172 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2172 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2172 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2172 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2172 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2172 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2172 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2172 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2172 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2172 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2172 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2172 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2172 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2172 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2172 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2172 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2172 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2172 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2172 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2172 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2172 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2172 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2172 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2172 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2172 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2172 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2172 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2172 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2172 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2172 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2172 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2172 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2172 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2172 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2172 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2172 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2172 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2172 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2172 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2172 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2172 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2172 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2172 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2172 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2172 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2172 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2172 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2172 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2172 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2172 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2172 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2172 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2172 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2172 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2172 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2172 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2172 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2172 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2172 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2172 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2172 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2172 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2172 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2172 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2172 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2172 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2172 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2172 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2172 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2172 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2172 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2172 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2172 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2172 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2172 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2172 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2172 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2172 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2172 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2172 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2172 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2172 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2172 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2172 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2172 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2172 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2172 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2172 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2172 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2172 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2172 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2172 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2172 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2172 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2172 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2172 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2172 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2172 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2172 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2172 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2172 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2172 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2172 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2172 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2172 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2172 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2172 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 57, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2172 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10361) : outRef i%2≠0 → outRef i/2<2172 ∧ newAt (outRef i/2)=i := by
  by_cases he0_81 : i<5184
  · by_cases he0_40 : i<2560
    · by_cases he0_20 : i<1280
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
          · by_cases he15_17 : i<1088
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
            · by_cases he17_18 : i<1152
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · by_cases he18_19 : i<1216
                · have h := routePg18 ⟨i-1152,by omega⟩
                  rw [show 1152+(i-1152)=i by omega] at h
                  exact h
                · have h := routePg19 ⟨i-1216,by omega⟩
                  rw [show 1216+(i-1216)=i by omega] at h
                  exact h
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
            · by_cases he22_23 : i<1472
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
              · by_cases he28_29 : i<1856
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
        · by_cases he30_35 : i<2240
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
              · by_cases he38_39 : i<2496
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
                · have h := routePg39 ⟨i-2496,by omega⟩
                  rw [show 2496+(i-2496)=i by omega] at h
                  exact h
    · by_cases he40_60 : i<3840
      · by_cases he40_50 : i<3200
        · by_cases he40_45 : i<2880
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
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
        · by_cases he50_55 : i<3520
          · by_cases he50_52 : i<3328
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
            · by_cases he52_53 : i<3392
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
      · by_cases he60_70 : i<4480
        · by_cases he60_65 : i<4160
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
        · by_cases he70_75 : i<4800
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
          · by_cases he75_78 : i<4992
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
  · by_cases he81_121 : i<7744
    · by_cases he81_101 : i<6464
      · by_cases he81_91 : i<5824
        · by_cases he81_86 : i<5504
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
        · by_cases he91_96 : i<6144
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
      · by_cases he101_111 : i<7104
        · by_cases he101_106 : i<6784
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
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
        · by_cases he111_116 : i<7424
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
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
    · by_cases he121_141 : i<9024
      · by_cases he121_131 : i<8384
        · by_cases he121_126 : i<8064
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
        · by_cases he131_136 : i<8704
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
      · by_cases he141_151 : i<9664
        · by_cases he141_146 : i<9344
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10361 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10361 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10361 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10361 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10361 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10361 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10361 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10361 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10361 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10361 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10361 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10361 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10361 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10361 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10361 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10361 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10361 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10361 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10361 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10361 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10361 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10361 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10361 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10361 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10361 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10361 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10361 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10361 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10361 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10361 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10361 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10361 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10361 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 60, newAt (2112+i.val)<10361 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2172) : newAt i<10361 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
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
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
