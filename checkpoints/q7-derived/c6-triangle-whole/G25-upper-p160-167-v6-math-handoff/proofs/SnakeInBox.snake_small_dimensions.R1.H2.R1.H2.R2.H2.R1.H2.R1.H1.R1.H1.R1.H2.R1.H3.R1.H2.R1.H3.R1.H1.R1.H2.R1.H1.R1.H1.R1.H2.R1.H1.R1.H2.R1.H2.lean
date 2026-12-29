import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xaae2aaeaa8ea94aa0148d3f3cfd33f30fd73f34fd93f38fd651356525d8d443588eaad306cc2d4b86aaca9f9167aa82a91aa403960e552d40e512d20e4d2d1458c205456820208051573f987bf2ea4d69396077b395c44e0e1430428287be16381d60d8057e113c12c110834f0c142f7 else (if page < 2 then 0x702dc0f7362b08ab31668599d67359d9be9abb6acbaaeaab2aaa2a9851894616d65b534e5d3944e593a56a75a964e553a34a5d2964a91a374a5129c4a8129f4044e9a6d0cd8e6a31a2a68b1a1f6ca5a246a0da1d15945a76d1d9d76ca2aa50e81a470e75a3faa903140c42a266696abe else 0x842a6c6841e6c59a460797f4e6367f49fd098b1fcf8f2e0f792c24ad92b00017efe3c87eea3c58f11fb88616058884a05b8842211836a18e7b9a17e85f5edf832a0c98312071819e0628185ed57b51f8c7e25f877e19f856459917ac36b0cac2aaceaaf6aabac26acdaad2aaaaa69784)) else (if page < 4 then 0x8d6a359a5ae353a482356a52a2036b95b666db5b70866a199a3ca8efa3b6114844e93c8442938820207fa3b28e3a389fdb7f6a9097f5e90167159cd67319ca959a56e9d0256295927c495b2832926d7285cf17295e8d7a75e817a292e560457b56828c363248cbe67e8c1e6f199766cd else (if page < 5 then 0xa7829e3a85a9e1a796a18a79ea1aa882a1fa12a84ca16284ba16a9c89f6e7e4a6be7da9f9e7979d627579d7a97e9c5a728a59e7159c926a99aa26aea4ce9b5a5c6588a5d69cb94b653d94b295c94d699894e6538a6de485923e484a4ba924920a92792329a8a49a35c8d523588d5e91d else 0x4be11fc47dd1af4634e3738b8e2c38a4e28381cdcc289c6a91a7869d1a0a8dd6679d7575c9d567549d3974d5d2173cdce17365ccd7301ca671e9c337071c106ff5bea6f2db9468e58665b895a056194814e9d2e84a99175443102d3674c662fd8a20264c85d16ac4610c5c21205ee9df))) else (if page < 9 then (if page < 7 then 0x8e2e0f883d60cd832e0c88309fbd7e89f8d7e2df887cb5f0a7b9dedb7e41ecd6f21c9e74c52e74b9517166f99bd7029bdf041d7e34e2d7485b59281587910b5fd91055b85104440d59c566d59943f50f7416104e06fc122ad2eb48ad12b4068159e75c0d701503940d4d193424ca5312 else (if page < 8 then 0xacbeb2d01061ec7de67efa510c20a592932a47dffe3745509478442e893ea1ca50e60da3f68fca3ee9f1a7b64c2a50293d8f8290d8f7e3dea6a68f9a3e28f7a6aa997a64dec39486509a0a25149c0247091667bd91966938dee39d984239398328128e5660a9e927a17cae6008e49f09 else 0x698d4ef5f2d64e6d3a122848d365acedb4f519000397a40aaa4da0b482829a50094016583d4134d5d20c5cfdc6b6e85bdd6f79b2072d5c937249c026ee5bb869fdd1a7345cd001a5a1a7525d4fa299b08a0957439ee561875c5d66ad1eb41acf6b39ace2b37acd6b34acceb32acc6b30)) else (if page < 11 then (if page < 10 then 0x87a2980107a04e7fc5fdf846dfe596fe5c39e0600da25689986e1f7c808664d992a6df523df488b9d3a1ad1567259a90c95a2e36a4dda35f19897e79ea56ca4e4039a49b1d7a96e452b4a8a6aa6131c81acf95897b2cd1e8fa662287a403a76366f585125c853adeff4dd5488547146a else 0x9be9f7d66557d65f28528013d0ac432c4090abc2ab104d6c8606581b131550d148053a8699f227bae2c3a166011803e0108db61309516543951e3bd97168a784da12fa2aa8aca1cdf567b3a02380d202e989616f82de245990a24785ae173a019c11a2529d28fbe0076fba4cfa5161e7) else (if page < 12 then 0x700d74158454156871ba2466919b70e9bfe6969b9a6e9166c30bd6a508321327d292127f066c27c327196da512970d136a42a16ad4b0cc463a124a7a3d27879711ec4a10a1419105f197f161f0838e66f94167b69ed5f6f82ade9da08e81e7da23bf79669918f55b75546d28553d94fc else 0xacfd0a3241978572cdcdc45ad16a7eadc696ce8ea4722274267ddb4d240e3a221ae4e2ad0e0e802200a371fc8bda395b526e5640d7b1e0bc85d50a244b490574aab469fadf391165b3b9dc64fb91164f397025c28dd22c57d39ca96e94e934ef13584835414686db216a013594839c6a)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x270c1fb682d37c103128e1f5d6a98bfa103a5e02bd8095fc35972037743c61329acc8099823a69072455742601c429948b14dd48a43293a60e4525c60250bf96e975f10945080ac10d6435138a782573b4de1b5b782e1408961b379ffe35d8ee5c1e7fde83f745a25444c1c80431cea5 else (if page < 15 then 0x103855e2325270895836a8fd5bd86da122b3a56369828629221492e3a6869123f9de0c2711ca76cca9f953b017e9fc15fe5cadf4c61296bb9cd676b80e969c48d5bce16aa37d51705247288180a67ce96106d77c445517705958109789b4c72150ad104523a4df5286085d36f2ee4e83 else 0xa64a6bf4435c365599f063fdd00784d4fdd145d0e04e716413f7a1d09af12925ff17c80b3e08d42a99835925d189e09c7c92aa4be6d6a7e050893470242749a7dd9ec02240fd51753c8a294fec5178be4a1f984060f86b438e4e2a38fc862412d04c368202c5c75fb2894142f589dd2c)) else (if page < 18 then (if page < 17 then 0xf7214b3fe22938a1e28d3fed923275a7ee8a462857668fe83fea3653fd98f4648143f66521b5790d7229c3d4859125cff84a208a814ddbc8b865ae78127c8869de3d7d6ddff2241e0677f9d7c4e160158d8a0d463ca0db604580268a14daa25a3f845c14e914b129960205327b26568 else 0x7739e2596b28900ed688f4a1d291536d5e535d28888dd965f48fd0ce42ea14f7a0d26a5ad92151070bb76445fdc449a0ed594d22594f18ff63f939f97c536d7534fe289edd0338d8e30714184d034807448c4870601c5381f216c20e01db67fa125e99de024855cffc7f19eea4015008) else (if page < 19 then 0x4a2d94265346606cce6659999e9c54dd536553a25ca2b57567ff1ff659c5d1540923fc60ae3847101bcc7418547149679b77054d344c615f55a97f08ad5b577696b3c70f69ec847900289d94c272a809201c937a21b121313bd42a30c054e49bc545486d4a5431454b49682c058bdd90 else 0x91cddef77b5eb99f3a96e9c5297a748dd22a7aa96fa5ee9a3a6ce755961698ca7a4c369f710235686b497eda2bca1d571c42e49079f026165ac0feb5f09c844ade68a515e53e80ed7f99991c598c18e7694c93a4a85648344ba82d492d4fa7a1983d03514dd4dd1fbe6b495857611290))) else (if page < 23 then (if page < 21 then 0x40121ac527c86d01ec0a872855ee10a1f0f56bcffe5a923cda5b56a77cf62a24dedc8b3fa5e627935eaea86e294998a0227609e718b11ebc9be1ea9a219d85792e42c7a8a1047ada7227a7a9e48b0a9588ada537852631e852a9e6a8659c79239df19e824fa7afa9909d1e68ea45e5be else (if page < 22 then 0x717630a84fe7bf947c17d7295b3c58ed4d4835dc4a54628f69719940643d95165499416511949803194b653960760b90d9794e6299b0d62a55855497b295355591369731d35d730d1a5acad29e608900f7d66271883121c8dd453e436e4f981e8530109809c42d00af50980d5021923c else 0x7735d624dcd3830af0cd18ad137060ecb038f08c26a0a5efe8f69e7549142cb5b69ad35a8e9147d2d28066ed83fa0b22756d460bf83017243f717b021e1d2b4dfd0c00af9bc370ee7ba716dbcd10817e99f05c5a8fc57b974664f25afce9479f15b20235e9a5b151b974b550542846b2)) else (if page < 25 then (if page < 24 then 0x796df7b807854a6701e6b79a94115048b01776c10000094d25b7c04e8bd1289515166ea4b64c75b24d6f650d92c664d9246496928712654002cd0cd74fcfef649e5e65e706a292000eb719d10e71a1e995869eb353054b893014a649952674a2926690aa460910992e506a4448a85112 else 0x3efa2b39f5442b48f94948ac1fb142d50da3f610c41ef5f628bf57468008fc40191d6c7e9579b40a50218949faa40a124644c925140aa3a53fb9113400c079946cff30a760827741d99719a2998a0ddd29ba417c5da9562834595b787923d3f297f13ff677748d1922715117e80d87c0) else (if page < 26 then 0x402486e4018ff5134593093d100d779e1d73f4a44802394198d99c3c402a3fa872644654d1fb33f456587ca4fe1761d00b96a900c6099000219d90e64a8fed3fc0fe372450017c0995063b4078102135c84658f10b52286788e28b3f25e3c3f21155497cff163d92a825ad02e3f1d489 else 0xad31e647999e0e3f2c0fb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x77d2b85ae16b85795ab855112b8578e4e041746b858a5cfefae1593bae16b859b045d2506993c6518ff348be2d58a924993f05f177ccab85794cfca8e690ae54190ac0ab1941ae14fcb3ff244f4d5eb854d6cff9ae140014dc5e3a5300fd33f20fd07d11f2835d14f3400d4203f49002 else (if page < 2 then 0x4d694917a4eb85ae1548a3eed354ae16b8564feb855fe9b76ae16b8590fab85ae16398ae16b85ae16b85ae14fc652f9e48ae16b85ae16b855e1ab85427ab85ae157434d4eb853f24fc47ca54245992b85ae15522790941d548eb85553d24503590bd78e1359497c407ae16b85769d6cc else 0xae15e9879f9e327799d9e7f0eb85ae16b857831ee46e022ae7b7409814fab853f3eb85366e14c78fc422ae16b853f46b854dbeb85ae16b85ae16b85ae16b855cd2b85ae1642f4dbab85ae16b856522b8542aeb85ae15deb3ef193d034852d7952b857a92b85ae16b8580b6b855c91945)) else (if page < 4 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae1409bae16b857a3ab85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b858ea1c75ae1522e6dfeb857905720ae16b85ae15ff5ae16b85ae16b85ae16b8514b8fc5ae16b85ae16b85ae16b856512b85 else (if page < 5 then 0xae16b85ae16b85ae16b85ae16b8548ceb85ae16b85ae16b85ae16b85ae16b854966b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b8548aeb85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b858a12b85))) else (if page < 9 then (if page < 7 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else (if page < 8 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b8591e6b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85)) else (if page < 11 then (if page < 10 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85) else (if page < 12 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else (if page < 15 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85)) else (if page < 18 then (if page < 17 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85) else (if page < 19 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85))) else (if page < 23 then (if page < 21 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else (if page < 22 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b8558deb85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85)) else (if page < 25 then (if page < 24 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae140fbae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85) else (if page < 26 then 0xae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85ae16b85 else 0xae16b85ae1554eae16b85)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0xa084de8212fa084b682129a0847e800c0040010407c03c01c00c204082031010c081040720218203901880860408203d010c101e80c40430204101f8086080fc0620218203f01e8087f810407e02ffe04101f80dff810407e03b8203f01d80be080fc0760379d84be740ba01f00f0076032015006a740ba03d00f807803b019006aec0f603b015cdc25f3708fdb81dc06e0279784b65e1299684a7b01780ac017ac05a02b005eb01d80b4057d80b405600bd602f01680aef01680ac017d80bc05a02bce037017809f7017809c00f9c06e029013ee029013801ef014809c00fb80bc05202781030810404384082021008e102080840338408202100ee1020808403f0404201f008c101f808403f7404201d006f601f00d802ec8084032009ae03700f805e080c40420119e02f00f803e780bc01e0079e02f007802e780bc02200f9a02d00e8036680b401a0059a02d0088036680b401a00b9202900c8026480a4022009,0xb180b020aec0ad60ac00aaa0a460a1709e809ba098b095d092e090008d208a408760848081a07ec07d60772070e06df06c906b30684066e06580642061505e705b9058c055e0531050404d604a9047b044e042103f403c503970369033b030d02df02b102830256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 2 then (0x1f40f606b02dff03e81ec0b7fc0fa07b035de42e3790a0ff03b815c06fe40ee05701bf903b819c06ffc0f207701bff03c81dc0af710a7dc42837109bdc425f71096dc4253fc0de04f017f1037813c05ffc0e206f027f1037819c09ff40da04d016ed032813405bc40da04d016fd03881b405bf40e206d026f1036819409bb40d604d016fd03681ac05be40d2049014f10348124053e40e2069014f903881a4093a40ca049014f10348194053e40d2067014f1034819c053840b2051010ff02f813c03ffc0be05b027fd02e813403bf40ba055026f902c8154093e40b2057024f10288134093c40c2051027f1028813c093c40a204f026d102781340934e03701780a004f025011801d9e05f027803f3c0de05f027ef027812c08f9e05f028813e9a12db604f025802f5816c09e04b9e04d025802f5813c09a04ba484b6c8144092009b204902280268a109ca04d02481168213b,0xa990a6b0a3d0a0f09f909e309b509870959092b08fd08e708d108bb08a5088f0879084b081d07ef07c1079307650737070906db06ad067f0651062305f505c70599056b053d050f04e104b304850457042903fb03cd039f03710343031502e702b90255022601f701c9019a01840156012800fa00cc00b60088005a004400160000) else (0xbb05782ac117d60af05682aebc15a0ab045dd82bc15a0abf107482c4153d20a905382279c15e0a7043f382dc15e0a7b7057829c10f6e0a9053821f9c15e0a9053d782a414e087bf04f826c12fb60bb04d822f6c17609d04ded827c13a09bbb04f82741373e09d04d822f5c16e097043eb82dc132097d704c825c10fae09f04c825edc13e09904bcf826412e087d1058824411b62091046822744162091047d8824411e089b1057824411f9e0af048823f3c12208f045e682b413a08dcd056823410b9a09d0488236b413a091046ce824411a085cd04e82341175a09d046822e7412208d045e482a4132089c90548244113920990488226a4132091044e48244112085a9048822410b920a9044821ea4132089043e48244112087a9048822410f32091044821e040f2071020c081f40e2041bf85f6fe179bf85c6fe141bf84defe12dbe85c6fa141be84befa12dbe84a7f81ec0b603b,0xaac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b705880559052a04fb04cc049d046e043f041003e103b203830354032502f602c702980269023a020b01dc01ad017e014f0120010a00f400de00c800b2009c00860070005a0044002e0000))) else (if page < 4 then (0xf1068833c123c20d10678247c41c20d1067e8833c192091e1068833c193a20cf0668247841a20cf066f703781a00cf065031811ddc0de068033c18c08e0276f833c11e04fdf067831c09fbe0cf065813fb419a0c5046ee833418a08ded06e833418bba0d106683177419a0cb062f5833c19608bdb067832c117d60db067832f3c19a0cb045ed833c19a0cbe90648314113b20c90628227a41b20c9062f4832418e0c5d9064831c18bce0cf063821f5c19e0c7043f3835c19e0c7cf064831c10fae0cf064831f9418a085022f2835418a045d5066831408baa0c90628117fc17e0af04fff82fc16e09fff05f82dc15f7e0b7057827efc1760af04fff82fc1760b7bf05d82dc13ffe0fb05f82efe817c0bc05d82c815409abe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05e02ec1640aa04d00ebec17609b01dfd82ec15603bbb055826c0777e0bb04d80eefc1760ab04dfb02f81700b7059029806dec0b805b82c814c09601b5f82dc12e037f105882a4123e20b10568247c41620af048f882c415e0a9b105782a4123e20b105782b6c415e0ad054f582ec15e0ab,0xcf80cc90c9a0c6b0c3c0c0d0bde0baf0b590b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c50496044003ea0394033e030f02e002b10282025301fd01a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x2020fd0788386020fd07c8386020fd07c83c6020ff0788386020ff07c8386020ff07c83c6020ff07e8386020ff07e83c6020ff07e83e6020ff07d83dfec1d60db05dff83ec1b60bbff07d83ac177fa0fb06d82effc1fa0fb05dff83f41f60dbff07b835c16ffe0f707382dffc1ee0e706bfc83dc1ae0b7ff07c83dc16f0107883a4163fe0ef06782bfc41de0cf057ff83c41de0afff07883bc19fe20ed06682b7f41e20ed056fe83c41da0cded075833415be20ed07582b7e41d20c9054f883a41920a9f10748394153e20e90738326020e106e8367fc1be0d7067f0837c19e09fff070837c19f0107e83841bbfa0dd0668277f41c20dd04ef0837419a09dfd070837419bc20dd06a8277f41c20dd06afe83741b609de106e836c13b0107c83841b3f20d90648267e41c20d904cf08364192099f90708364193c20d906a8327641ae0c904cfc83641ae0c9e106c835c133f20e106c835f841b20d7064f883841a2091e10688324123e20d10668247841a20cd048f0834419a0c9,0xbce0b9e0b6e0b3e0b0e0ade0aae0a7e0a4e0a1e09ee09bf099009610932090308d408a508760847081807e907b9078a075b072c06fd06ce069f06700641061205e305b405850556052604f704c804990469043a040b03dc03ad037e034f032002f102c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xe005702b00c002e0167e038015007c03000a3c01c00a80380180051c00ae054018005c028e005602a00c002c0147f03f013c07e03e007bf01e009e03e01c003de009e03981c003dfc0e004f01f80c001efc07002780f806000f66032013c04c024007bc015809e03800b003d3c09c04c0078038018fe07802400fc0700087002400e60600087803801200700300043301900900260120021c506271408901040ff81ffec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e48126fc07f72039b3019d880c6bc05f5a02dab015d480a69c04f4a025a1010ce80766c037320199700bca8056440231e00f8d006c480261c00f0a0058083e41e20e1,0x8b8086f082607dd0794074b070206b9067d063405eb05a20559051004c7048b044203f903e303cd03b703a2038d03780363034e03390324030f02fa02e502d002bb02a60291027c02670252023d0228021301fe01e901d401bf01aa01950180016b01560141012c0117010200ed00d800c300ae00990084006f005a004500300000)))) else (if page < 9 then (if page < 7 then (0x274132095cb04d822eac13608bcb046822eac11a08b9b046822e3c11a08ba704b821e9c11e087c7044821e9c11208797044821f1414a085c504a82171411a085c504482162c10f0e085f207502af903a8197e81e40ebec0d602bda06b015e9033809f6819408ba40ca045f605f02ddf02c815e8806402a01300900450027d02080f6080f405b0407a03bf204101cc101c80a6080e406fd404bd407be8097a80e79012e6025f4067c80cfb01b80cf280b404b680a404b5808e7011ce009003c50048017b51d5fa01cb78b1c0f761b67c01c00c80380180091c00cc0640180098048f807002e80f006001d78038017407003000ebf81f80ae03f01f005dfc0f805701f80f002efe07002b00fc06001678038015807003000b3301900ac0260120059c00b6056018006c02c,0x94e092c090a08e808c608a408820860083e081c07fa07d807b6079407720750072e0719070406e306c206a10680065f063e061d05fc05db05ba056305420521050004df04be049d048904750462044e043b04280415040203e203c103a1038e037b035b033a0322030a02f202da0291024801ff01b6016d012400db009200490000) else (if page < 8 then (0x5f82e8da62bfd54043021000c004ee05d82c015e0a60477303581900c70434001f20e506c03141710007e03841bc0da06c03501a00cc9d01e807c03c01d80a8035c507283378a0e5064f1419a0c9e106682c013a09104471415809e04280b003d7004001c40d806802800c2d007003481980c80480145300d8050026812808800ca9050026412c094048fe83e41ebf60eb065f2831414bea0e5062f6839418bd20e5062f583979c1cbb60cb04dfd836c197ba0db065fb835c12fee0d7063ef835c12fb20d704bfb83641afea0d5062ee835418bb20d5062ed835f6c1abae0d5e406a03301900c50427e82f413b7a0ad04efe82f41777a0bb04ede82ec15bf20b904cdc82a4133f20b905bdc82dc133720b7054fa02f01700b20520253d412bea0a5a504ade8296f417366095b3052dc82ceec16e0b3a90528216b41520a5d504e82567412a085,0xa330a1b0a0309c4097b093f08f50884082d080a07e707c4077b073106da0683062c05e305c1059f057d055b05390517050204ed04cb04a9048704650443042103ff03dd03bb039903770362034d033802ef02cd02ab0289026702450223020101df01bd019b0152013d0128011300fe00e900d400bf00aa00880066004400220000) else (0x7003300d406603201800997004001c40dc06802680c2f808003e81d00d805c01e5f810007f03d01c40ce03e01bf5638181c40de064027de027413409904882337017809d04c82441192c038819407602f016eec357f5638183900fe06f032013fa01c5c0de04f017c20090018008002400c004e706382e01600a9052554042013c03e00f00275036819c0cc065f503681980cb0456d02e813c09b0457f03e01ee0e606b5a404401200500180090d01100480140060026362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00306da35783581a805602a6da35883580adb60d860d602b6b0343833809dcb0e2e0e603372c38183900c9c58dda0e403270236c83680b5b68d620d402a6d835783500a9ac0d0e0cc0267563a083c00e1d58e5a0ea03574038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338181c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce7c717e046dbdb06b1d60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3,0xc8f0c390be20b8b0b270adb0a920a4909ff09e7098e094f08f808af0863082707eb07af0773072906df06ad067b0649061705e505b305670535050304d1049f046d043b040903d703a503730341030f02dd029e026c022d020801e501c201ac01960180016a01450120010800f000d800c000a80090007800600048003000180000))) else (if page < 11 then (if page < 10 then (0x3b81600af055029811d0007883b81d80e80684b00d803001680a8019d00d8068032418c088d0058028012208e04468028012208e0460223401600a00488238119a00b00500244118088e106f03701b00d00504001c20de06c03401410007883b01d00d00586c02e014009904a0222000ff07b03b81bc0be8003fc1f40f606f02fb7814009f04d025811d8c0a604b0238110087b805802a414c0a40447c03c01d20e406402a3c01d20e60720320151e00ed07503901980accbc6350a0030010003e01e00e0061c50648216000f107083701b00a0048f5638181f40da066016f40381de010007903a01c40ce037bc02000f2071033816006f2c02680f006002d01500938a0b701beb831c1700a004c8252e007103581a00a004f01800b7601700a004c82581296c09001b0042fd17441c20cd04e826408203de202cef008003e81e40ec06801c75638181c40da06602280b658071026810405e02d005f5638185c0100071032013c09a030014e402a01300890430213fc1e20e106f037019a0a09700f806e03001780a805200eeac70307201e40d4069014c001e20ee0760340153c402080ffa01bb40d4066032702358cd816c05702380f80700370197883901a80d1067831410969813801c8003e01c20dc06a03401900a004c7703a01ce0d706782dc14ddc0be05782a814c08eaa800a0030013401980a004e024411c08a0440213c41d80e8068033c15e0addc05e028013a09a0467883841bc0dc06c0282e008003f81c40d804f02680c34018a0b0050024410b7004001c40dc04f02680c005b40060020008203e01d80e0061e00e806002e015c0ac0548298148030eac70303881bc0c802f,0x133212e9129f1255120c11c3117a113110e8109f1055100b0fc20f780f2e0ee50e9c0e530e0a0dc10d780d050ce20c8b0c3f0c270bd00b790b220aff0ab60a520a0909da0974095e090708ae085707d7078e073806d4067b0631060e05cf05b7055304fd04d80467041103c80396032602d00287023e01da0191012d00c9004c0000) else (0x1fe0fd07883b81a00b0056e7832414c096047022010f4803401600a00490230112f808003e81e80e806c01e5f00fa07a03a01b00b803c9701b807c030017809801d0c026007002000d00500125006801c00c00520260124b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc02000f207603a01a00717e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00eb802000e206e03601400612e01f00c005e02a013003a5c06e01f00c005e02a0076783241600a004c824411d8a0bc0500274134085d0062828012208e042c001c20de06682741230007e83e81e80ec05df082e013a09904b0222dc14009d04c8258111700a004e826412c088dc05e028013a09a04a6e028013a09a04a0233f81800bf05b02b813d800bf05d02d815c09efe06002fc1740b604f7b03781b00d7063025a000e106f03701a00a08083f01f00f00700303701780a004e8250119780a004e826812808c8083f81f80f80700302020fe07e03e01e00c08003f41e80ec06e02f33815c09e047822810d880a404a0230110085e805c02a414c0a40447402e01600a90530223a01700b00548290111ec0ee074039c18c0a6ec06e034019a0c40466502a813408e046022fc01800b105602a0121e00c005882b81580a8f006002c415c0ac0486e034019a0ca0620233b01b80d00668328119f20f607a03a01b00b8be02000fa07a0360173fc1f40f6077037817d0007f83e81ec0ee06f7c03641ac0d40640262e014009904b02501117804001e40ec06802c7e03741b40d40660273f01c00dd06d03501997c0b005782a814c08e,0x136d131712c1126a121311bc1165110e10b7106010090fb20f5b0f040ead0e560dff0da80d510cfa0ca30c4d0c040bbb0b710b270ade0a950a4c0a0309ba0971092808df0896084c080207b90770072606dc06920649060005b7056e052504dc0493044a040103b8036f032602dd0294024a020101b7016e012500db009200490000)) else (if page < 12 then (0x1b6c1b405acb80ba01d63405b00db1a02b805da18190048d620d606a01580a97441580a801600a2fd02b015002c01471607203800c8060db20e006d01800b5a1c19c0cc0270133811abc0b405602a702357835c0b4054bc01e40ec074038816006fc509d01e807c03c01d80dc0357804001e40ec05502280e26c0b603b00f8070037019001f8417809d04d0250119c506682165804d01e00bc05a02a014f703781a00cf065025c10f960ae05602af141700a004c825810bfe0fd07883b81d00d0056c001c20dc06c033c14004f97013c07c03001780a804df00e003c01a80cc0640305c0100071027813405e02d94012407003001480980497804001e40ec07402480e25e07a03701b00d604a0155f40f405e02e016c09401abf01fc0fa07102780ec03ff40e106d833c19a09aff07883841aa0cf062f883b81d80e807082c3e41c20de06e0340141c406a03301900c50427e83d01e20e106682ef8419a0bc04e8264119c20c905e82a4140099d806282e0140099042db82c01520a404c821fb817c0af05502a411d760a004e825012208bf107382dc15a0a9f106682b415209dfe07c03dc1ac0b6fe07b83981ac0b6b605702a014e086ea05702b015608ae405602a014a084fe07e03ec1d40bafc07d83a81b40bad605b027812e086d605b0278130097d404e026012a084fc07c03d41c80d4c8063829c12fc4067813e000f107703a01a00c005702a0120030c004001c40dc050024810407c03c014dc019e08003881b00be04f0185c010007103601a009e030,0x119d11781153112e110910e410a5106610270fe80fa90f6a0f2b0eec0e950e310dda0d760d2d0d0a0cb30c5d0c2e0be50b8f0b380ae10a8b0a3409dd0986092f08d80881083807ef07a6075d071306ca0681063805ef05a6055d051404d8049c0460042403e803ac0370033402f802bc02800244020801d901b6013800bb00570000) else (0x3ab9ac758808f58804fab1c0c2f808003e81c40cc05c01df5638181f40e206d0337f033015807e03e81c40db8d015c0a801b809f1b174415c0a801b809f6016e0a004c824410fac41c0060d5e0e003f817c0a804fe046af03f817c0a801feac70303f81c40de064f9073833c1920b7057eb032e8714098048ed46af03881bc0c804faa8013f90708274132096e406002f81680ac0540270078025c20cf05d82bc13e09de7c6edbb056828013a094045f56381955025c06e03200f806002f014803800955009e0110078013b51abc0d40660324d816c03e01c00dc04c013e203901a80cc0640317a01bb40fe06f032013f5783800c005a02b01536c19a0bb0500274133c407203501900c50425d828013a094046022fc41d60dc0678334119da8d5e02397013c07c03b01800bc05a026e046af009f0235781cfb51c0fe41ec0e806a8314171d80c505e02b4154085be02000fa074026811407800de046af03f817c0a804fff07c83c41dc0d006482c3fc1e20e106f033414009de106f037019e0c90500267f81f80f0070837819e0cd060028013bfe0e106e03601a00a0fd07083781b00d005070836c1760a004e8253f41e20e106c0274123ab838a085d5c1c5032eb106b81680a9abc1c00d402f815009e01fc6c0b605700d805d74c15802cba60a80145fb05700bb2f8320091a2419c04ed120cc0265f805600b2fc02a0051b6c1c0060,0x1022100a0ff20fda0f670f1b0ec50e860e3a0df10dcc0d800d340ce80c9f0c600c140bfc0bc00b510b080af00aa70a0d09ce098f093808ee08a20856080d07c3077a0731070c06a80683065e064605fd05b40550050404ae045804020385033c02f302aa0261023c021701e5018c014d0128010300de00b90094006f004a00250000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x26c0b602080ec06e02600b4a006e0300148090032007f006401c00d406603201238814104001f40ca030016cb00d804101780b404800cb801e40e206c0278104053000710370124052026008de00fa0790388160092038f106782ec15e0a6048f583341600ad052022ffc1e20ec074038419f2801b80bc05a0290047c83241520a60520222dc1520a004e826410f7803f81f40f204901bfc83941520a604473f07f03c00fc070ba409e048007802174813c09800f0062e9027813801e00e6682ec15e0ad054fc835414009904b70836c17609d04cf8832415a0a904cf3f07e03c00f8070f90708274132088e06023c004001fc0ec06e02f010407c03c01c00c30010006e02080f807803801800bc05400ec004001c40dc06c028010407c03c01c00c3881b80d806802800f006002d0150093ab1cb42f80ff07d82ec10007d03a00b67412c03d00f807603001680900177809402dc10007903280dc060029bf02000fe07d035817809e03e8003e81e40ce03701800a4049c508083e41c20de06e03341417e04001fc0ec06e03580f80774103e818409a04101800b40192e03700dc06002f014807c01d2803c812406002901200225807d03580ec06002d0124b00e206b01d80c005a024be02000fa07903580ec05bb00c805c02a014009904a0240109b60be05e02ec1640aa01d5c010007d03881a009e030016f5638b83a81cc071037813f701980bc056028013a0940480213701780a004e8264119c20cd05e0274128091d6206102f815009ffe0fd07c83d81920b8e203e4123f20de06b833c1920b704b75638187102fc08003f81c40c805ed805c02741320910447e83d01d60dc06682ef5883c00e1b80bc04e82681280919701c40d603e01d80c005e026d6206a033019250071033810406e0290126b103f817c0a801f,0x14c6146f141813c2136b131412bd1267121011c7117e113510eb10a21059100f0fd30f940f550f160ed70e9b0e5f0e230de70da80d6c0d540cca0c400bb60b3a0aba0a4909d80974091108ad084907e50781072a06d3067c062505b5055f04fb04a2043203e903a00361031802f5029f022c01e3019a0175012c00c80096003f0000) else (if page < 15 then (0x8003881b80a004d01e00c005a02400665c09702e815c0ac03700f806000e9d02e807c03c01d80a80277004001e40e206e02800c0053fa0cd0500274128091ba01f00f007603201800bc04c01a008802f841b80bc04e8268133bb038a05a02b4001c20d5067831414004f9601f40d602f01680a7811abc0be054027807e000f907a032418a0b80500264129be0ba04f026c115f20f50648280132091d5c1c5028813c0237c04001f40e807103580f0057ab838a0d5d6065d0e283301917481300900308104043c506a82f01580a004e82501200849b02d80ec03e01b809802dac0cba1c5032eb032e87140e2051027eae0e28397ab1c0c2e00e404001e40e206e0278134061ac0cba1c5002fc83d81ca0e106282e3fc1ae0be05c02dc16409901b7d02f81760aa04d00eb58197438a085c6c5f905b02b808203fbc02000fa0790340160071e20ec074034019e0b0057f883b81ca0d006282c3a01700b005682a41117e0bc02000fe07903a019c0bc03e01c4b00a204d02280f006002d014eb032e87140abc5060014401fe80bc05b82c815a0a904a6b103781a40c804f017cb807c03b01800bc05a0260076b00e282140cbab838a005d6065d0e2835758817c0a804f00fcb00d803c01800b405200ce8070235781fc0f60770320150077280328114070030014809b1a02d815c0a8013ca008a03801800a404c005e806af0bf02000fe07d03701900bc05401f7403981700b605802b81520a4d5e0fe03881bc0c804feac70307303900cc064c004001a008203e01e00c00520260124001c40dc06c02800f006002d0120032aa02000e206502800f007002d014f56381871028208003e819806002dc003c81c40dc05002080f8078029a003b01800b4048011007002c0117c09602000fa06b01d80c005b00079033815c09e02f0148067f81f40e8071036013c07601f,0x154414c7145413fd1399135012c6127d124b11f411aa115e10ed10b1106810290fc50fa00f610f150ea40e4d0e1b0dcf0daa0d1d0ceb0ca20c3f0bf60bc40b780b210acb0a820a3909bb0957092508f5089f085307ef07bd07980766072706d0065d060605c7057004e30480043403e8036b02ee027b02080198012900c500620000) else (0xd841c506a7d03b81d80eb06783341557e8ba20ac05400975783800d406603201831b174415c0a802080c7141780ba050027813a094042dd204f0260120041010f141ca0e004f0270082021db05e028013a0940465d2070032013c09802401040432e01f00c005e0230076362e884a016c0a803400c005e024ed46af03901c40da066016df810007f03d01e409e03e01bf0033013c0980260104043bc0b7050027c13408efd07703b01d60ca05d82ab5881c40d406902280a6fc07f03d01e40ec06e02080faf808003e81c40ca05c01e71028208003c81240600290047101bc0d0067833018c09d04d82381150007103701a00a003801800a404c024e283e41e20ec072034019e0b0020c001fc0f207403701a00bc03e01bf0307801c3f41e20ee0740340161c0c0e406a03301932c17409c04dff03f01f60ba04df56381871415c08503881bc09f0007f83e81dc0de05bdc0100079038813c092030017f002fc1620ac03000b3ab1c0caa812e037019007c03701800bc01c004e202fc15fac0cba1c5072f141e00e50380130091d58e0655409701b80c804101f00bc05200e00276a357955025c072032013c07c03b01800bc009da8d5e06f032013c05f97017e09f01d00bb880ff05fdd204f02700c2041010f5638181bc0c804f017f030bc03f01f00f00390124033fe0fc07d03e01ec0e006f033c1800bec680b604f010407f8d015c09e02080fee802400215541fc09e03f007aaa838013c06000f5d004f007bf81f80f90600046e8169c045748b52022ba45a704f008803df00f007203201700b00548290111fc0fc06d02f81780bb059026811603ad805c028013e09904a021f601700a90500264128091bf40ac048010406202fcba0cc06401fc0fa07902f0104076037d62073,0x1450142b13d51396134a12fe129b124f11f811af114910ff108c10330fcf0f790f300eda0e8e0e2a0dd30d6f0cf10c740c030b930b6e0b250ae60ab70a7b0a1509cb0967091e08840861082f07e5074b06b106650626060305b7056b050504880449040a03e503a603670342030602e102bc027d020d0190013a00e4009800180000))) else (if page < 18 then (if page < 17 then (0xcb80ba05b02b81580a801f00e002c00cd506282f014009d0465d004c02400820218003e41e00d50500264123fc0f907a033c1920a90500264123ac0cba1c506782c0140099048fc8270120041010dd307e03c01800b804001fc083c506002000ec04101d80dc060016f907b03941b00c505c4001f20f10648280132091d506282e01520a004c8247901980c806282e01400990440212e902701200610208086e902781380900208087601920a905002641297481380980480104043ac438814107f838410007102a01075887101a808103c8106fc08003f81e40bc04f01b80bf2f8714083dc0d806b834019e0ca05c02801320940477883b81a00be0578280122084eb06d82f817608b01d7e83e41e20ee068032415bac418008003f81b80c805e02a01040780370187c83c41c20de0680280133ac438807c03c01c34019e0c5058028012208cd805c0280132094046822b2412208a044e8033c1600a00488230109c4078833c15e0a0048fc83c41c20d406783241419e09f0478212000ff072035019e0be05be803341600a004c824411de20cf06682a41400910426682b411a086cf048823c1095f8aaa012cf057823c1095e09104782122810c084c004001c40dc050026810407c038016ec02801320960447f83e41e20e8064828013c09904a6f036c16e0a004f8238117ac428207d03c81b00d0054020de028013a094047822f5885f810007f03e81b80c805e02a00fb5885f81c80d404001fc0f206402a013c07dac42f00d606a02000fe0790340150093d58e0617004001f40e20640278124061fe0fa07c83b81bc0befd0708274134099bc02000f206702c009ee008003881ac09e04d0184b80dc03e01780a805200eb802000e206e03601400537e04001fc0f406b02f013c07d2e033813c07c03001780a401df20f107483501980c50427703841a00cf065031815e09f,0x157414f414ab146c141513a5133f1303129d122c11e3118c113610c6107a102e0fe50f990f260eda0e760e510dc70d640d1b0cc50c2b0bd50b960b400aea0abb0a650a1b09c50996093f08e9089308640835081007e107b20790071306d70667061105ab056204e2045503d50355030c02d00286022f01d80181011d00b900630000) else (0x1b60d0066827413209104702133c19a0cb06282801320910427e83841ae0d4068033c1920a08003fc1fa0ee07203781a80bedc03e01d80bc05a0290070032000ff07c83b81c80de06a02fb8817803c81c40b004101f00a6e983c418007f03e81040537004001c40ce04f02480c2f816e0b2054826410e0369601b009a03001680a403b0007f83f41c80d406782fbfc1f60db05e028013a094bc02000fe07902c015406f7003e81e40e204f01680a65807d03580c005e02d0124a00f206701800bc0520248003f41d80dc0500274119bc0cf05d82dc14009f0427101000790328104060029bc01f40f2071033815c0712c03e81c407802d01500a65807d02680c005a0290064a00e204901800b4052019bc01e40ec07103281073c19a0a0048822c1112803881940820290136d833414009d04c822ee816c09e02080fc06f2802480dc05e02d014c001fe0fd07a036c13b7c03e81e40d805c020df00fa079036016c083abc1f8071036819805bfa0eb05802bc15a0a4e204b80e206701780b79f83f81f007e03c7100c20550208087f419a09d04c82479f83e01e007803874107c02780f001eaaa0f004f01c003dabc1c007303065f02080fefc12e07f033c10007f039019009e03701800bc05a02601100480092e03901b80c803e01b80c005e02d009003800971068028012208e03601a007803801800b40537e04001fc0fa06e03201780a803e01b8088025c0c2fc0e404001fc0fa066032017809e03e9701fc09e03e01800bc05400e9401e409203001480900237804001e40ec06d03280e2740ba01f00ec06402d00d002fa01b00d0067832415208a04278833c15e0910460222f012804001e40ce03701800a7880f105682a7c41700a90530290111760b005782b414808cba009c0480104043d00d8068033c192099043e802c01400910470216e80278130041010dd004f0270082021,0x1591152e14cb1468140413a2133e12da1281122a11d4117d112610d0107910220fcb0f740f1d0ec70e700e190dc20d6b0d140cca0c810c370bee0ba50b5b0b110ac70a7d0a3109e8099e095f092208e608a70868082907f707d206f9066105c9053104a4044003e90392032e02cb0282021e01ee01a5015c011d00c7007e003f0000)) else (if page < 19 then (0x17004001c40dc04f0248104053bb41f00f00700204083cfc1f80f807802040839781740b604800cc021c50780380198090028813f8a0e505e02e01600ad054e4831c18a0b805802b4153c80cc06403141780b805902901098d815c09003881040637e815809003881040638d815c0ac0480104063c20c904c82581238dc38a0c0bf02000fe07d03b013c07c03bf106782c014009d04882236016e09d04c8244111ac42f00f804001d00e206a03200dfb51abc1e0070cbc0c004f0260120021d6065d06d03501980a004f8274133c00b604f01fc0c004101ff283141780b805902538a0f0072838015c06f03065d0e283940abac438807e03e01c2fc12e05d82dc10007f03700f807603701800bc01d6c07603700f807003701900c005e0260077141ce0c705f02e016e0b2ee073837819e0cd062824411c08d0425c0100071032813c08a03097033c0a204f01f00c005e026ec05802b415408cc6c5d105702b0082031cbc0ba056010407bc507e83ac19a0b10500274123cfc1fc0f003781ac09f900a80538260112084ed4741357e5d0e283800d4066030716358197438a0e4eb07083781a00cf066831813a08e0465d204f0270130041010f0833417609d04c8247881400600200082030cba1c507801c00d4066eac7032aa030010006e032010407603801800bc01c004ae03901b80d006401f00dc05e02d014804801c004eac703358197438a17004001c40dc04f01800b6fc08003f81f40dc06402f015006e02200f804ae20d0050024411c06801e00e006002d01500a71a02e815806e01f00ec064030017806801dac438817e09702dc10007f038819006002f9d03b81d80eb06502e807c03c01d80dc0358d016c0ac054012408a03e01d80c005e00eeac703358197438a17004001c409e030014f5638184b80e206401f00ec06e030017803b0010004902080e006e03001780b40538007f03e81e80dc05e02e010407c030a082000fa079024811406002901279033813c09203e01b80c005e00ea082d80fe07103380f806e030014f801f40e2050024810405a0290045f810007f03c81780b603b01be802dc13a0990488238110084,0x1895183117e51799174d16f6169f164915d9158d154114f514b91494143013da1391131e12ec12a0122d11d7118e1137110510c610210f970f400ec30e6c0e080dcc0d800d410cdd0c910c480c230bd70b980b1b0acf0a860a3c09f0093c089807fe076606ce064105b40529049c040f038203050288021701a8013700c700630000) else (0x1fe0fd07c83b81c80de06a033417e099ee07202f81600af0548238109dc0e405f02bc1520a70470213901bc0d0067832818c0af0427f83e81f20e105f02df841be0d4067f6839819a0adf1077839019fd5c0e5da8e82072ff07883bc1c9fe0df06a033ffc1de0e4067fe83841ba0d6f907083681b3de0e406782bf7c1a80cf04fed03581a9d40e607271027406d03580f8035fe0f907a03a01b00b7e00600278130090010f10067da0e7fc407b02f8152096043f083341780b00548274123fa0fa07a03b01c20bcbe05e02ec1540a004e823011603ad5e12807f03e00fc06a03200c005e0290126ec009ff83ac1c80d706782f81760b7f107282e01600a905375635887102f817809d02000f207403801600a8038ba409e04c0184082021be02000fa07a03c8134079ac438807b03801980c97e8ba212c05602a009a03c01800ab880f105782a7880c004001fc0e205e02080bf880ff07e83841bc09dea070834019a0c905b82b4152088e200f7880af05682a75887101f207c03071015a0a9048cd816c07902b80ec07003700fc001f80f707083741a80d004ee8707e03c019807003680b75887101fc0fc07c03c3681b20c904cf1025c06e01800bc05a026ff07e83d81c20de05f02ef58871028208003c81c40c803001780a75899742e00cc06402000f2071037019009e030ff06a033c16e0a004f82132f18d81740ae04f010407f55025c072037019009e03e01b80c005e02d0090012e008003c81c40dc04f02480c2e007903881b809e04d01800b7a01600a904b821f7819e0ca064824411c08702765c06002b8158031d006782c014009d0488218109ac438a0c004081c4082029,0x132112a4124111de117b1132110310d410a5108d10681039100a0fdb0fac0f7d0f4e0f1f0efd0edb0e910e480dff0de90dd10d870d310ce80c780beb0bd30b700b270a800a3409dd0991091e08ee088a084007d007ba078a074b071b06b7065305fa05ae057f052804d2045203b803620309026201fe019a015e00fb00bc00590000)))) else (if page < 23 then (if page < 21 then (0x5d20e283941c009e04c0104043c80d406803141600a004e824411d0007d03881940b804f02280f00616a0aaa0980480104042012ed46af2aa0714114084037019007c03c01d80c806002f00d00380096a012004f017804801e004cba1c504281971b17e417c0b8059029812c036bf45d105602a00fa07902e013408203c0180033141700b60500278132097042ff835017c0bc05d82e016e0a004e8264074036ba009e0480104043ac42f00c504001fc0f206a02a8114071fe0f9070836019e0a004f025e000ff07e83e41dc0eb06b835019fabc2f00fc04001e40d4068033016008a038e283f01f00d405e02e0164085fd07083781ae0d004c82475885c010007903881b80c805001800b75883f80e206f0325d204f02400c2041010fb839019e0b705782a812e084e406f035019e0ca064031818a0af04882139019e0be05802bc15a084e203fc1fa0f1fd07c8384140099048fe83e41c80af05682a7a81920b805b82a414c0a40446d035019e09f04e826411c0860426a033c17c0a004f8264109f20e106b035019e09d048fe83e41e20d4068033c18a0b00427101e20af056c001e20ee06a034018a0b00548213fc1f40f6072035019e0bed605c028013e09b04c825810c084f1072033c17c0b70578244109800be05b828013e099e405b82bc1560a704272033c1600af0568298117c80cf05f02ec1600af0427e83b41cc0ade406782f815e0aa0530213880fd07c8386000e106682ec13a091e106e835819bac0cd05d828013a091e106e835813bb80d605d828013a08ce202bc15a091e106b02ec14009d0467101fe0f9070f101fe0f9078f083781ac0cf064831413a099022fc83681b2099f107202f815e0a90470212e816c0b38003841bc0d4068032414009d8003c41d00d40678314160084ff070837c1a90007f83e41dc0de06a02ec15f0007883b81c80d006682c0153fe0f807783a41c80c8e283c41c20dc06c03501a00a0,0x162b15c5155514e5148c13b11358132612c0122611c3112c10ed106d100a0f990f0c0ea80e520dd20d930d470ce40c5a0c040bd40b8b0b420adf0a6f0a1909c30953092308b2085c07ec0789074006f706a1064b061c05c60596054c051d04d404a5045c042c03e303b30383031302e4028e026c020801a40175011100ad00640000) else (if page < 22 then (0x74107f03800fc060e202bc152091dc05d828013a0990467f839c1c80db06a033c17c0bb05bc001fa0fa06a82f013bac038a0cc06400172e87141980c8032eb103f817c0a804fd6217e04001fc0f206e02a013c07c037d6265d0b8033019008003c81c40dc04f02280c3b81d60de06b034019e0c8047022f8a0f007003301900700306362e884a016c0ae05602a00d00308003c41dc0e50680317f41f20e106f0340141bb438a0ff07e03e01d80e80678330190081020fe03e01e00e407002040c8041e7e0fe07e03e0102041ed60fc07c0204083bb438a0fc07c03801980c804081077683f81e00e004081077683f81f00e00408107e01c00d406402e014009904a02235883e01c0081020f3f07f03e01e0081020eb832018e0be05c02dc1640a701b7141980c805d02780fe04101fcb00de06b01e00c005a024e406a034419e0c504882131c16c0a8053e582e81580abd6214103e81e40c204101d80df1b02b81580a802080c6fd02b015009002080c7901c20d4068833c18a084bf40a804801c4082031bf45d105602a0082031d621c404001fc0c804101780b758871028207d03c81c40d3d58e0617004001c40cc06402800c005e02dd6207903881a80d37e8ba21c407880b0051da8d5e5d02aaeaf07c01c40d406903300a78817e04001fc0f207103580fb04082021c504e824411a086d506282f01700a004e82641239e0c5058028012208feac7030b802000e206e028011406002f01680a77c1b60bc05002741298d8ba20ae05401b80d003e01b80c005a00ed8068032418c0a0048823811008003881b80d803c01800b40490007083501a00cf064828013bf00f00748314150089d6212e037019007c03001780b405200eeac7032fd17441580a804001c40dc05002280f00700300178033ab1c0cbf455409702b015006e03200f806002f007001358197438a12c09401c40a203c01c00c005a0290127002780c004f017803c009d58e066b032e87142e008003c81c40dc04f01800bee804b80e406e032013c07c03701800bc05a0120026af09701c80dc06401f00c005e02d014808801c0048003e81e40e205802780e005a029,0x188b184c181c17d31763171916da169b165c15dc154214d2147b140813be137512db1278122c11ed117a112e10e2107210330fe70f770f130ebc0e660e370e080da20d560d0a0cb40c680c1c0bb60b5d0ad00a910a450a1309ba0956093408f80895084c07b2076906dc061105ad056404e40416036202bb026501be011700700000) else (0x1a00b004e826412208e04276b0e203d01c207e03e6b10b802000e2064027813406002ddda5fa07803901a80cf064830017c0bb05b82c415e0aa047021009a04101d00d805b7e8ba212805602a007003001300232f035019e0a004e021008203f01b8073901a80cf06282c014009d048f6a35785c0100071037014009204501800b71b02d815c09e02080ffb51abcba455504c00631c16c09804be5e2fc84e81740ae01f00f006e02d00d4001fe0e406f035019e0be05de783141600a00488217981900c704bea033c18e09f04e826c10955026c12e09402d80dc04501f00e006e03001780a65006502280e00600290045fa0540260082039de06d034019e0cc04b823810e04ebc02000f206802a8114071ab838a0cc0647141aa085bc02000fa07903b01c4070029cba0cc06403140aa045cbc0ba05b027808203f8003fc1dc0e406f035017c0bbe282ec16e09d04c82475881fc0de064027e783281760af04d0230117fa0f1068033c19a09d046022fe81c20de06e03581a80bc05d82dc1620a004e824407574018a0bb05b827808a041010d0410007f03e81d00d605e01f00f38185041c807f03e81e40e406402f015008203e00975635781cfab1c0c38814104001f40f207101800b65007903380dc0600290127d03c81c409e03801800b4052008e283801980c803001578a0e006603200ca0608003fc1f20e506282e016fc507f03801980c803f01835807141ca0559601b007603001780b40197e815809c02080f6000ff07703781a80be05d82df5887101fe07c0307c03dc1b20d40640262f808003e81e40d605c02080f3b51cfc1e00708003f41b60bc05d828013b7804001e40e605801c6af07f017c0a804f00fc001c80e106a033c1920c505002741097e07f02d810007302f00f806d55025c06e03380f806002f01680380090007c83c41c80e106f035018a0a004276b0e205e01f00f104001f80de06701c6362e8871016002e0146ec039f030b802000fe07903901c40d406402800c2aa008fb51554120010,0x172916d31687161415051492141213af132212d6128a125b11db1177112e10ff10a910020fab0f6c0efc0ea50e730e500dec0da00d540cf00ca60c670c110bae0afd0a970a26097f095a08da0883081407ca0780072906d206a00649060a05a60567051e04ba0488043103e7039b031d02b9023901bb013b00ef00d7004a00320000))) else (if page < 25 then (if page < 24 then (0x1c80e106f034019e0cc064831814009d04c8258109c80e106f034019e0cd065028013a099046022010fc20d7050027c132088ed45f906002e816c080037010407c03701800bc01dc20cf062830015c0a004f8274136099042011758197438a0e1067828013e09d04c82138419e0c505d828013e09d04c82135807141bc0dc06b035019e0c805d028013e09d04c824010802ed601c507c03841ae0cf050027c13a09904200bb5707141c20cf050027c13a08400c6f02b414009f04e826813208e04255409d02e813e09d04d821007c03c01d80c805e0049002200c004802000a0048018009abc2e00fe07802000fc06c028013c08a030c6c0b6054010407355026c0e806c034019e0c905b02100ec03e01b8024009e20c905c02c01520a4048eb10e205f82f007f03c81c00c205e01f00a78187102fc17807f03e00f2058024810405fdac2f00fe07c02000e805801bf083681b20c9e106e835c1a80d006783301920a004e76b0e205e01fa0e104001e40e806801c4001c40dc04f02680f006002d01200777683f01e00e004081077687101c009104081078a10007f83f41f40f807883901a80cd020c081fc0832008103f8106000f9073835c193c5078034419e0910380182000fd07a03b01c209dc6c554057027809e00f00275639684b01fa0f107680f006002f01680938a10007e03841a80d0067833014009d03e01e38a10007e83841a80d004881e0082021e202040fe041f1075039016e0b00548292000fd078838417609d04880eee915541c00900300042000f9072838418a099d5e12e03901b80c804f01f00c005e02d014808803e004d5e5d02aa83800c18d8ba21c409703c409e03e01800a004dda8ba05550700182000f907203841a80cf0628280109c0ccba1c50a083e010007d038819007803b01c00de000ff07883901a80cf06282c015a084bf214006002e816c08002080c38a17007c03301900a804001c40d804f02080c3741ac0c504dd041e00cc05c827c13207102080f80614107f03e01e00cf066032016c071032013c08203e01800a72e87142e00f807803800e20600278104060029d5e17007f03e01e0071032013c092041014eaf0b803e01980c804001c40dc0500278104060029f007083241720af050027c133e00cc05c82b8133e00cc05c82b8140099dda0f006482e414009904081072e98d838a12e078039015c0a804801c009e03e01b80c005f00070835019e0c90500266000fd070837819e099048f14180079038810407003701800bc052026,0x1cb51c111b6d1b241a7d19e6196618f61828178e171b16ab16041595150814c9141513bf133212a5123f1210119311131096104a0ffe0f730f510f220ee50e8e0e440deb0d5e0cc60c480c180bc20b5e0b120ac80a1409d50955091608a507fe0780071a0682065305d50516047c03ef034802e502a9026001fa013900e2008b0000) else (0x1978bf21c4097030015c0ac02780f8060026010f8835019e0c5057828013a0918003e41ca0d706282df1b17442580ae05602a007600cd0e12807e03c01980b6036810405a029eac70331a050416c0ae05402100c804f01f00e0061e20cf054828013a091a9050027c132094043d5406002000d806802080f806002d01480925807b03580f006002d01265c0e283c01ca0ac05402780fe05e02080f80438008003b819c08203e01e00c0052024cb81c50a0038418009f042020007c0300108047841ac0c505d8274122086f107403241520a6048f030be03f010007903601980c803c01df4034019e0b805802a414009104465e0e2030015802c010d7e01b807c02e00a0026b10e203c010207eb70500264128091043f602ec1600ad050027412203be041c4070030013c091010f101c00c004f02440f0021e106482e014009904a0247c01a00cf06002b81500a004c824410fc20ad04f0260122021c005e02b4118080038819c08203e01e00ec06e03001780a758871028208003e81e40cc06401f00c005e026d621c407083000f807902080bc053c50568244043aa0c505c0280132096aaa0f004f02700e0041010eb132f18d41f80cf06002000e206e027810407c03001780a404d74838a0e0066032013c0980208087ab1c0caa806e032017807c03001780a403e01a00b0038009fe0fd07a038417609dba41c506a034413c0980488210082021c680b605702a00dc04f01f00e006002400f80238a0cf0668280132091046022b401980cb06482e41400990488238109c80d7068033c1940c905782801320880426af2aa87141c00cc06401839418a0b005482641239e0af0548280132091d006782c01520a004e824411c084e283fc1dc0bb05802bc15b97438a0cc06400175785f81fc0fc07801c00c805402781040777e838a0f006603201580a802080c77816e0a004f827411c08be283441700b605902c015009d04c8244108041e283541a20cc06402e016c09d04c8244109abc2500fc06602d80e206d02080b4053c507283801800b305802a014009e04c824411004101800878a0fc066032015804101edd20e283941c009e0480104043fe0f107603a01a00cd0584001f40e806b01d80c005a029fe07c03c01c008103f0107a083e01c00780305d10e203c416002e01600a3941920b805b82a414c088f803c0104042011,0x1ae51a4b19e8199e193818b8181117c8177f16f2169b1601158414ea1494144b13cb135b130f12c31284123b11d8117f112810d21055100c0f4e0eb40e410e110dc80d6f0ca10c2e0b6d0b240aa40a0a09a60929089f084607fd07b4074406ed06ae062105ae055804c0043503b502f6029f023901e30180012a00eb0092003c0000)) else (if page < 26 then (0x7082d815c09f0208086d4155413e09c02080840258d01c20ae04f8264082021e104f8214082021c005b02000dc04101f00e006e030017809802c00ee7e0fe07c03841bc0d004f8274102041d6065d0e283f81f80f807803841bc0c00500277b5827c082021f907702c015e0ad054827411c084d6065d0e283841bc0d005d02dc1600ae056829014009f04e823b58197438a17c0bc04d81c00b604001f40f206a01f00f007603801b808758197438a100070837819e0a004ce5d2aa07141c008003f81b80c806002a013c07c03701800bc01c004c6a1c506002000fe07d03c81900a804101f00dc06002ff906482a414009904a7141e00e003801a80cc060d6065d05f027c082021e283fc19e0af050027c13a099e283841bc0be050027c13a0990474001c20de0678334140099c6c09d048022c0e2041018ed032414009904b021f1a036013e09902080d80437e03f81e40e206e02f010406fb80c505e028013a085ba40fd078838419e0c5048013c082021fd067828013e09d04c8218109f20e104f8104043e20e106f035418a0a0e2027c082021ed66890e205f81e20e106a828010007c03c80fb810710120041010f102fc17c0bc02000fe07d03c81c80c004100e004ae987101e20c004001fc0fa064020f6b0e203c4120081020f101e00900380104043c40780240102041010eb10e201fc0c205f02080875887102820ff07081c40c93e0910208087c41d40b705802a4122085ed61c407c03c4102041d121c40a083c41c20d005802000f40790278107ab1c0cc6c5d109702b8158072032013c07c037018004801c004e2038015c0ac04881800820210066af0e205041c008003681980c806002080c005e02dd0054828012208e04665f0a0833810005e02a01071b17442500ae05602a006e0300046a83141520a004c8247c41a80cf06282a414009904882138a0f106a03401800af050026412397038a14009d04d81fe0e406a02fc15c0ac04f82381080410180087c41c80d406783141520a00488213880f807803381980c805782b015008e0400140082030010f030e205e02580f8078020009203801800b4052027d121780b804a01f00f0067033016e08001b80c0053bb41e00e004e0264102041010eb10e205041fe0f007082000a8041e7e1780b804b01f00f004001d80d004f02680f007003001780b405597c2820f8078032010005002780f0070032018005358174438812c066030015c0ac05400872f174438812e06002b81580a802780f8060021d5e0fe06002000e206c032014009e04101f00f0070030,0x1d3b1cf21c991c401c041b601ae01a461a1419a418d617ee177b16a015ec15a3154c1500149c142b13d4137b133212d91275122c11ac1149110d10c410940ffa0fbb0f160ea30e570e0d0dc30d6a0d110ce20c8c0c400ba60ad80a6709c00977091e08ab086207f2078106a60636057704d0042903c30350027501ce014e00b40000) else (0x358197438a0fe07c03c41c80e106f035c1a80d006782d815e0ad054027c13a09b04c025812008e0427203841ae0d006782d81600af056828013e09d04d0260109ac0cba1c506f035c1a00cf05b02c015e0ad054828013e09d04c02138a0f807203841ac0d406782fc1780b605802bc14009f04e8260120084e105b027c1300410180086aa04e817409f04e826c10803e01d80c805a004,0x4b2036f02b101d600f0009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1670 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11084 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x1000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000041020012409180000040a100a941401000000000000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11085 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11085 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11085 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11085 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11085 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11085 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11085 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11085 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11085 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11085 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11085 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11085 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11085 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11085 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11085 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11085 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11085 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11085 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11085 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11085 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11085 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11085 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11085 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11085 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11085 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11085 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 6, refAt (1664+i.val)<11085 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1670) : refAt i<11085 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11085, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1670) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11085, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1670
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61b0028c2a9400a304270028c059c00a302990028c1d7c00a30a450028c0ab400a3083b0028c1ca400a30ba70028c222400a3037f0028c005400a305fb0028c17e400a3005100b4c0a5402d3015f00b4c058402d3015d00b4c17f402d30a4700b4c10bc02d3034100b4c0ca402d30c7100b4c19cc0ee900518678801460c6a0051802b80146196200518203801460806005181ff801460f3a0051801480146089a005185838014613da0051855280146198a005182128014608de005183a8801460c32005182f7801460bf200518235801460c36005182138014602ce0051814c801460ebe0051852280146055a0051820b801461076005184ef80146174e00518394801460ca2005184e280146002a00518444801460bf60051819d8014609c6005185f5801460522005180a8801460c0a005181fd8014619960051854280146006a0051803e8014600a20169802c805a619ee0169864b805a60f2a0adc80b3c33c402cf063500b3c2a9402cf0cc500b3c259c02cf040500b3c100402cf0cb100b3c21ec02cf075b00b3c0ffc02cf044d00b3c100c02cf046f00b3c101c02cf040f02054015e19e20057831a8015e0946005785528015e198a005784b38015e080a005782008015e084e005782128015e05ba005786588015e05320057867c8015e19fe0057832c8015e0f12005782058015e0f6e005783938015e19be005782078015e1576005784f08015e036e005780d78015e00ae016781538059e02fa016784b68059e157a016784ae8059e0746016786668059e08ce016783ae8059e03b6016780b3805a602ea01698638805a60246016980b480dee072a088c80bac0e8c02eb083b00bac08d402eb082900bac28e402eb037b00bac083c02eb0bfb00bac13fc02eb04ef00bac05d40a4b01e3039f4076e0e4e01db816e8076e0f6e01db855d8076e107601db811a8076e09c601db80a88076e02aa01db80ed820a208cf03a30233c086408cf01310233c218408cf023f0233c0e540a4901db83938076e13ba01db83ae8076e15d601db82cb816f202fb07b700bec278402fb072700bec0b7402fb0abb00bec2fd402fb083b00bec08d402fb01db00bec138c02fb07c700bec200402fb046700bec2b1402fb0a3100bec13fc02fb082900bec05f40b1701c904ed4119e0f6e046784f08119e05ba046781d18119e070a046784b98119e08ce058b83ae8162e13b6058b84f98162e02fa058b845d8162e0f8a07fc80edc278403b70abb00edc054403b7015500edc20a403b709dd00edc28c403b701db02c5c20040b17058b02efc2b140bbf06d102efc2e3c12e5005785528015e198a005784b38015e1962005786788015e0c6a005782518015e0cb20057814c8015e19f2005782138015e19fe005783c48015e17ea005784448015e07fe0057822b8015e19be005780d78015e10ae005782018015e089e005781948015e06820057819d8015e080a005782008015e0816005782078015e0c7a005783c88015e0c720057867e8015e126a0057811a8015e19d20057816c8015e036e005781568015e0f6e005784988015e082e005783a68015e0e6a005783938015e0eaa0057841d8015e19920057820a8015e173e0057803f8015e0102005785168015e08a60057807a8015e09c60057814a8015e112e005782f18015e00ae05df824a8177e008205df82ef81c860c9e0721839082dae01e208b6807ac0a4401eb0155007ac21bc01eb044b007ac03cc01eb00f5045b428b601020a2d803f828b6154a0a2d8662828b612ce0a2d8658828b619e20a2d831a828b609460a2d832c828b605320a2d867c828b6084e0a2d867f828b60f120a2d85fa828b611120a2d81ff828b608ae0a2d866f828b6035e0a2d842b828b608060a2d8227828b606520a2d81a0828b6080a0a2d8200828b608160a2d8207828b60c7a0a2d83c8828b60c720a2d867e828b6126a0a2d80db828b6055a0a2d83db828b613c20a2d8393828b605ba0a2d855d828b6046a0a2d8674828b612620a2d83a6828b60eaa0a2d841d828b619920a2d85b5828b608a20a2d85cc828b609c60a2d814a828b60f8e0a2d82f1828b600ae0a2d8400828b605420a2d81aa828b6158a0a2d8327828b608620a2d827f828b605860a2d848b828b6030a0a2d8516814c21733029105ccc0544173306ff05ccc00c407f50b6b804082dae00fe0b6b819482dae06820b6b83db82dae13c20b6b839382dae05ba0b6b855d82dae17ea0b6b849882dae10760b6b811a82dae07460b6b80c182dae15860b6b827182dae052a0b6b83e382dae0bc60b6b802b82dae10020b6b81aa82dae12e60b6b821882dae0eba0b6b81228245a158702910561c0544158706ff0561c20a41587029d051841e2605260789815281e26154a0789866281e26084e0789867c81e2610760789866481e26046a0789867881e260c6a0789825181e26084a0789816e81e2605b60789865881e2605320789820381e260806078981ff81e260f3a0789844481e26002a078981bf81e2619ba078985f981e2619b6078985f781e2617da0789815681e2614420789850a81e2608de078985f881e260cae078980dd81e260772078983b781e26198e0789816c81e2616360789829881e2618ce078985cc81e260f120cca832cc33fc0cb30aa5032cc33140cb30427032cc33e40cb3083b032cc33240cb30235032cc33c40cb30635032cc128c0cb30967032cc10140cb30401032cc0b740cb30cb1032cc0a640cb3087b032cc217c0cb303ff032cc1964158704030561c101c158707b70561c1c9c15870cdf0561c2aec158709e10561c340c158702a70561c341415870abd0561c05ac158708010561c2dac15870b610271405ae13c2016b8561805ae09fe016b80b4805ae02d60d0784148341e03ba09da8682c0a9c1a0b01b70682c18d41a0b04a30682c1c9c1a0b02dd0682c1edc1a0b0abb0682c102c1a0b040f0682c20ec1a0b02350682c0eb41a0b0d050683c341c1a130ab90684c25741a130d090685c059c1a15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7510000c1d7c0003061b0000c1d8c000305ef0000c1944000307ff0000c277c00030a450000c20ec000304170000c0144000302a50000c3374000307ad0000c0554000304e30000c05840003015d0000c2d8400030a470000c10bc00030cd50000c31c4000303b10000c17dc000306030000c000403bf016900efc06dc03bf060500efc0c940e0d01b781d6806de0282053680b4c077c02d301e104fc40556002a0155855280556198a01558213805560532015581488055602a2015580aa805a6199601698223805a60f2a01698600805a615ba01698079821ba00a30cc50028c33c400a306350028c015c00a30cb10028c101c00a304030028c0ffc00a3079d0028c00a400a3044d0028c11bc00a3) (ReplayFast.packedGroup 2 0xc015c000301670000c33c4000306350000c2a9400030cc50000c109c000304250000c0b7400030cb10000c0a64000304070000c100c000305fb0000c0ffc0003079d0000c2224000300150000c00a40003037f0000c113400030ba70000c0c540003046f0000c103c000306190000c1ca40003))))
def a0 : List (Nat × Nat) := [(0,0x65c05b027c082021), (43,0xe105b027c082021), (122,0x73f36d1abc38a0fe07c035018009f04c825c10005402080ec06e030), (179,0xe004f8260082021), (180,0xe406f037419e0cd063031415e084), (181,0x1c80cf06582e81600af05602a411c084), (186,0xf107703841a00cf06683141600af054828013e09b04c825810c084), (190,0x1ac0cba1c507f038419e0ba05b02c015e0ad050027c132084), (219,0x1b80cd056828013a094), (237,0x1ac0cba1c507f03f01dc0e106783201740a004f8268132084), (563,0x3c41c20c905802a4140099), (1377,0x26c0e406782d81600af056827c1320970420104076037), (1484,0x2aa04d816c09f04c825c10804101d80dc052004), (1666,0x1da8cba5fa0e283e01c20cf05f82d815e0ad050027c13a0980480210082031)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf10000c18d4000304a30000c0004001b00570006c054c001b039f0006c28d4001b05d30006c06c4001b000d0007c102c001f07b70007c103c001f000f0014c0a9c005300150014c25bc0053096b0014c1e740053095d0014c1fdc005306d10014c1694005303850014c1d74005309db0014c16ac005306ed04144003e001a000f82058003e081e000f82378003e19e2000f831a8003e0946000f86628003e0e9a000f83aa8003e0002000f85528003e084e000f814c8003e05ba000f802b8003e02a6000f81cf8003e1882000f84ef8003e0ba6000f841d8003e0fc2000f814a8003e146a000f80d58003e0362000f81568003e12ce000f82028003e0802000f842b8003e084a000f86588003e008a000f82268003e0056000f80148003e10ca000f83ce8003e1602000f860d8003e07fe000f82178003e0806000f822a8003e001e005180288113a008b0aa50022c3314008b09670022c1014008b04010022c33c4008b000d0022c102c008b040f0022c18f4008b07910022c18d4008b06390022c0c6c008b0b390022c128c008b07b70022c24c4008b04170022c0a64008b02dd0022c0004008b00570022c054c008b039f0022c3104008b07350022c10e4008b074d0022c1d54008b04270022c277c008b05d30022c20ec008b07e10022c0a54008b0a350022c06d4008b01ab0022c06c4008b02ad0022c215c008b04250022c0b6c008b0cb10022c3324008b0bf70022c33ec008b0ce90022c2224008b0cfd0022c113c008b02d90022c0ffc008b03410022c1154008b0a750022c1ec4008b00510022c01f4008b00590022c2084008b04850022c10f4008b032b0022c0cfc008b00550022c0404116d000d800080036154a000d866280036084e000d814c8003605ba000d802b8003602a6000d81cf800361882000d84ef800360ba6000d841d800360fc2000d851a800360356000d80d880036055a000d82638003619e2000d831a80036084a000d865880036080e000d82fe800360806000d86698003619f6000d82fc800360682000d81ff800360f3a000d8444800360052000d8006801160a960045860d8011602c20045822680116174e004584148011613ba0045823780116160e00458142801160dca004581b580116077e0045830c801160e52004583a88011613da0045824a801160c06004580c9801160bde0045823580116008a015184058054605520151802c82fa200af0001002bc33c400af0635002bc128c00af0aa5002bc331400af0967002bc101400af0401002bc215c00af0427002bc109400af02dd002bc32c400af0299002bc21ec00af085f002bc059c00af03ff002bc08d400af0cc9002bc33e400af0403002bc20ec00af08db002bc101c00af07e1002bc306c00af044f002bc102c00af07b7002bc1d5400af0727002bc1d3400af0931002bc337c00af0295002bc103c00af0abb002bc264c00af0417002bc0ab400af01b1002bc18f400af0639002bc33d400af0455002bc1e4400af0a79002bc29d400af0051002bc0a9c00af07f7002bc25ac00af0385067640146085e0051802280146084a005183d78014606820051853b80146065606c68000c33c4000306350000c128c00030aa50000c3314000309670000c1014000304010000c215c000304270000c0b7400030cb10000c0a64000300570000c059c000300010028c102c00a307450028c1edc00a307270028c1d3400a30cdf0028c103c00a3083b0028c277c00a302ad0028c11bc00a3044d0028c00ac00a300290028c219400a3079d0028c2c0400a3037f0028c0ffc00a304030028c014402a301af00a8c113c02a3097900a8c054402ab016100aac2d8402ab0a4700aac256402ab0c7100aac05a402ab01b700aac114c02ab0abd00aac340402ab008105cf4054605320151866280546154a01518213805461962015184b380546080a015182008054619e20151831a8054600ae01518000805460816015182078054608de015182268054610ca015180b38054600a20151866e805460946015183db8054613c2015181bf805460e4e015184ef805460e8a0151841d8054605ba015182718054617d6015180a88055610520155852380556199601558464805560eba015580aa80576054e015d84b680576157a015d84ae8057619c6015d824f805760a660a3c80aac000402ab0cf100aac18d402ab04a300aac331402ab0cb100aac2a9402ab096700aac101402ab040100aac015c02ab040b00aac103c02ab046f00aac113402ab086500aac0a6402ab042700aac059c02ab072700aac1d1402ab083b00aac054402ab0a4700aac20a402ab08c900aac1d7402ab002900aac1e7402ab03ff00aac100c02ab085700aac337c02ab005100aac06bc02ab044f00aac337402ab037f00aac12fc02ab0b0100aac00ac02ab07b700aac24c402ab041700aac1d3402ab073500aac105402ab0b9f00aac03d402ab007f00aac338c02ab0b99022840146196200518678801460c6a0051802b8014600020051820580146081e0051823780146089a00518014801460f3a005181ff8014602ce0051855280146198a005184b380146080a005182008014610ca005181bf80146097e00518015801460c7a005183c8801460c72005182518014619be0051815680146084e005183a2801461076005183a6801460e4e005183aa80146084a0051814c8014608aa005183d78014614ea005180288055602be015580b08055617f2015585238055618e207f68028c32c400a30aa50028c331400a309670028c101400a304010028c33c400a300010028c102c00a3040f0028c18f400a307910028c18d400a306390028c109400a304a30028c1d3400a30a750028c1d5400a307af0028c015c00a3046f0028c113400a300290028c12fc00a3033b0028c2c0400a308650028c00ac00a30cdf0028c0ab400a304270028c1c9c00a309df0028c1d1400a3083b0028c059c00a302990028c138c00a30beb0028c0a4400a301510028c1e1400a303fb0028c00d419ed) (ReplayFast.packedGroup 4 0x8810014c1e5c00530c430014c11d4005304730014c07fc005300230014c004c005306050014c0a5400530b9b0014c13d4005303430014c0c94005302b50014c07b4005300290022c1134008b0b2f0022c2cc4008b0c2b0022c22ac008b06470022c133c008b06cb0022c1854008b065f0022c27bc008b0c070022c1e4c008b07a70022c30e4008b06530022c0ff4008b09230022c012c008b0c5b0022c031c008b04ab0022c024c008b003b0022c0c44008b0c6d0022c032c0b8500298552800a6083e00298212800a600260029814c800a6000200298006800a6001e00298155800a605ba002981b0800a6084e00298107800a609da00298412800a605b200298148800a600ea0029867b800a600ee0029804d8157a001f041f0007c0b74001f0a6d02e940036083e000d816e8003606c6000d81b08003616a6000d826a800360bb6000d814180036154a000d84b380036080a000d820080036084e000d8212800360002000d814c800360fe6000d8441800361876000d8496800361886000d85b28003603fa000d81ff8003613ea000d822980036054e000d827a800360806000d822b800360686000d814580036028a000d8203800360676000d83a1800360e8a000d8579800360946000d833d800360cfe000d83c0800360c6a000d86548003600fa000d803a8003605b2000d829d8003609da000d851080036045a000d810682b6a00030aa50000c0a6400030cb10000c3314000302dd0000c259c0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0014c107c005305db0014c0a64005300010014c003c00530b8b0014c2a94005309670014c2dbc005303a50014c0e8c005303910014c186c0053046f0014c0b74005303630014c0d84005302db0014c06fc00530b530014c1354005302830014c109c005304250014c100c005305fb0014c17e40053071d0014c0ffc005306030014c29a40053) (ReplayFast.packedGroup 0 0x53))))
def a1 : List (Nat × Nat) := [(0,0x27c082021), (6,0xb604c0214082021), (7,0x1700b60500278132085), (20,0x18d016c0ae0428104060021)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b81a18026e08aa009b849f8026e0802009b84968026e001a009b84188026e16de009b842b8026e084a009b816e8026e0532009b83db8026e0eaa009b83938026e0e9a009b84988026e14fa009b803b8026e05b2009b826b8026e00f2009b803e8026e01d2009b80888026e0122009b831c8026e0c6e009b80498026e18e6009b813c8026e0502009b82288026e0ff6009b83388026e00ae009b82e68026e0c7a009b801e8026e114e09c6802bc0a0400af005702144024e13de0093828d8024e19460093809e8024e086e009382e48024e086a009382358024e131e009384528024e002608ac8048c215c012303430048c2a940123033b0048c0b64012304d70048c03a4012304270048c101c012307270048c27d4012301fd0048c102c012304250048c0a64012306350048c0244012704290049c2b8c012702770049c0a04012704190049c18940127041b0049c1f34012700d10049c122c086d0091831a80246080e0091839380246154a009182138024603fa0091814c8024605ba009183db8024614fa0091819d802461886009180148024600ae051a803bc27d400ef0551003bc2c4c0761005782038015e0e6a005783aa8015e05b20057813c8015e04fe0057820d8015e19ca04188014c102c00530aa50014c109c005304250014c0a6400530c730014c328c005307cd0014c04f4005307530014c03740053011b0014c209c086d000d855280036083e000d84b380036080a000d820080036084e000d82128003605ba000d816d800360002000d814c800360bb6000d826a8003616a6000d80df8003606ca000d8006800a6001e002981c8800a60556002981d1800a6074a002980148015e13c20057802b801de14d20077852b801de10c6007781ff801de08a200778667801de0aaa007783fa801de08060077822b801de0576007785cd801de052a00778203801de0e8a007785a7801de15e600778251801de0cda0077830b801de0c6a007784fa801de045a00778214801de08320077856d801de068a0077803b80246157a00918229802460ff60091835c802460d0a0091807f80246163a009180488024e0212009380858024e0b820093803a8024e11c6009380598024e055a009383458024e08360093813c82d2a00ef0367003bc0d8c00ef0179003bc222c00ef0631003bc061400ef02c9003bc1a2c00ef06f5003bc042c117d005780148015e001a0057814c8015e0002005780078015e074a005781d18015e07220057820f8015e0c36005782378015e05ba005781b18015e06c2005781b28015e05b6005780df8015e16a60057826a8015e0bb6005785528015e12ce005782028015e084e005782128015e1886005785b28015e028a005784498015e054e005782a98015e0562005780fe8015e12fa005780288015e199e005782aa8015e0fde005783fa8015e1736005782818015e00ae007783cb801de07ce007781ff801de08a2007781a1801de08060077822b801de080e007783a2801de169e00778579801de09460077833f801de0d1600778336801de099e0077831a801de08ee0077834c801de115e00778426801de172200778384801de083600778070801de01f200778156801de04c600778448801de14760077812d81c4a00af0aa5002bc109c00af01fd002bc0ac400af0c43002bc186c00af046f002bc135400af05db002bc109400af0023002bc007c00af066d002bc2f0c00af044d002bc2cbc00af08ab002bc1d1400af04cf002bc27bc00af0407002bc301c00af0477002bc100c00af0603002bc181400af0343038440146154a005184b380146080a0051820080146000200518440801460f52005181ff801460cda00518201801460e8a04068014c0034005302990014c00040053000f0014c0e8c00530aa50014c107c005309670014c109c005302dd0014c00a400a302a70028c005400a307f70028c2d940f3900298006800a6083e002982ed800a6053200298000800a6001e002985c5800a6154a002984b3800a616de002981d2800a605560029826a800a605060029842b800a6084e00298212800a605ba0029801480146080e005183a28014615e600518251801460cf60051833f801460f02005180288015e1886005780228015e05160057802b801de0cda00778568801de0046007783cb801de07ce007781ff801de06860077822b801de09ae0077803e832a200af0aa5002bc107c00af0425002bc109c00af0299002bc0b7400af000d002bc176c00af0001002bc003c00af0b8b002bc014400af0045002bc07b400af01ff002bc310c00af03a5002bc00a400af0407002bc1d1400af04a3002bc18d400af0429002bc135400af0af3002bc0b6c00af0b4f002bc259c00af0b6f002bc0aac00af0391002bc06fc00af0b53002bc215c00af0055002bc015c00ef0ccf003bc155400ef0b9b003bc08b400ef020f003bc304400ef04ed003bc135c00ef0279003bc044400ef0819020d4015e05320057820f8015e05ba005785528015e084e005780068015e0bb6005780008015e001e005785c58015e00a2005780228015e0516005786218015e0052005782038015e0e8a005783c08015e0cfe0057833d8015e09460057826a8015e15e6005784b38015e16de005781558015e0506005782028015e10ae005782128015e1102005785928015e07fe0057826b8015e08ae0057803e832a200ab02d9002ac2e0c15b50051855280146083e005184b380146080a0051820080146005200518203801460e8a0051833e801460f2200518251801460c6a0051833f801460cf6005182ed8014609aa0051857980146001a0051814c80146000200518007801461716005185b780146074a005181d1801460556005181c88014605ba005181b08014605060051821380146084a005185348014614ae005184318014607fe00518228801460cda005186678014608ae0051822a80146005a00518666801461442005181078014614ea005183d38014615b6005184128014605220cf68022c07fc0aa5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x92d007fc109401ff02dd007fc0a6401ff0429007fc02cc01ff068b007fc31cc01ff0451007fc1fec01ff0671007fc02ec01ff02d9007fc2b6c01ff076f007fc2a5401ff022d024d402ee068600bb842b802ee084a00bb816d802ee09ae00bb8388802ee00fa00bb81a6802ee017600ff82e6803fe007a06848059c0cec016703430059c215c016704270059c1094016702db0059c03740167011b0059c135c0167007d0059c03a4016709450059c296c016707330059c250c016706c70059c00dc0167003d03424026e154a009b820f8026e084e009b80fe8026e0002009b84418026e07fe009b82018026e080e009b82058026e081e009b84b38026e08ae009b819d8026e080a009b86218026e08a6) (ReplayFast.packedGroup 2 0x15181a18054615c6015182db8054608320151815d8054601a20151823d80546067206f6807fc128c01ff0635007fc2a9401ff0427007fc07f401ff033b007fc259c01ff0001007fc220c01ff03ff007fc115401ff0403007fc310c01ff093f007fc101401ff0453007fc100401ff))))
def a2 : List (Nat × Nat) := [(6,0x5b0214082021), (20,0x3819ac0cba1c506802a413a09104701e408203e01c00bc05a021), (34,0x3c419e0c5050024411c085), (40,0x38a0e004e0214082021), (42,0x76b07c03841bc0cf04c8244102041), (43,0x76b35818d438a101078838418004101f00dc06002f), (59,0x2000e4070835019e0c50500274122084), (72,0x70335818d438a10107082b813a091047010407c03701800bc05a021), (73,0x1c5cd606870b804b81e00d006002c415c0ac050027813a09104702000e406402780f806e03001780b4024004), (77,0x358038416c0ae04c0244082021), (89,0x35898d438a0c003c81c408203e01b80c005e02d), (93,0x1ac4c6a1c506002000f204101f00e006002f01680a404c024), (127,0x1ac438a0f807082b813009102080f806e021), (168,0xed617c09603e41c20de068028010007102080bc05a00c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af0048c0b64012300750048c03240123007d0048c180c012304030048c115c012304550048c101c0123009100dac015c036b040b00dac1d54036b074d00dac0c6c036b040f00dac2ce4036b063900dac1ebc036b0aab04c7406be0ede01af84fa806be09da01af829d806be041e0a208064c0584019301670064c0d0c01930aa50064c107c019309670064c0a64019304270064c0004019308810064c31cc01930be30064c1e5c01930b6f0064c0034019304250064c0b74019300750064c01e40193007b0064c0424019301110064c06bc019306130064c17e4019304070064c102c019307b70064c1d54019307270064c1cd4019309310064c103c019300770064c105c0193046f0064c09e40193027f0064c274401930b150064c06c4019306350064c18f4019309350064c18e4019300c900dac0c24036b042b00dac1924114100c982fc80326080e00c9820580326081e00c9819280326166a00c983278032618da00c9840380326061600c981ab803260192057880d8c04240363007b00d8c0c94036302db00d8c10a40363041900d8c242c0363035700d8c198c0363062f0469406be154a01af820f806be12ce01af814c806be084e01af8000806be110201af8639806be17c601af85b7806be02ce01af81a1806be00ea01af8088806be00fa01af83cb806be03fa01af8006806be106201af8212806be05ba01af8009806be0fd601af83c9806be07fa01af80c9806be080e01af8205806be0f6e01af83aa806be0e4e01af839a806be0e9a01af8207806be00ee01af813c806be162a01af80d5806be162201af8541806be01be01af820d81eba0357040700d5c102c0357040f00d5c1d540357042500d5c004c035706b100d5c015c0f5d0193803f8064e00fa0193803c8064e083e0193816d8064e0bf60193838e8064e0dd2019382568064e0e36019383268064e050e0193801d8064e105e0193827a8064e0266042e80b3c2a9402cf041f00b3c259c02cf029900b3c109c02cf000100b3c220402cf0c7300b3c2f8c02cf079700b3c00a402cf0c4300b3c2dbc02cf000d00b3c101402cf042500b3c0b7402cf060500b3c17c402cf040300b3c115c02cf045500b3c00b402cf040700b3c004c02cf040b00b3c1edc02cf075500b3c1c9c02cf040f00b3c01dc02cf02d900b3c015c02cf07af00b3c2fe402cf0cf700b3c24ac02cf029100b3c25a40eb90161855280586083e016182138058603fa0161801480586001a01618418805861886016180008058612ce016185b780586080a0161842b80586084a0161816e8058605b60161814c8058601360161844080586164a016181ff8058608a6016182018058608ae0161822a80586080e0161819d805860816016183db805860eaa01618393805860e9a0161849880586081e016184fa8058619d20161816c8058609ae0161803e8058601d2016180af805860ea60161806e805860b920161807f805860cc60161821482dc202bf000100afc220402bf03ff00afc100c02bf040700afc102c02bf040f00afc30fc02bf07cd00afc197c02bf063700afc263c02bf09ef00afc10d408d500ff806e803fe0b9200ff84c68198a01370155004dc0dfc01370b7f004dc2a8c0137013d004dc146c01370b8d004dc21a4013703df004dc313c01370371004dc0ec4013703d3004dc0f64090500298552800a6083e00298213800a6001a00298418800a6188600298000800a612ce002985b7800a6080a00298200800a6084a0029814c800a6137a00298441800a6125a002981ff800a608a60029849f800a608060029822b800a608aa002981a1800a6080e0029819d800a6081600298207800a608de0029804d800a614fe00298336800a6089a00298455800a60eaa00298393800a60e9a00298365800a613de002983d3800a6186a00298544800a6005200ff8639803fe13e200ff8228803fe153200ff8541803fe058a00ff803e803fe009200ff8025803fe00ea00ff864f803fe05b200ff8143803fe09fa00ff827a803fe059200ff814481c8a00530aa50014c107c005309670014c1014005304010014c0004005309bd0014c220c005303ff0014c100c005304070014c102c0053040f0014c11bc0053009b0014c1134005306350014c2dbc005304270014c0034005308310014c24b4005304570014c29fc0053066d0014c22ac005307270014c30d4005304550014c10940053074d0014c2a2400530029007fc10a401ff02dd007fc0a6401ff0b73007fc27bc01ff0755007fc1e9c01ff033b007fc310c01ff0453007fc1f3401ff0155007fc146c01ff0753007fc04cc01ff013d007fc1d7401ff0437007fc090401ff0827007fc225401ff02d9007fc2f3c01ff0ad7007fc084401ff03dd007fc230c13b900298552800a612ce002981ff800a608aa002984f7800a6084a00298201800a6080e002983aa800a60f4e00298365800a60e9a00298205800a6081e0029819d800a6080a00298621800a608a6002981a1800a6127e00298014803fe08a200ff854c803fe150600ff8063803fe095600ff8025803fe0cc600ff801e8176201370aa5004dc107c01370967004dc000401370883004dc0ffc01370455004dc115c01370403004dc310c0137093f004dc101401370453004dc10040137092d004dc109c0137000d004dc20c401370b6f004dc1094013702dd004dc0a64013701fd004dc026c01ff00ff00afc057c02c3028100b0c1dbc02c309f500b0c290c02c3020d02764057e05a6015f85528057e084e015f80fe8057e1886015f82128057e05ba015f814c8057e0d16015f80aa8057e0512015f809e8057e02ba015f816c8057e0232015f83b78057e17720bba80aec2a9402bb042500aec037402bb04a300aec18d402bb033b00aec0d0c02bb085700aec109c02bb02db00aec0a6402bb04d700aec01ec02bb00e900aec042402bb094500aec054c02a101558279805561946051a80a9c128c02a7063500a9c0af402a709f500a9c08cc02a702b300a9c21340835) (ReplayFast.packedGroup 3 0x91820280246084e009182128024605ba0091816d802460532009180b080246012200c981ff8032608a600c982018032608ae00c9822a80326068600c9820380326067600c98205803260f6e00c983aa803260e4e00c983a680326081e00c984fa80326192a00c986748032608a200c983388032605b200c9813c8032600ae00c9803a80326063600c9831a803260c7a00c983d78032600f200c9803e8032600fe00c9808880326167200c9831c80326114e00c985af803260356079a8048c058401230aa50048c107c012304270048c07f4012300290048c0034012308310048c0004012309670048c2dbc012304250048c0b74012302990048c220401230c730048c2f8c012301670048c0d0c0123))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x161843a8058613ea016185d2805860b6e016184258058604ee016180aa805860a36016180f2805860f0e016183ae80586073208768064c107c019304270064c07f4019308310064c0b74019306cd0064c19740193009b0064c0474019305930064c0f0c10950091801480246083e00918621802460002009185528024612ce009185b780246001a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x918006802461062009186218024605ba0091800080246053200918048805860436016181d2805860192016184408058607fe0161820180586080e016183db805860e4e) (ReplayFast.packedGroup 0 0x246154a0091820f80246084e009180fe802460052))))))
def a3 : List (Nat × Nat) := [(20,0x16c0ae04c0244082021), (72,0x358038416c0ae0488104060021), (77,0x1e00e106803141800ae056028013a0990488238108030), (100,0xf9070830016c0ae056028013c09d04c8244108030), (127,0x1ac0cba1c50b802000f207102780c005e02d), (169,0x35883841be0cf06002000dc06402080f006e030), (170,0xf0068030015c0ac050024411c08c), (174,0x35898d438a0f9070834010007102080f806e03001780b404200c), (175,0x1c5c25c0f004e01c00c804f02080f806e03001780b4042004), (201,0x18d0afc14106802d815c0a8050027412208e04200f807003001780b405200e), (215,0x100070834019e0c5050027413204f), (216,0x3b59ac0cba1c50a083f01f008001e00c005a029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2300b0c00a402c3088100b0c0dfc02c3009100b0c003402c30aa500b0c107c02c3042700b0c0b7402c3029900b0c113402c30ad500b0c18d402c309e900b0c2b6c02c3077700b0c0ebc02c308f900b0c0ec402c3054100b0c169c02c30b1900b0c20a402c309dd00b0c055c19a9015f82018057e0c06015f82fc8057e00fa015f80c98057e0fd6015f83c980ff202bb009100aec00a402bb0aa500aec107c02bb042700aec003402bb083100aec310c02bb000100aec259c02bb0b6f00aec101402bb02dd00aec0a6402bb015d00afc0ffc02bf045300afc100c02bf045700afc115402bf040700afc102c02bf07b700afc1c9c02bf040f00afc2b1c02bf046f00afc068402bf016100afc323402bd01a1855280686188601a1814c80686084e01a1843a806860a3601a181d180686025601a180aa80686081601a182078068608de01a183db80686126201a1820b806860e9a01a183aa80686067601a181a180686084a01a180008068612fa01a1803a8068600fa01a180748068601ee01a180af80686027a01a1834780686086e01a1815b806860b9201a18458806860f9a01a1858b806860c72009280afc0cec02bf034300afc2a9402bf007500afc03a402bf007d00afc102c02bf040f00afc11bc02bf07b700afc24c402bf074d00afc1d5402bf096700afc101402bf040100afc109402bf000100afc1ea402bf015f00d0c22ac0343044d00d0c0374034309ef0490405760052015d820f805761886015d800680576154a015d82138057605ba015d816d805760002015d814c805761102015d83cb8057602ba01a181d28068602c201a1820380686034201ab81d9806ae037601ab80dc806ae182e01ab864e806ae188201ab86268164a034305fb00d0c0cec0343041f00d0c310c0343040300d0c18140343002900d0c0e940343002300d0c024403430aa500d0c109c0343000d00d0c20c40343000100d0c259c03430b6f00d0c1094034302dd00d0c0a640343016700d0c146c0343060300d0c2dfc03430c1900d0c2dcc0343032500d0c254c03430c1300d0c0a1c1865016781d28059e06fe016784188059e083e0167816e8059e0256016786718059e07be016783c38059e0782016785098059e0b26016781b88059e0dc2016785638059e11fe086680b0c0e9402c3037f00b0c109c02c3083100b0c0b7402c307b700b0c1c9c02c3087500b0c2b1c02c3051b00b0c055402c3012b00b0c338c02c3013d0433405760002015d83cb805760046015d8440805760122015d855280576083e015d821380576001a015d8418805761886015d84b38057616de015d82128057605ba015d814c8057602ba01618203805860816016183db805860eaa01618393805860e9a0161820780586158e01618237805861756016184558058602aa016184be80586089a016185df8058613de0161809e80586099e016183e680586086e01618603805860ea60161823b80586067e016183a780586104e016180728058605fe016183dd80c0202bb000100aec1e5c02bb002300aec00a402bb088100aec0dfc02bb009100aec107c02bb0c4300aec2a9402bb096700aec2dbc02bb000d00aec109c02bb042500aec0a6402bb040300aec17ec02bb060500aec0cec02bb034300aec057402c301f500b0c07e402c30b8d00b0c2cbc02c30b5500b0c305c02c3046f00b0c22ac02c30ad300b0c25f402c3044d00b0c27bc02c3012b00b0c31d400e9015d82fd805760676015d820f805761886015d8201805760c0a015d82fc805760052015d8000805761102015d81bf805760122015d855280576084e015d8006805761062015d816e805760532015d80aa8057616fe015d8144805761546015d809e805760a36015d80a680576171a015d864e8057607be015d8569805760d1e015d81b88057607da015d84ce80576039e015d8241805760726015d81c680576072e015d814d8057602ba0161816c805861792016184be805861812016182378058611860161830c82b7a02bb034300aec000402bb079700aec008c02bb088100aec2a9402bb041f00aec259c02bb0b6f00aec109402bb007500aec01ec02bb00e900aec15b402bb02a100aec00e402bb00b500aec17f402bb030d00aec03fc061d00b580b1802d60d4a00b580d0802d6035205428048c00a401230aa50048c107c012304270048c0034012308310048c310c012309670048c0a64012301fd0048c0244016b02a7005ac2afc016b012b027b40246012200b58251802d60c6a00b58552802d6083e00b58213802d603fa00b58014802d6001a00b58418802d6188600b58000802d612ce00b585b7802d6080a00b58212802d605ba00b5814c802d6016a015d81ff8057608a6015d82018057608ae015d822a8057602c2015d8526805760832015d80ae8059e1096016781408059e0ede09f480aec2a9402bb042700aec07f402bb0c4300aec0a6402bb068b00aec055402bb011900aec0a2402b90161855280586083e016184b380586016a016181ff8058608ae0161819d8058608aa0161820180586080a016186218058608a6016180488058609460161831a805860052016180008058616de0161800680586084e016182128058605ba0161814c80586085201618059805860d16016180648058608a2016183fd805860ce20161805d8058605b20161802a805860ede09f48064c3274193500b58048802d6094600b5831a802d60f0200b58552802d6083e00b58213802d603fa00b58014802d6001a00b58418802d6188600b58000802d612ce00b585b7802d6084a00b5816e802d605b600b5814c802d6110200b583cb802d6013600b58639802d6035e00b58064802d617c600b5816c802d604f200b5813f802d6085200b5820d802d6083200b5805a80586068a016181ab8058600ea0161807b8058602220161859e805860e7201618533805860f92016181a780586069a081e8048c00a40123041f0048c310c01230aa50048c109c012302990048c024402c302a700b0c21d41309) (ReplayFast.packedGroup 3 0x1ab8552806ae083e01ab84b3806ae001a01ab816e806ae084e01ab8014806ae053201ab8064806ae17c601ab8000806ae16de01ab8621806ae080601ab8302806ae068601ab8418806ae03fe01ab8440806ae084a01ab83cb806ae0bf201ab8009806ae02be01ab803a806ae0bf601ab81bf806ae05b601ab84f8806ae02c201ab8237806ae081e01ab80d5806d6076201b582fb806d6027a01b5848a806d6186201b582d3817f20357037f00d5c107c035702dd00d5c04b4035704f500d5c0a2403570aa300d5c070c035701a100d5c0ae40357077100d5c005c0357087f00d5c0ea40357016300d5c2a6c0357068900d5c0f2403e101a184ee8068602ae0cd480b0c0b6402c3000100b0c1e5c02c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ab8006806ae05ba01ab8014806ae053201ab8064806ae17c601ab85b7806ae188601ab8201806ae0c0a01ab81a1806ae106201ab8440806ae084a01ab82fc806ae002601ab80af806ae00ea01ab816c806ae179201ab80da806ae13e201ab80d58077e02c201df82058077e08de040e80dac0b74036b03ef00dac0fb4036b0ae500dac09341655) (ReplayFast.packedGroup 1 0x6ae154a01ab820f806ae084e01ab8048806ae03fe01ab8000806ae0f2e01ab8011806ae12ce))))
def a4 : List (Nat × Nat) := [(72,0x1c20b60570244082021), (90,0x36c1800bc05d82d81640ae055027813a03a), (100,0x78833c18a0a90500264122084), (174,0x35803c016c0ae0488104060021), (175,0x6342e805041a00b605702a014009d048823810803e01c00c005a00e), (176,0x37697401f00ee072035016c0ae0488204082021), (179,0x3e41a80cf05b02a414009e04e8264122084), (208,0x1b40d40648280132087), (213,0x18d0ba00f8078835016c0ae0488104060021), (218,0x1c508003c41ca0e0068033c0fc060)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1500aec188402bb04c100aec13a402bb04c500aec14c402bb015700aec0f1c02bb01d300aec279c02bb082900aec167402bb052300aec207402bb09db00aec077410a90091820f802460002009180088024614d2009181ff80246080600918203802460e4e0091855280246084e009184fa80246001a009183db8024605ba0091855d8024612ce0091822b80246067600918202802460802009183f98024610c6009181bf8024616de0091842b802460532009181d1802460076009183ae80246097a009181158024600520091803a8024609de0091828c8024608a60091804080246041e009184ee802460da6009184648024616d20091841480246052a00918091802460ee6009181c981e32007702190430400a6075a002980a0816c200230aa50008c107c002309670008c109c002302dd0008c0004002302990008c310c002300290008c0044007702a7001dc2afc0077093f001dc30a400770c9d001dc2dcc1101001180488004600520011820f8004618860011800080046154a001184b38004616de0011800680046080a0011820080046084e001182128004605ba0011816d80046053200118008800ee0cf6003b833e800ee0cda003b8015800ee0046003b83cb800ee0f1e003b81ff800ee08a6003b81fe800ee08ae003b822a800ee0686003b8417800ee0676003b803a800ee00f2003b803e800ee00fe003b801d805760d16015d80648057608a2015d83388057615ce015d85af805760e3e072e801dc2a940077041f001dc259c00770001001dc008c00770797001dc0ffc00770457001dc0cec0077002b001dc101400770c43001dc114c00770343001dc01d4007700e9001dc100c00770401001dc1ea4007704a3001dc18d40077067f001dc003400770427001dc1094007702dd001dc0b6c00770299001dc029c007700b3001dc037400770a9d001dc10a400770451001dc327402cd001180488004600520011820f8004618860011800080046154a001184b38004616de0011800680046080a0011821380046084a0011816e800460532001182088004602ba001180ff800460192001180b08004607fe001182298004608a2001183fd8004608060011822b8004608aa001181a180046005a00118203800460816001183db800460eaa001183a680046081e001184f88004608de00118008800ee05b2003b8015800ee1512003b8455800ee089a003b84f7800ee0c6a003b8220800ee0f4e003b82ba800ee1532003b8024800ee0096003b8162800ee09fa003b8462800ee177a003b8216800ee10d60ada8008c0584002303ff0008c100c002304070008c102c0023040f0008c107c0023074d0008c1d5400230aa50008c259c002304550008c115c002304050008c0034002302dd0008c109c002300290008c0a640023015d0008c0324002304510008c00b400230c430008c114c002303430008c2f8c002301ff0008c1044002300910008c0a4c002308310008c0a34002300010008c2dbc002304010008c10940023090f0008c01d40023042d0008c198c002300790008c01ec0023007d0008c01fc0023012d0008c26dc00230c9f0008c1934002304f50008c0c8c0023003d0008c00ec00230be70008c0a140023001100efc2a8c03bf080500efc1ea40ff10161855280586083e016182138058602ba016180ff8058601220161801480586001a0161816e8058600020161814c805861102016183cb805860046016180b08077e074a01df80ef807b603da02118203808460f6e021183938084613e2021180d580846025a0211810e81a3a03db000100f6c1e5c03db088100f6c2a9403db041f00f6c259c03db000d00f6c0b7403db042700f6c00a403db029900f6c032403db0be300f6c07fc03db083100f6c310c03db0b6f00f6c109403db040300f6c17e403db060500f6c004c03db034300f6c057c00e901df81d28077e154a01df820f8077e084e01df80ff8077e001a01df816e8077e05b601df80008077e053201df816c8077e179201df84358077e036a01df84f88077e035601df81d98077e037601df836a8077e10ce01df808e8164a035703a500d5c0dfc0357083100d5c0ec4035708fd00d5c23fc035709dd00d5c284c10a901618000805860f2e016180118058600520161855280586083e016182138058602ba016180ff80586001a01618418805861102016185bf8058606fe016184b38058605ba0161814c805860192016185f1805860122016186218058616de0161820280586084a016180d580586080e01618205805860f6e016183aa805860e4e0161839a805860e9a016182078058613e2016182378058617560161845580586089a016180b08077e177e01df84f78077e099e01df831a8077e180e01df80ef807b6068601ed803a807b600f201ed803d807b600fa01ed807b807b603c201ed8309807b605f201ed80d8807b6112201ed83bb807b60ff201ed83ae807b6086e01ed8065807b6025a01ed8391807b6051204f480f0c1e9c151901df82038077e081601df82078077e08de01df82268077e0c6a01df84558077e13de01df820f8077e084e01df84f88077e12ce01df85f18077e10ae01df82128077e05fe01df81808077e05ee01df83de8077e0f4e01df83d98077e19ce01df84928077e00fa01df81838077e089e01df803a8077e13d201df85a58077e068a01df8138810620357000100d5c1e5c0357002300d5c220403570aa500d5c107c0357096700d5c0034035702dd00d5c109c0357002900d5c0a640357015d00d5c032403570be300d5c07fc0357009100d5c20c403570c4300d5c2dbc0357042500d5c0b6c0357040300d5c17e40357060500d5c180c0357001300d5c0d0c0357032500d5c057c0357007500d5c0b6403570bc900d5c06d4035701ab00efc1d7c03bf01bb00efc0eec03bf03bd00efc06e403bf046f00efc2eac03bf08ab00efc2cbc03bf0af500efc113403bf0ad900efc27bc03bf044100efc1e9c03bf03af00efc14bc03bf07b300efc012c1779) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x65d00aec2b8c02bb05b700aec09dc02bb029100aec1e5402bb022b00aec1b7402bb075d00aec004c02bb013100aec19c402bb0cf700aec037402bb00df0172402460002009180088024614d2009181ff8024608060091820380246083e009183db80246154a009184b38024608ae0091819d8024608aa0091820280246080200918431802460fe6009185b780246001a00918212802460532009180488057608a2015d80ae8058608a6016181a180586121e0161803a805860cc60161803e8058601d2016182e482e1a02bb041f00aec0b7402bb042500aec109c02bb07b700aec1c9c02bb0abb00aec06bc02bb09f500aec0dfc02bb02db00aec0eb402bb002900aec2e3402bb075d00aec086402bb) (ReplayFast.packedGroup 2 0x48c107c012300010048c004401230a690048c0ffc012304030048c101c012307270048c1edc01230aa50048c259c012304570048c0cec012304550048c1014012304010048c218c012307f30048c2dbc0123000d0048c109c012304250048c0b74012302990048c2aec012309f50048c06bc0123009100aec1b3402bb))))
def a5 : List (Nat × Nat) := [(8,0xb60570244082021), (20,0xe106682b413a099), (29,0x1c20c90548280132094), (72,0x6b0078038416c0ae0400104060021), (213,0xf907703901a80d0067832018a0a004e8264122084), (240,0xeac7032fd155025c0ac054019009e03e01800bc01c004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af0048c15ac012300c5045840046001a0011855280046083e001184b380046080a001182008004605ba00118000800460532001180088024614d2009183f98024614ae009184318024607fe009181bf80246080600918203802460122015d815380576002a015d84b7805760fee015d849f805760746015d81d68057612ea015d80ae805de0cda0177801d805de0052017781d8805de10ce017781d9805de1882017780918164a02bb00df00aec0b8402bb05a300aec1b440eb900df81bf8037e007600df801481d7201230aa50048c107c012309670048c0004012300110048c29a4012303ff0048c115c0123033b0048c1154012304050048c1004012308630048c295c012307f30048c2dbc012304270048c1094012302dd0048c0b6c012302990048c024401bf04a3006fc19b401bf0635006fc057401bf01fb006fc333401bf01af006fc106401bf02d9006fc09e401bf0281006fc0d1401bf041b006fc10a401bf0075006fc03bc01bf00df00bbc03dc02ef011100bbc178415dd015d8048805760946015d831a80576154a015d820f8057612ce015d8202805760802015d8000805760022015d852b805760cda015d85348057607fe015d822b805760676015d822a805760806015d8431805760fe6015d85b78057610ae015d821380576084a015d814c805760d16015d806e8057602ba01778228805de0ce2017785c0805de08520177810d805de02ce017784c0830f202cf022d00b3c09f40b9d015d8048805760d16015d855280576083e015d84b380576080a015d8200805760002015d80088057614ae015d8336805760fe6015d84318057606fe015d80068057605ba015d816d805760532015d81d18057602ba016781e78059e037a016781e98059e07b20167838b8059e0a32016781d68059e12aa016785078059e0da60167832a8059e13ba016784148059e041e016780ab8130202bb029900aec2a9402bb041f00aec259c02bb040500aec100402bb000100aec004402bb07f300aec218c02bb037f00aec295c02bb009100aec19b402bb003b00aec0e8c02bb000d00aec0b7402bb02db00aec057402cf03b300b3c06ec02cf0c4100b3c164c02cf03690433405760122015d8251805760c6a015d855280576083e015d84b380576080a015d8200805760002015d80088057614ae015d83368057614d2015d81ff8057608aa015d822b805760806015d8431805760fe6015d85b780576001a015d82138057605ba015d814c805761576015d84fa805760762015d8115805760052015d82db8057608a6015d8059810a2012300010048c004401230a690048c0ffc012304030048c101c0123040b0048c103c0123046f0048c2a940123041f0048c259c012304570048c0cec012304550048c1014012304010048c295c01230b6f0048c0034012304270048c1094012302dd0048c1d54012307350048c1d34012307b70048c1c9c0123009100aec27c402bb049f00aec057402cf08ab00b3c113402cf0a8900b3c008402cf09ef00b3c133c02cf063500b3c1e9c02cf07bb00b3c012402cf016100b3c0b6402cf0bc700b3c2bfc02cf09e900b3c059c02ef067100bbc161c02ef02c500bbc1fa402ef032f00bbc252c02ef02d100bbc143402ef04e700bbc06a40a81016785528059e083e016782138059e0002016780088059e14d2016781ff8059e0806016782038059e0e4e016784f48059e05b20167816e8059e001a016783db8059e093e016784f88059e12ce016782028059e0802016783f98059e10c6016781bf8059e05320167851e8059e0952016780bb8059e02ce01df856d8077e104601df847a8077e0eba01df82a08077e03c601df80f38077e0752053680b3c107c02cf072700b3c1edc02cf037f00b3c109c02cf03af00b3c23a402cf024700b3c150402cf075d00b3c2c6402cf099d04304058607fe0161820180586080e0161820580586081e016184558058613de0161823780586089a0161820f8058612ce0161822b80586084a016183d3805860f76016180248058600fa0161831a80586099e0161819d80586080a016186738058600ea0161857f80586066a016181a180586068a01618229805860832016182e8805860afe016181628058602ee07e880aec107c02bb02dd00aec003402bb0aa500aec109c02bb000100aec004402bb0a6900aec0ffc02bb040300aec101c02bb072700aec1edc02bb009100aec127c02bb074d00aec1d5402bb040b00aec103c02bb096700aec115c02bb033b00aec115402bb040500aec100402bb07f300aec218c02bb037f00aec2dbc02bb042500aec0a6402bb09f500aec06bc02bb02d900aec015c02bb063500aec18f402bb07af00aec18e402bb079100aec29d402bb0bf900aec1b4c02bb09dd00aec083c02bb0a0100aec08ac02bb075d00aec218402bb01c100aec19c402bb0bff00aec0a4419ed0091820f802460002009180088024614d2009181ff80246080600918203802460e4e009183db802460816009182078024608de009185528024612ce00918202802460802009183f98024610c6009181bf80246001a0091821380246084a0091816e802460532009180488057605b2015d80728057612fa015d856b80576179e015d81d28057613d2015d84f38057611d2015d81ee8057613fe015d83b481d7201cb0abb00d7402460002009180088024614d2009181ff8024608060091820380246083e009183a6802460e6a009183aa802460816009182078024608de009185528024612ce0091822b8024606760091822a80246080a009182008024614ae009185b78024610ae0091821280246012200e5845580396089a00e585448039613de00e58267803960c6a00e583e6803960f4e00e583a980396004200e58492803960f7600e5867380396089e00e5803e8039601ca015d857f8057600ea015d82ae80576150e015d81a2805760592015d8214805760832015d81378057607ba015d81318153a004300010010c295c00430bb10010c00840f31) (ReplayFast.packedGroup 3 0x15d803c8057600f6015d8074805760212015d80ae805de14860177813e805de0b6e0177813b805de057601778115805de086e0177863b805de0e6e01778640805de17ca017783e6805de0d9e017782f3805de01fa051080aec044402bb007b00aec01e402bb02d900aec1edc02bb093100aec105c02bb040b00aec103c02bb073500aec0cec02bb034300aec024402bb02af00aec198c02bb015d00bbc1f3402ef095d00bbc22c402ef01b100bbc2cd402ef027300bbc249c02ef041b00bbc31b402ef093900bbc18b40ac1015d80748057600f2015d83418057601a6015d840680576155205808048c1edc012309310048c105c012304110048c1d740123042d0048c04f4012304f50048c0a1c0123))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15d8393805760802015d8496805760532015d816e80576001a015d821380576105a015d80fe805760f6e015d853e80576030e015d83fd8057608a2015d803b8057605b2015d849880576082e015d863e8057613ea015d820580576081e015d839a805760eaa015d822b805760676015d8229805760686015d842b80576084a015d816d8057609ae) (ReplayFast.packedGroup 1 0x576083e015d8621805760002015d844180576154a015d84b380576080a015d80088057607fe015d820180576080e))))
def a6 : List (Nat × Nat) := [(8,0x5b02b8082021), (16,0xba45550700240082021), (72,0x358197438a12807c03c01a00c8050027412208e01c00c0052024), (111,0x6b032e87141c20ad054828013a099), (114,0x4001c80e106a033c18a0a004e826410804f), (174,0x6b007082d813009102080f8060021), (176,0xba255407883b81c00d006002d8100064030015008203e01800bc01c004), (179,0x7e83e41c20d8067828013a04f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d825e805760456015d827780576041e015d84ee805760da6015d84648057603aa015d846380576173e015d8227805761052015d84fc805760102015d82eb805760392015d81b68057613b6015d82a48057617fa015d81c88057603ce015d83b980576052a0916800cc00440033000d000cc2a940033041f000cc109c003302dd000cc000400330299000cc006402bb015d010fc0dfc043f0235010fc087c048303a50120c1b340483065d0120c313c0483011d0120c164c048303b30120c0f1c0483074b00f6408d606fe023580fe808d6105a0235816e808d605b6023583db808d60e4e023580f6808d613ea023581f5808d6025a0235850a808d6189e02358617830b2043f0299010fc107c043f02dd010fc2a94043f0425010fc109c043f01fd010fc0064043f015d010fc06bc043f02d9010fc0044043f000d010fc20b4043f0b7f010fc062c043f0967010fc309c043f0be3010fc310c043f02db010fc0004043f0407010fc100c043f07a1010fc1814043f0603010fc0d0c043f0325010fc01d4043f007b010fc087c046b03b3011ac0ee4046b03bb011ac06f4046b01b9011ac13bc046b0623011ac2784046b04dd011ac07ac046b01e9011ac14c4046b05a1011ac0ebc046b0811011ac11cc046b0289011ac0534046b0aa3011ac04cc046b0723011ac15b4046b0825011ac0dc4046b0767011ac0b24046b02a1011ac148c046b07df04ed4087e0032021f80ae8087e06fe021f85528087e083e021f82138087e03fa021f80068087e0022021f84168087e05ba021f816d8087e0532021f84fa8087e043e023581f6808d607d602358096808d6142a02358627808d6185e0c2c810fc2a94043f041f010fc259c043f0299010fc0044043f0427010fc0064043f0c27010fc2f8c043f02dd010fc1094043f01fd010fc0574043f01af010fc0b64043f0001010fc101c043f07a1010fc310c043f0403010fc1814043f0343010fc01d4043f0109010fc01ec043f0079010fc180c043f0325010fc0ffc043f0797010fc17ec043f000d010fc20b4043f0b7f010fc062c043f02db010fc07b4043f02c1010fc0fbc043f0751010fc2ca4043f046f010fc195c043f0211010fc1f34043f08b1010fc18dc043f076b010fc2cd4043f09ef010fc31ac043f0435010fc1b7c043f04a5010fc09cc043f0c6d010fc1b3c043f090b010fc26ec0f69021180748084600f20211816c80846083e021185cb80846173a021181398305203db09f500f6c0dfc03db01fd00f6c20b403db03b100f6c23f403db08ff00f6c1a6c03db0a5300f6c277403db0391026240576154a015d820f8057612ce015d814c805760022015d8213805760032015d86138057617c6015d80fe805761886015d800680576105a015d82028057605ba015d8000805761102015d85928057607fe015d820180576080e015d83db805760e4e015d84fa805761932015d86748057605b2015d80e3805760eba015d847e8057614a6015d85628057603be015d80ae807b6043601ed81d2807b60b6e01ed8512807b6098a01ed80e2807b6078a01ed81cc807b609b6051280efc107c03bf042700efc01d403bf0b9f00efc0ab403bf0a2b00efc05fc03bf018100efc20a403bf01c904ed4071e13ea01c780fe8071e083e01c781f58071e12d201c780968071e0c4e01c782498071e17aa01c781af8164a02bb007900aec0a6402bb041f00aec2a9402bb042700aec006402bb000100aec220402bb03ff00aec100c02bb040700aec1c9c02bb09f500aec33a402bb01fd00aec004402bb0c9900aec1edc02bb074d00aec259c02bb045700aec310c02bb0c2700aec101402bb07fb00aec114402bb045300aec2c9402bb0be300aec104402bb000d00aec109402bb02dd00aec1d7402bb042d00aec23f402bb05c700aec294c02bb003100aec00cc02bb012100aec30fc02bb092700aec0fec02bb02c700aec072413b5012180748048605b20121820580486081e012183aa804861726012184bf8048604e6012180d88198200330aa5000cc107c00330427000cc07f400330c43000cc003400330011000cc20b400330967000cc101400330401000cc215c00330425000cc0b7400330001000cc0a6400330883000cc24b4003303ff000cc114c00330403000cc115c00330343000cc101c0033033b000cc102c00330755000cc1edc00330727000cc103c00330931000cc29f4003309f5000cc01dc00330c7d000cc105c00330187000cc0b6400330451000cc1fec0033015d000cc0ab40033001f000cc2d3400330061000cc016c003301a9000cc006402430a430090c09f40243021f0090c16dc024302770090c071c0243022b0090c0bd4024306df0090c19d4024307150090c1d7402430121054b400660db60019814c80066083e0019816e800660f6e001983938006600ee0019816c80066105a001980fe8006614fa001980c38006612620019820b8006618fa001984fa8006613c2001980bb80066055e001980e1800660cc6001980f880066003201df84588077e0dbe01df81788077e04e601df84f78077e05e601df821a8077e0d7201df818c8077e124e01df82218077e058e017280d4c0ea403530aa300d4c20a40353017f04e4405ce083e017381f5805ce06be017380b9806a6024201a98230806a60afa01a981db81642003302d9000cc1edc00330931000cc105c0033040b000cc103c0033074d000cc1d54003302db000cc0a6400330753000cc034c0033001900d4c09cc035308b700d4c2f94035300c304514006603520019831c80066003201df831e8077e0cc201df83c78077e090e01df83bf8077e07fa01df80708077e000a01df84178077e0dfa0494800cc10a400330419000cc2ccc003300190540406a6099e01a9831a806a6115e01a9820c806a6166601a9800c82a0202ef072700bbc27d402ef07b700bbc07f402ef04dd00bbc1d7402ef013d00bbc08ac02ef04f500bbc13bc02ef04b100bbc24dc02ef036d00bbc2c7c02ef092f00bbc148c13b5) (ReplayFast.packedGroup 4 0x726154a01c9820f8072612ce01c9820280726080201c9800080726137a01c984418072607fe01c9820180726080e01c9820580726081e01c9823780726089a01c983e6807260c6a01c9862180726002201c980c3807260ff601c9822880726115601c984f78072608ae01c9819d8072608a601c9849680726001a01c9821380726105a01c9821280726053201c9861d807260fda01c9809e80726018a01c9827a80726050e01c982b580726120a01c9807080726083201c982618072612760432800cc00440033000d000cc2a940033041f000cc259c00330405000cc100400330857000cc109c00330425000cc0b74003302db000cc000400330299000cc006403930a6900e4c1fcc0393086300e4c0ffc0393037f00e4c100c0393045700e4c101c039307b700e4c1c9c039309e100e4c2aec039309f500e4c0394039302d900e4c05740393075d00e4c08640393062700e4c28540393022100e4c0704039301a100e4c2ffc039309f900e4c20a40393029100e4c0f1c0393037d00e4c07740393037900e4c1774039309db00e4c19040393039100e4c2e7c0393044f00e4c13a40393007f00e4c1bfc039301d300e4c0a740a45015d814c80576083e015d816e80576154a015d821280576084e015d80068057601ca015d816c8057613ea015d855d805760022015d84f08057612ce015d81ff8057608ae015d820180576080a015d842b805760002))
def a7 : List (Nat × Nat) := [(12,0xd600e105b0104060021), (144,0x358197438a14108083e01e00e1038813c09204101e00c005a029), (174,0x17441c80e106a033416c09d04c8104060021), (185,0x75039c19e0cb06482d815e09e04c024411c087), (187,0x358197438a0f807803b81c20cf06402a014009d04c024411c084), (212,0x18a0be05d82bc14009d048821810803a), (227,0x70835019e0c905b028013c09c04c824411c084), (228,0x72d07803801a00c805b02c41300910280104060021), (239,0xbf2140072031c1800b6057829810808002080f0070030), (246,0x7203841a80cf064031415e0a004e8264122084), (264,0x1abc28210107c03c01c20cf066032016c0a8038819009e04101f00c005a029), (282,0x1ac0cba1c5070833c15e0a004e8264122084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44f004fc07640fbd008f820f8023e0032008f86218023e0532008f80088023e154a008f82138023e0392008f86138023e12ce008f85f18023e03a6008f816e8023e18fa008f81208023e0eaa008f82058023e081e008f813e8023e055e008f83318023e01b2008f80068023e105a008f83db8023e158e008f80968023e09ea008f85518023e0342008f815c8023e0266008f81448023e0e9a008f839a8023e084a008f83a98023e011e009f81a18027e01a6009f803a8027e00f607228047c11bc011f000d0047c2a94011f041f0047c259c011f04050047c1094011f00010047c1814011f04530047c115c011f07970047c008c011f06150047c22ac011f044d0047c191c011f0bab0047c27bc011f04650047c10bc011f04770047c12cc011f008f004fc03a4013f00e7004fc03ac013f0075004fc027c050b032d02504036608de00d985528036612ce00d982028036610ae00d9821280366000200d983018036608a200d982f880366080600d983cb80366068600d9826b80366004600d9807480366115600d982268036605f600d9840680366090e00d9806c81f2204fb0241013ec102c04fb040f013ec11bc04fb041f013ec0b7404fb0aa5013ec109c04fb000d013ec1edc04fb0ac7013ec004404fb09e1013ec1d5404fb0299013ec074c04fb0c7d013ec072404fb037f013ec259c04fb0c27013ec2f8c04fb0c43013ec006404fb082d013ec101404fb0857013ec109404fb0001013ec1d7404fb01ab013ec04f404fb08b3013ec25f404fb0c31013ec169c04fb0b4d013ec24f404fb0075013ec01e404fb00e9013ec09f4050b00910142c0c94050b07fb0142c1e5c050b00230142c2e540609027d8205809f6081e027d8237809f612fa027d8552809f6083e027d84b3809f617c6027d8202809f610ae027d8000809f60c06027d8228809f60806027d822b809f60f2e027d8227809f60046027d8226809f605f6027d85d180bf2048302990120c074c048300110120c107c048302dd0120c2a94048304270120c31f4048301c90120c0dfc048309670120c309c04830be30120c310c048300190120c00340483082d0120c0004048304070120c100c048305fb0120c1e84048303ff0120c1814048306030120c1e5c048300230120c090404fb03ed013ec0fac04fb012d013ec07e404fb04f5013ec0a2404fb0aa3013ec068404fb01c3013ec0ae404fb027d0142c0b64050b0bc90142c0a0c050b097d0142c3024050b046f0142c27a4050b06190142c27e4050b0adf0142c0f24050b03cd0142c0ebc0d11028381d280a0e0eca0768813ec0c9404fb0343013ec107c04fb02db013ec01d404fb0079013ec01ec04fb007f013ec1c8c04fb056d013ec0d3c04fb0353013ec09bc04fb07cd013ec338404fb044d013ec00cc04fb0c69013ec1dc404fb001703ab409be064a026f8341809be01a6047e8120c0004048304070120c100c048303ff0120c1e5c048300230120c107c04830c430120c1814048303430120c0a64048300110120c2a94048304270120c072404830c270120c180c048307a10120c074c048302dd0120c31f4048309670120c2f8c048300190120c1094048302410137c0b0404df03ef0137c1d4404df0b290137c0f5c04df0ae90137c11bc04df08ab0137c185404df044d0137c27bc04df0c6b0137c18d404df041b0137c096c04df02d90137c25f404df0bcf0137c230c04df03a50137c284c07e9025b823b8096e00ea025b80748096e0966025b84bf80c42048300010120c101c048304030120c0ffc048307970120c008c0483041f0120c310c048306050120c0d0c048302990120c004404830aa50120c109c04830c270120c180c048307a10120c17ec048302dd0120c31f40483037f0120c259c04830be30120c00340483082d0120c0b6c048309e10120c2b1c048303b10120c06ac0483013d0120c22cc048304f50120c30c4048302870120c169c048305fd0120c090404b70075012dc25f404b70adf012dc11bc0c31024181928090600f20241803d8090616ba024182b5809060ad2024182f78090600660241820b80906043e02418458809060d5e0312810fc0c94043f06ab010fc030c0b9501d385528074e083e01d384b38074e053201d380088074e084e01d380e48074e184e01d385f18074e188601d3800c8074e001a01d384168074e080a01d382008074e10ae01d382128074e05ba01d3816d8074e000201d383f88074e110201d383d48074e164a01d381ff8074e08a601d382288074e0ff601d382018074e08ae01d382038074e081601d383aa8074e0e4e01d3843a8074e081e01d385638074e031601d382378074e115601d386468074e089a01d384f78074e0f9a01d3823b8074e122601d380748074e01c201d3803a8074e0d0601d385ba8074e096e01d385e88074e114601d380628198a0393041f00e4c310c0393001900e4c003403930aa500e4c109c0393001100e4c20b40393096700e4c10140393040100e4c1094039302dd00e4c00040393029900e4c26f40393088300e4c24b403930a7f00e4c0ffc0393045300e4c27840393040300e4c115c0393040700e4c0cec0393040b00e4c1d540393072700e4c103c03930c3500e4c2dcc03930c7d00e4c11bc0393018700e4c11340393045100e4c1fec039307cd00e4c11040393075300e4c072403a702af00e9c198c03a700d300e9c074c043f021f0120c0b6404830ad70120c2f3c048303dd0120c230c048309dd0120c2f1404830a6304ed4087e154a021f82128087e0002021f84418087e07fe021f82018087e080e021f83a98087e12ce021f82028087e0802021f84de8087e0816021f82078087e08de021f82268087e0eaa021f84558087e13de021f823b8087e0e9a021f819d8087e0686021f84898087e104e021f83bf8087e01c2021f800f8087e000a021f836d8087e0f32021f837e8125203a7040b00e9c103c03a7046f00e9c113403a707cd00e9c133c03a7034300e9c2e5403a70c0700e9c030c1145) (ReplayFast.packedGroup 3 0x1c9001fc09f4007f041f001fc0b74007f01d3001fc0034007f0aa5001fc109c007f0011001fc20b4007f0241001fc1edc007f0ac7001fc04b4007f04f5001fc2a8c007f01a1001fc04cc007f0289001fc0abc007f0663001fc102c007f040f001fc11bc007f0931001fc105c007f09e1001fc1d34007f0755001fc31f4007f0967001fc309c007f0be3001fc310c007f0019001fc1014007f0857001fc0004007f00d9001fc023c007f07cd001fc1134007f0637001fc008c007f09ef001fc1e5c007f02e9001fc22b4007f0435001fc0ffc007f0343001fc10bc007f0403001fc01d4007f007b001fc1acc007f09b7001fc1c8c007f06cf001fc0a84007f0353001fc00fc013f02c9004fc10c4013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x427001fc0044007f082d001fc215c007f02dd001fc0004007f0299001fc31f4007f0241001fc102c007f07b7001fc103c007f0ac7001fc11bc007f027d001fc04b4007f04f5001fc2a8c007f01a1001fc070c007f008f001fc2d34007f003f004fc0b64013f028304be4023e0752008f80b18023e1536008f83448023e079209f8801fc0a64007f) (ReplayFast.packedGroup 0 0x1fc0724007f01d3001fc0dfc007f0019001fc0034007f0aa5001fc107c007f))))
def a8 : List (Nat × Nat) := [(31,0x1ac01a80b60488104060021), (71,0x72036c1a00cf06302ec15e0a004e8250122084), (228,0x1ac016c0980488104060021), (233,0x1ac016c09c0488104060021), (271,0x9603e01c007103481980c806001d80c005a029), (301,0x75638183801980c806002000e2064030013c08203e01e00e0060029), (311,0x94038019807103681a80c806002080dc05a029), (321,0x8003e41920c50500264128091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ef0065c27a401970b670065c1b740197040b0065c103c0197046f0065c1134019706350065c133c019708ab0065c27bc019707350065c10e4019707550065c115c019700110065c2784019707f30065c218c0197037f0065c10440197000d0065c20b4019704250065c0a640197075d0065c10b4019706450065c2774019705ed0065c01fc019704510065c032c01d7017b0075c09c401d702750075c114c01d707fb0075c106401d70c070075c1ae401d7089b0075c134401d70103045f4032e145e00cb83e68032e0a3a00cb823b8032e0de600cb80bc8032e053a0a2a803fc0e8c00ff05a9003fc27ec00ff04c5003fc05fc00ff0829003fc048c00ff01570270400c6003200318552800c6083e003184b3800c6080a00318200800c600020031801f800c614ae00318534800c607fe00318201800c6080e00318205800c6081e00318237800c6089a0031831a800c60e4e003183a6800c60e6a003183aa800c608ae0031819d800c6004200318581800c60cbe003183f9800c610c6003181bf800c6181e00318008800c6001a0031842b800c6084e0031816e800c6053200318018801fe055e007f81f5801fe0cc6007f8075801fe093e007f8098801fe08a2007f80b1801fe08a6007f83fd801fe0686007f826b801fe00f2007f803d801fe00fe00cb807b8032e136e00cb80658065e1266019784488065e0066019786348065e0852019785bb8065e043a0197840182f82019700cb00cbc0104032f004300cbc1c8c032f044f00cbc10bc032f028903204058e05ba016382138058e093e016382038058e0816016382078058e08de016382268058e0c6a016382678058e1156016384f78058e0676016384f08058e10ae016382128058e030a016380b18065e066e019781a28065e0832019785208065e0afe019783e58065e180e0197857f8065e058a019783358065e08da07ce80b1c061402c702dd00b1c109c02c7049f00b1c101c02c7040b00b1c103c02c7046f00b1c113402c7063500b1c133c02c708ab00b1c27bc02c709e100b1c109402c704d700b1c01e402c700f700b1c042402c7011100b1c058c032f084f00cbc18ac032f041900cbc2bfc032f066b00cbc11b41141016380c28058e05ba016382138058e093e016382038058e0816016382078058e08de016382268058e099e016384558058e13de016384f08058e180e016384488058e0e260163811d8058e0922016383e58058e1416016381648058e0a66016386308058e1846044e8098c0dfc026303a30098c0624026308610098c08fc0263013100b1c152402c7021300b1c26240b2500eb820f803ae000200eb801f803ae14d200eb81ff803ae080600eb8203803ae006200eb8157803ae0cc600eb81f5803ae003200eb8552803ae12ce00eb8202803ae080200eb852b803ae081600eb8207803ae08de00eb8226803ae0c6a00eb8455803ae13de00eb8393803ae0eaa00eb822b803ae067600eb83f9803ae10c600eb81bf803ae002200eb8006803ae084a00eb816e803ae053200eb83e6803ae12ee00eb823b803ae104e00eb8229803ae075a00eb806c803ae08a200eb8489803ae01d200eb803a803ae173e00eb81a2803ae0caa00eb820c803ae105200eb80d0803ae02c600eb81118151a01b303a3006cc218401b30131006cc060c01b301cf039d400c6003200318552800c6083e003184b3800c6080a00318200800c600020031801f800c614ae00318534800c607fe00318201800c6080e00318205800c6081e00318237800c6089a0031831a800c61156003184f7800c60e9a0031822b800c6067600318010800c616060031832f800c60fe600318431800c606fe00318607800c6082200318008800c6001a0031842b800c6084e00318212800c60532003183ae800c6085a00318073800c609ae0031803c800c600f60031803f800c6010200318074800c601ee00318084800c602220031806c800c60f9a00318075800c608a2003180bd800c608a6003183fd800c60b8e003180188065e00660197824a8065e1266019780218065e18da019782b68065e0ade0197835f8065e0512019782688065e089e0197820c8065e045e0afa80bdc0eb402f7018500bdc050402f7024b00bdc14d402f70a5100bdc1fbc02f7094100bdc065c02f7017b022f403ae083e00eb816e803ae07fe00eb8201803ae080e00eb8393803ae093e00eb83ae803ae081600eb8207803ae08de00eb8226803ae0c6a00eb8267803ae115600eb84f7803ae0e6a00eb83aa803ae13c200eb80c4803ae0b4600eb8502803ae08a600eb80758072604ea01c9813d8072615fe01c9820c807260cd601c982368228201d703a30075c101c01d7041f0075c1d7401d7040b0075c103c01d7046f0075c113401d706350075c133c01d707270075c0dfc01d702990075c301c01d70ad30075c048c01d708290075c04dc01d70b430075c190401d704190075c113c01d706a906754036607fe00d9820180366080e00d9820f8036612ce00d9820280366084a00d9806c803ae122604508073c0d0c01cf03450073c114c01cf04190073c08bc036d00d981ff80366080600d9820380366082200d9821680366083e00d983ae8036612ce00d9822b80366067600d9820280366084a00d9806c8039e01d200e7803a8039e173e00e781a18039e0dae0452806cc0ffc01b30403006cc101c01b30755006cc11dc01b30635006cc248401b3098d006cc205401b30453006cc10a401b30a4b020c400fe0032003f8008800fe001a003f8552800fe083e003f84b3800fe084e003f8212800fe05ba003f816d800fe0002003f814c800fe1886003f80e4800fe184e003f85f1800fe03a6003f801f803660ebe00d9839380366037600d980dc8036608de00d9820380366080600d983d08036607fe00d98302803660c0600d983cb80366068600d9801180366115600d9822680366165e00d984f780366013e00d985748036604b600d9816c8036610f2097c804fc20b4013f018b004fc07fc16fd) (ReplayFast.packedGroup 3 0x785178001e0dba000781d48001e05de000784f48001e16ce000780658001e055e000781f58001e0cc6000780758001e0206000782298001e0a3a0007834f8001e000e016381388058e04ea0163815d8058e0832016385378301a020703a90081c0dfc020701790081c195402070a2b0081c20a4020703710081c0dac020701a10081c15240207038b0352403ae06fe00eb8508803ae10c200eb8671803ae030600eb84ce803ae0a7200eb811181a7a019700010065c006401970aa50065c107c019709670065c1014019704010065c00fc01970c0f0065c109c019708570065c00c401970b4d0065c0ab401970a690065c0ffc019704030065c101c019707270065c007c01970a570065c255c0197))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x780008001e007e0007852b8001e14d2000781ff8001e0806000782038001e0816000782078001e08de000782268001e0c6a000782678001e0e4e0007822b8001e0fe6000784318001e06fe000786078001e001a000782138001e0022000784168001e10ae0007814c8001e0062000781568001e003e000780328001e169a000784ab8001e00b6) (ReplayFast.packedGroup 0 0x7800c8001e154a0007820f8001e12ce000782028001e0802))))
def a9 : List (Nat × Nat) := [(3,0xd600b60400104060021), (31,0xd600b60488104060021), (63,0x7703901ae0be05d82bc1520a004c825011c084), (79,0x3c419e0af04e8264122084), (108,0x64831415e0ad0548280132094), (115,0x76b2fd174419a0a004e825008203d), (129,0xe406a033c1920be05d82bc15a0a004e826410803a), (152,0xf106482d815e0a9050027813a099), (189,0x3c41c80cf06682bc15a0a004f0274128084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18383018060e0422018381a1801d202cb03a500b2c197402cb0a4300b2c0f1c0e95015385528054e083e015382138054e03fa015386218054e000e0153833f8054e0946015384b38054e080a015382128054e05ba0153816d8054e00020153814c8054e1102015385928054e07fe015382018054e08ae015382038054e02ca015380dd8054e0772015381dd8054e15e6015382778054e08ee015280b2c000402cb088100b2c0ffc02cb040300b2c101c02cb0aa500b2c107c02cb096700b2c115c02cb0c4300b2c0a6402cb001100b2c109c02cb009700b2c309c02cb040500b2c1fec02cb045100b2c114c02cb0b2500b2c07f402cb0be300b2c001c02cb04a300b2c18d402cb031700b2c19fc02cb000d00b2c20b402cb042500b2c0b7402cb02db00b2c27d402cb016500c1c0f3c030703d100c1c0b04030703ef00c1c1a84030700cb00c1c10a403070a4d00c1c0e9403070baf00c1c16dc0307027700c1c1d2c0307050500c1c0edc0b3d0165855280596083e016584b3805960002016584408059607fe0165822b805960806016586218059605320165800880596084e0165804b80596184e01658202805960ff6016582288059608a6016585928059617c601658003805960cfe0165825180596001a016584168059610ae016582128059605ba0165816d8059613c2016581d88059611fa0165852980596158a016580ef8059600f20165803d8059601d20165834180596128a01658342805960e260165835580596128e016580e280596089e0165861880596168a016580b282772012f041f004bc310c012f0007004bc128c012f0635004bc0044012f000d004bc2a94012f0967004bc1014012f0401004bc215c012f0427004bc1094012f02dd004bc0b6c012f0001004bc0a64012f09bd004bc220c012f092d004bc19b4012f03ff004bc114c012f01fd004bc100c012f0457004bc0d0c012f033b004bc00fc012f0451004bc060c012f03ed004bc06e4012f0077004bc27d4012f0c7d004bc1a2c012f0189004bc10a4012f0ae3004bc16dc012f0277004bc1064012f02bb004bc106c012f00d1004bc29ec012f0061004bc036c012f04d7004bc1b14012f0111004bc241c012f0097044f40626000e0189814c8062600020189855280626083e018984b380626080a0189820080626125a018980088062605ba018982138062605b6018980c18062603720189863e806260d160189800680626137a018983368062607da0189803b806261106018980fe80626007e018982288062607fe0189822b806260676018986218062608a6018981a18062609460189831a80626105a0189821280626030a0189820c8062604e60189820d8062600c20189806d8062601de0189836480626012e070880c2c030c030b00d100c2c228c11c50183814c8060e154a0183820f8060e084e018380068060e0022018380008060e12ce018382028060e0802018384968060e000e018384de8060e0cda018380fe8060e007e0183816e8060e0306018581288061618fa018580c58061612c601858429806160b760185849b806160dde053e80c1c00040307088300c1c0ffc0307040300c1c101c03070aa500c1c107c0307096700c1c101403070c4300c1c114c0307034300c1c115c0307042700c1c001c0307040100c1c26f40307066d00c1c07f40307067f00c1c128c0307042500c1c0b74030702db00c1c0a640307068b00c1c060c030b01bb00c2c0ee4030b03bb00c2c2bcc030b04ef00c2c11dc02a5018380038060e0d160183820f8060e1886018380008060e1106018385528060e12ce018382028060e0532018382138060e001a018380088060e0802018384968060e137a018383368060e03fa0183801f8060e0ff6018382288060e07fe0183822b8060e0676018382018060e080e018382298060e0686018382518060e0c6a0183818b8060e0cfe018384168060e084a0183816d8060e13ea0183800c8060e079e018381e88060e0582018381f78060e12a2018383508060e0196018382148060e15c6018385218060e076e018381068060e07e60183813b8060e083601838578821320197067f0065c128c019700c30065c2654019708a30065c038401970b35025b400fe105a003f80c383092003309f5000cc07f40033082d000cc0b74003309e1000cc29f400330077000cc0ec400330187000cc04f40033022b000cc13d4003306b7000cc13bc003304b1000cc24dc00330a93000cc0db400330b1f000cc24bc0033052304ed4001e0022000780068001e154a0007820f8001e12ce000782028001e0802000782138001e05ba000780008001e05320007800c8001e007e000785348001e0fe60007852b8001e10c6000786078001e07fe000781bf8001e0806000782038001e0816000783938001e081e000782378001e089a000782678001e0c6a000780038032e05b200cb85e38032e15fe00cb84f48032e0196018381f58060e01d60183824f8060e02c6018380bc8060e15b6018384018208a02f3037f00bcc0ebc02f3069f00bcc088c02f309dd00bcc068402f301c100bcc20a402f309f900bcc0df402f30379029a4058e030a0ba08075c0b6401d7097d0075c2f3c01d70b890075c0f740ed100cb85528032e083e00cb82138032e000200cb85348032e07fe00cb82018032e080e00cb83938032e12ce00cb82028032e080200cb852b8032e081600cb82078032e08de00cb82268032e099e00cb85e38032e15fe00cb84f48032e05b200cb831a8032e002200cb86078032e13c200cb83f98032e10c600cb81bf8032e001a00cb816e8032e053200cb83ae8032e006200cb824f8032e00b600cb80328032e074a00cb83538032e142600cb84648032e03aa00cb84148032e13f200cb82eb8032e06da05088032c0b6400cb00010032c0a6400cb0adb0032c2f2c00cb03af0032c091c00cb022f0032c098400cb02630032c237400cb05470032c04dc08bd005b80c482812006302d90018c25f400630bcf0018c27fc11e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcb82148032e030600cb80658062618220189849e8062614ba018983698277201970aa50065c107c019704250065c0b6c019700070065c101c01970aed0065c03a4019709670065c0a64019700110065c109c019700970065c309c01970be30065c310c0197000d0065c20b4019704050065c215c019700010065c135c0197001f0065c1e5c019703ff0065c114c019704510065c1fec019700cb022b4060e083e0183816e8060e154a018382138060e012e018380038060e0d16018380a98060e0532018380068060e0022018380f68060e02ca018383a88060e07de018381608060e084a018380fe8060e035e018384b38060e184e018385f18060e1886018380008060e0806018383d08060e0c0a) (ReplayFast.packedGroup 2 0x32e000e00cb83458032e02a600cb85528032e083e00cb82138032e03fa00cb804b8032e188600cb82518032e0c6a00cb818b8032e0cfe00cb80088032e001a00cb842b8032e084a00cb816e8032e053200cb84fa8032e03da00cb81e78032e07a200cb81608032e07de00cb83508032e02ca))))
def a10 : List (Nat × Nat) := [(3,0x6b005b0104060021), (12,0x1c507803901c20d4067832015e0a004e8260122084), (24,0x37683fc1e00ee07203801bc0d40668264102041), (31,0x68033c15e0a90500274122084), (45,0x8003c41dc0e4068033415e0a9), (50,0x76b0e283fc1f00f1072035019a09d04a0204082021), (75,0x2d81300910400104060021), (101,0x1e00e106a032016c0910400104060021), (117,0xdda0f0070032418a0a004c8250102041), (169,0x1c20c805b02701220800388104060021), (177,0x2000ff07883901a80cf06282bc15a084), (178,0xf907283841a80cf0628274132091), (188,0x3f41c80de06a034019e0cc06482bc1580a004e8264120084), (194,0xd0050024411c07d03c81c409e03c01c00c005a029)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61820d80186057a006181a28018600c2015d807780576168e06c88079c107c01e700010079c010c01e70a690079c0ffc01e704030079c101c01e702db0079c0b7401e701130079c06ec01e70af30079c0ef401e703b90079c0acc01e703b30079c2a9401e709670079c115c01e7033b0079c101401e704010079c1fcc01e708630079c0dfc01e700070079c295c01e7066d0079c128c01e706350079c19fc01e7000d0079c109401e702990079c11dc01e700cb0079c265401e704490079c03a401e700f90079c03cc02bb0b9f00aec0ea402bb0a1b00aec1d6402bb013500aec211402bb03a300aec114402bb00c300aec2d4402bb056500aec141c02bb041900aec0cdc02bb034900aec30dc02bb084d020d4044e0002011380218044e14d2011381ff8044e0806011382038044e154a0113820f8044e12ce0113822b8044e000e011382028044e08020113852b8044e0cda011384318044e0fe6011382518044e0c6a011380088044e001a011382138044e084a0113816e8044e05320113804b8044e079e011381e88044e0582011381f78044e07ae011381ea8044e07a6011384a88044e0876011380858044e085201138089805760f9a015d80fd80576199a015d8375805760922015d820d805761822015d857880576168e084c8089c128c022703170089c19fc0227041f0089c1094022706a100654042e06fe010b820f8042e05ba010b810d8042e074a010b83668042e0cba010b84368042e0d4e010b80918042e078e05928065c100c019704070065c107c019709670065c115c019704a30065c18d4019704250065c2654019700e90065c044c019700f90065c042c01970b9f0065c1b4c019705ff0065c029c019704190065c30dc0197041b0065c2bc419a100a7833f8029e094600a781ab8029e117e00a78266819da012f0007004bc2a94012f041f004bc259c012f0405004bc1004012f0001004bc295c012f066d004bc218c012f07f3004bc29a4012f000d004bc0b74012f015d01d84010e000e004382518010e0c6a004385528010e083e004384b38010e080a004382008010e00020043804b8010e0196004383368010e0f52004380218029e085200a781d28029e014e0183810e8060e025a068e8053c025c014f00070053c128c014f06350053c010c014f04290053c0e94014f0aa50053c107c014f04250053c19fc014f04270053c0034014f00110053c259c014f04050053c1004014f00010053c032c014f066d0053c1ea4014f009f0053c1a2c014f02990053c309c014f0be30053c19ec014f067d0053c008c014f078f0053c0ff4014f082f0053c1e5c014f04510053c310c014f04530053c0d0c014f00a700c1c1c340307047700c1c215c030702dd00c1c0b6c0307018300c4c06ec03130aa100c4c055c031303a905a64060e012e018380038060e09460183831a8060e0086018382148060e074a018385528060e083e018382128060e0cfe018382138060e001a018380088060e12ce018382028060e0802018380008060e0196018383368060e0f520183804f8060e0d160183814c8060e184e018385f18060e0cf60183833e8060e0046018383c78060e07fa018384178060e0f2e018382288060e1886018382298060e0686018380538060e0e1a0183823b8060e07fe018382018060e080e0183822b8060e06fe0183842b8060e05ba018380a98060e07de018384a88060e0d32018384268060e0836018384f48060e04a6018380ab8060e055a018385a68060e1026018381d48060e140e018381368060e11ce01838509821b202af034300abc000402af0aa500abc209c02af058501754054e13c201538563806aa008700070021c128c00870aa50021c107c008704250021c19fc008704270021c0034008700110021c025c008709670021c1014008704010021c0004008700cb0021c19b4008707a90021c027c0087068b0021c0a6400870c270021c2f8c0087067b0021c19f4008700230021c1e3c008703fd0021c20bc008707970021c114400870c430021c114c008703430021c029c0087070d0021c11dc008703ff0021c115c008707fb0021c0dfc008708570021c0b6c008700c30021c296c008707090021c1f4c008700e10021c2d34008700330021c15ac008705a70021c1a14008704b70021c0c740087042f0021c010c0d8500cb85528032e083e00cb84b38032e053200cb80088032e084e00cb804b8032e184e00cb85f18032e188600cb80038032e094600cb831a8032e0f0200cb833d8032e001a00cb84168032e080a00cb82128032e05ba00cb816d8032e000200cb80fe8032e023a00cb80658054e04a2015380c58054e19320153839e8054e10a6015382dd8054e198e0153804f8054e0566015383b78054e055a0153829f8054e08360153815e8054e1102015385928054e04fe015381408054e0dde015382288054e00ea0153820c8054e08520153814e8054e00f20153838f82cea023b01fd008ec107c023b02dd008ec0b6c023b0969008ec04b4023b01b9008ec13d4023b09f5008ec071c023b0aa3008ec055c142900cb80038032e0d1600cb804b8032e000200cb80a98032e0196011d81d9804760306011d8366804760cba011d808e8164a03070aa500c1c107c0307042500c1c001c0307068b00c1c128c0307063500c1c109c030701fd00c1c0a64030702dd00c1c032c030703b900c1c0eec0307062300c1c106c030700db00c1c13bc030701e900c1c07ac030702bd00c1c0044030702db00c1c06f4030709e100c1c06ec030703b500c1c0ecc0307009700c1c00340307082d00c1c054c03070b7f00c1c06bc0307096700c1c309c03070be300c1c310c0307000100c1c13740307042900c1c14c4030705a100c1c0ebc0307081100c1c21f40307014d00c1c2a8c0307013300c1c20940307045f00c1c0dc40307052300c1c276c0307018100c1c1f7c03070a2b00c1c0b24030702ad00c1c2e74030700e900c1c044c0307007500c1c33440307034300c1c115c0c09) (ReplayFast.packedGroup 3 0xf385cf803ce089e00f38274803ce08a600f3803c803ce00f600f38084803ce0e0a00f38143803ce16ba06848030c001c00c30aa50030c107c00c309670030c101400c304010030c000400c300430030c295c00c3066d0030c218c00c307f30030c128c00c306350030c044c00c303b30030c018401e704290079c1b3401e7065d0079c0da40b250061820f801860002006180218018614d2006181ff801860806006182038018605b60061816e801860226006180dd8018615e6006185528018612ce0061822b8018606760061800380186080a006182008018614ae006183368018609460061831a80186084e0061821280186053200618079801860f9a00618666801860b7600618663801860832))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6181ff801860cda006181bf8018608060061822b80186067600618030803ce07da00f3810c803ce03ee00f380dc803ce007600f384fa803ce08a200f38313803ce142a00f38310803ce044200f380e0803ce083200f380d0803ce13f200f38414803ce06fa00f380ee803ce06f200f384ed803ce0bba00f38320803ce058600f381c8803ce075a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4385528010e083e004384b38010e080a004382008010e10ae004382138010e05ba0043816d8010e00020043814c8010e008600618534801860fe60061852b8018610c6) (ReplayFast.packedGroup 0 0x10e000e004382518010e0c6a004380088010e001a))))))
def a11 : List (Nat × Nat) := [(33,0xb60400104060021), (75,0x7203501900b60480104060021), (83,0xd6217c0bc02000fa079038816c082037), (101,0x1b6cd625f907a03841980c806002d813a09904001e40e206e0320150082030), (133,0x3e41ca0e106402d814009e04e8264120084), (142,0x1c20cf06482d814009e04c824411c084), (169,0x7c83901a80cf064031415e0a004e8264122084), (171,0xcc06402000e206e028010407c03801680a404201e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73000bc010c002f0a69000bc1fcc002f0a57000bc218c002f06dd000bc12fc002f03ff000bc0dfc002f0403000bc101c002f040b000bc103c002f046f000bc01ac002f0c0f000bc0084002f02e3000bc19b4002f044d000bc2784002f09ef000bc1c9c002f0635000bc03cc002f03eb000bc042c002f02e1000bc127c002f0131000bc2adc002f0a51000bc005c00370429000dc087400370803000dc18ac00370887000dc14fc0037065504144005e083e001782138005e14a2001782128005e080e001783368005e0e9a001782328005e0816001782078005e0e4e0017839a8005e0c2a001782378005e089a001782678005e0eaa001784f08005e0c02001781bf8005e105a0017800d8005e15fe0017829f8005e01de001782368005e07f20017832a8005e0ac60017814e8005e1052001780878005e0342001783ab8005e05720017800b8191a003703ad000dc107c003702dd000dc127c003703eb000dc278400370407000dc102c0037040f000dc0dfc0037057f000dc308c003709e9000dc113c0037001b0027c0edc009f01c10027c0684009f05030027c27e4009f08290027c0df40a8d001b81d68006e13ba001b82258006e0fde001b84d28006e002e001b809a8006e009e001b82178006e0036055e8085c25b4021700d9055c403ce083e00f38000803ce008600f38534803ce07fe00f38201803ce080e00f38552803ce12ce00f38202803ce080200f3852b803ce00d600f38336803ce0e4e00f38213803ce002200f38607803ce13c200f383f9803ce10c600f381bf803ce000e00f3800a803ce054e00f38006803ce105a00f3816e803ce053200f381d8803ce01e6010b81708042e093e010b80bd8042e157a010b85028042e13fa010b807d8042e04ea010b83e88042e0a7e010b80f38042e03c60afa807dc0e8c01f7037f007dc2b4c01f70123007dc20a401f70137007dc232401f701d7007dc2d0c01f709dd007dc14cc01f704c5007dc08dc13f100f381bf803ce054e00f384b6803ce157200f381d6803ce036e00f38677803ce074600f3836b803ce070a00f38117803ce0b1a00f3850780e6a00d70aa50035c107c00d709670035c101400d704010035c000400d700430035c1fcc00d708630035c0dfc00d70a690035c001c00d700110035c003400d704270035c0b7400d702db0035c0a6400d7006b0079c0fb401e702190079c07dc01e701b90079c00ec01e709f50079c2adc01e704ef0079c285401e703ad0079c088401e701c10079c068401e709f90079c20a401e7037d0079c0de40bb9006b8000801ae0086006b8534801ae07fe006b8201801ae080e006b8552801ae083e006b84b3801ae080a006b8200801ae0fe6006b8431801ae06fe006b8003801ae002a006b825f801ae0dba006b8039801ae00ce006b8035803ce054e00f38008803ce001a00f3842b803ce084e00f38212803ce05ba00f3816d803ce053200f38079803ee056600fb8393803ee037600fb80de803ee0ede00fb8392803ee094600fb833d803ee0cfa00fb833f803ee15e600fb84f0803ee0c6a00fb8220803ee021600fb8345803ee199a00fb82dd803ee050200fb820c803ee083600fb8214803ee06ae00fb85a3803ee123e00fb83c1803ee0f9e00fb808a803ee022e00fb8227803ee058a00fb8371803ee075200fb82dc803ee05be00fb83ac803ee048600fb84dd803ee01f604328085c0ee40217037f0085c10140217096d0085c2ae402170cd70085c0eb4021703a30085c211410f900f38000803ce008600f38534803ce07fe00f38201803ce080e00f38552803ce083e00f384b3803ce080a00f38200803ce10c600f383f9803ce000e00f38153803ce001a00f38213803ce002200f38416803ce05ba00f3814c803ce13ea00f3804b803ce01e6010b84f08042e0762010b855d8042e0456010b80148042e09de010b855e8042e12da010b81078042e13fa010b83458042e13ba010b82578042e0da6053e8079c0a9c01e702dd0079c03cc0217068b0085c0944021701fb039e403ce054e00f384b6803ce157200f381d6803ce07460974804bc27d4012f075d004bc1edc012f01f3004bc08ac012f0029004bc2784012f04ef004bc2af4012f020f004bc0e8c012f09dd004bc2324012f01d5004bc20a4012f05d7004bc048c0a99004380038010e0022004385528010e083e004384b38010e080a004382008010e084e004380008010e0532004386218010e0086009780fe8025e03ea009780ff8025e03f20097861d8025e184e0c1c8021c107c00870c430021c001c008702a70021c003400870aa50021c109c008700110021c20b4008709670021c1014008700010021c0a6400870043004bc309c012f0b7f004bc2adc11010043820f8010e1886004380038010e0022004380068010e154a004384b38010e080a004382008010e084e004380008010e0532004384418010e125a0043801f82ada000f0aa50003c107c000f09670003c1014000f04010003c109c000f04250003c0b74000f00010003c0a64000f00070021c010c012f02d9004bc00ac012f066d004bc1dbc012f00f3004bc1fcc012f0b85004bc0a64012f0aa5004bc107c012f0427004bc001c012f0043004bc00ac012f066d004bc128c012f0635004bc2f24012f041b004bc08cc012f02d9004bc259c012f0405004bc1004012f0001004bc03cc012f07f3004bc3364012f0863004bc1094012f02dd004bc1dbc012f0413004bc0c54012f000d004bc025c021703d70085c0f54021703d30085c042c02270bc10570403ce008600f3816c803ce053200f38552803ce083e00f38212803ce084e00f3816e803ce000e00f38015803ce0cda00f383b7803ce094600f3831a803ce179200f3820d803ce046600f38209803ce062a00f3832b803ce002200f384b3803ce080a00f38200803ce000200f380fe803ce09da00f3829d803ce00c200f38496803ce18fa00f38110803ce045a00f384f1825ea00c30bc90030c106c00c302330030c086c00a9) (ReplayFast.packedGroup 3 0x387000bc049c111900158104800560d2a001582148005608460015820e80056091200158321800560b6a001581eb8005607aa001581e9800560b6600158606800560832001583718106a002304010008c062c0023018f0008c1834002308c50307400360222000d807b8003610b6000d8251800360c6a000d833f80036083a000d819d800360842000d815f800360182000d859b800360832000d85908003617a6000d820d8003606b2000d81ad800360cce000d807780036102e000d83ed80036020206168003c0004000f0aa50003c0a64000f041f0003c0b74000f04270003c259c000f08570003c1014000f04010003c0034000f00110003c001c002b02a7000ac0054002f006f000bc019c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17831a8005e08520017842d8005e12520017803c8005e1152001780068005e0f9a001780088005e04120017807b8005e00fa001782108005e000e0017814c8005e110a001781458005e002e001b83068006e136a001b80a28006e0c1e001b83048006e11b2001b84488006e13720caa800bc1cb4002f08c5000bc0a74002f060f000bc0e74002f) (ReplayFast.packedGroup 1 0x1785528005e0802001782028005e12ce0017820e8005e0812001782068005e08220017834a8005e0946))))
def a12 : List (Nat × Nat) := [(3,0x2d8082021), (6,0x35887102820e106a01e40e204902080f806002d), (8,0x2e984a01e20b1048812406e02d), (10,0x3b587102f00f107083501900c50580280122049), (11,0xba60e106a024410a04902080c005a021), (48,0x3b583841b20cf04c8244102041), (75,0x3581974bf41c5070835019e0c8057828013a0990480210082031), (125,0x10107c03c41c80e006a034019e0cd064030015e0a90500274132084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a28039c000400e70c4b0039c220c00e70aa50039c259c00e704050039c114c00e703430039c109c00e701fd0039c109400e702dd0039c0b6c00e700110039c24b400e703ff0039c100c00e704070039c001c00e702990039c019c00e704a30039c19fc00e7068b0039c18d400e700d50039c0acc00e70b530039c089c00e701bb0039c0ee400e703bd0039c06f400e7076f0039c20c400e70af30039c13bc00e706230039c0b6400e704770039c0af400e7041b0039c01cc01e704290079c0e8401e701670079c106401e700f30080c00fc02030b5b0080c1664020300fd0080c2b2c020303890080c0ea412e100fd840d803f6022200748079c1a2c01e700d10079c0d0c01e70aa50079c0a6401e704550079c055401e700630079c0a2401e7081b0079c044401e7010d0079c01d401e7033102b340356053200d5855280356000200d584418035607fe00d5820180356080e00d5862580356002200d584968035600ce00d5834580356084e00d580fe8035613ea00d5806a803ce05b200f3808d803ce023200f382a8803ce17720bba806ac0a6401ab0aa5006ac000401ab0883006ac0ffc01ab0403006ac101c01ab0c4b006ac004401ab092d006ac019c01ab04a3006ac18d401ab0967006ac101401ab0453006ac0d0c01ab0427006ac0b7401ab0007006ac01ac01ab006f006ac0ec401ab03d7006ac01cc01ab0429006ac0e8401ab0a43006ac09640e950073814c801ce154a00738000801ce1106007381ff801ce080600738203801ce189600738008801ce125a00738033801ce094600738212801ce0cfe00738345801ce15e60073823b801ce184200738213801ce1062007383c0801ce0cfa0073833d801ce12ce00738202801ce08a6007381a1801ce03fa0073842b801ce05b600738169801ce067e00738576801ce01d200738070801ce01c60073807c801ce00ea0073800f801ce0db6007383c7801ce07fa00738417801ce00e600d5801f8035608a200d580618035611a200d584518035601a602ea8039c007c00e706350039c000400e70aa50039c0a6400e704550039c055400e709910039c018c00e701330039c106c00e7042f0039c30dc00e704b50039c1e9405d5006f8213801be1062006f80fe801be07de006f809e801be003201548035c2a9400d704270035c27d400d704a30035c18d400d7068b0035c19fc00d701fd0035c259c00d704250035c0b7400d702db0035c100c00d704070035c001c00d702990035c176c00d70a730035c122400d705530035c2d3c00d704770035c051c00d704550035c146c00d7039d0035c01ac00df04290037c290c00df05b70037c2b8c00df020d0037c185c00df02bb0037c106400df04ed0037c09dc00df041b0037c2bc400df00630037c03f41219006b814c801ae05ba006b8552801ae084e006b80fe801ae0912006b82a9801ae028e006b8251801ae084a006b833f801ae14e6006b823b801ae0bb6006b81ae801ae13ea006b831a801ae10ae006b84b3801ae05b6006b8003801ae0002006b8169801ae067e006b8576801ae01d2006b803a801ae055a006b84c8801ae00c6006b81c4801ae0752006b8632801ae0836006b852f801ae04be09988033c109c00cf01fd0033c1d1400cf07b70033c1c9c00cf075d0033c20c400cf00190033c04f402a9001185528004608020011830880046080a001182048004612ce00118206800460d2a001182088004609460011831a800460022006785db8019e195a0c588008c1004002304050008c1024002300110033c182c00cf02070033c2a9400cf09670033c1a5400cf040d0033c104400cf04a30033c18d400cf04290033c22a400cf00070033c000400cf02990033c24a400cf001b0033c1f3400cf004f0033c183c00cf0afd0033c063c00cf039d0033c04bc00cf023f0033c13dc00cf04f10033c318c00cf0c5f0033c0dcc00cf036f02964013e0222004f807b8013e00f6004f803c8013e0cfe004f82518013e0842004f820e8013e0686004f846c8013e064a004f84488013e0e16004f83428013e129e004f85648013e01de06b48021c063c0087039d0021c0e1c17bd001b80888006e01ee001b82518006e0c6a001b833f8006e083a001b815f8006e166e001b820c8006e1642001b820d8006e01de001b85538006e119e001b83428006e0d22001b82658006e057a001b815b8188200230aa50008c1004002304050008c259c002306950008c10240023040d0008c1044002304a30008c18d4002304290008c19fc0023041d0008c0cec002308a90008c0a6400230011000dc005c00370cad000dc24a4003700f7000dc044400370cc3000dc0d5c0037070b000dc03c40b89001781598005e09460017831a8005e0852001783c08005e0cfe0017820e8005e0676001785528005e0532001783e68005e0236001780608005e12520017842e8005e01d20017807b8005e0222001784cf8005e0836001785e98005e044a001780778005e154e001781ac8005e0a0e001785828005e0d220017815b8005e05620017815e813ba00230aa50008c1004002304050008c259c002306950008c10240023040d0008c1044002304a30008c18d4002304290008c1074002308a90008c0a640023085b0008c24a4002300790008c0034002307cd0008c082400230011000bc005c0037001b0021c1834008709b50021c20ac0087060f0021c13dc0087028703eb4006e002e001b85528006e0802001b82028006e12ce001b820e8006e0812001b82068006e0822001b834a8006e0946001b831a8006e0852001b842d8006e1252001b803c8006e1152001b80068006e0f9a001b80088006e0412001b807b8006e00fa001b803d8006e0676001b82108006e000e001b814c8006e118a001b83078006e0036004383048010e19560043831d8010e006e004380268010e1372004381ac8171200370411000dc128c003707cd000dc108400370841000dc20d400370289000dc181c00370b27000dc0354003700d7000dc2ad4129d) (ReplayFast.packedGroup 3 0x405006ac114c01ab00d3006ac109c01ab04d5006ac20c401ab0343006ac109401ab0299006ac0cfc01ab00d50079c00fc01e704510079c030c01e708a3037a40356067e00d5820180356080e00d58157803560cc600d5806980356154a00d58212803560ea600d582138035609aa00d584188035605b600d5816e80356037200d5814c8035607da00d585b980356068600d5842b8035612ce00d5800380356000200d5822a8035602aa00d5828d8035601fe00d5806e80356051200d5855180356029a00d581ce8035602da00d58071803560efe00d5841380356164e00d582be8035609f600d5814d80356055a00d584c88035602b600d5815080356149200d581c480356075200d584ee8035604d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf384fa803ce080600f3822a803ce02aa00f3828d803ce01ba00f382e4803ce051200f38551803ce029a00f381ce803ce02da00f38071803ce164e00f38387803ce0afa00f38227803ce053600f380ad803ce075200f38524803ce144200f384ee803ce04d60b40806ac0ffc01ab0403006ac101c01ab02af006ac198c01ab0aa5006ac259c01ab) (ReplayFast.packedGroup 0 0xf38069803ce03fa00f3854a803ce05b2))))
def a13 : List (Nat × Nat) := [(8,0x174c1c20ac0488104060021), (11,0x1ac43880f807803841aa04902080f8060021), (13,0x6b10e205041c20d005002000f207102080f806002d), (33,0x1e20c905b82a4122085), (39,0x1ac438814104001e40e004101f00c005a029), (51,0x358197438a0f007083201800ac0500274130091), (53,0x35897e438a0f007083501900ac04e824410a08002080f0060021), (55,0x1c507803841a80cd06403001580a004e8260122084), (57,0x1c507803841900980488104060021), (106,0x1ac0ba21c507803401920ac04e82441000790388104060021), (121,0x65e31b17e41e00e106a033c1920c506002dc1620ae056028013a09104701c40a004f02680f006002d), (126,0xd620c004001fc0fa06e03201780a804101f00f0070030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x343004ec01d4013b0111004ec01ec013b0079004ec19fc013b0425004ec0b74013b08df004ec048c013b02c1004ec0f54013b03d3004ec1e9c013b0685004ec0454013b06eb004ec31b4013b009d009bc158408350123807b8048e00f60123831a8048e03fa0123816e8048e05b60123803b8048e07620123813f8048e04560123820c8048e1402012383b68048e056e0123825582982023704a3008dc18d40237067f008dc2a9402370427008dc07f402370857008dc259c02370425008dc0b74023702db008dc000402370299008dc29cc023701bf008dc154c023707a7008dc045c0237028b008a4046613ea011980fe8046605b2011980808046609da011981068290a022f09f5008bc0ab4022f0063008bc2644022f041b008bc09e416cd011581a18045615220115803e801d2020302d90080c2b6c0203022d029d403ce18e600f380fe803ce05ba00f383a2803ce0f6e00f383ae803ce106200f3803b803ce13e200f385b9803ce027a00f38115803ce050200f3812a803ce09ea00f3831f803ce140200f3849b803ce13b600f3824c8142a00e700010039c312c00e708830039c2a9400e709670039c101400e704530039c0d0c00e704270039c07f400e708570039c109400e702dd0039c0b6c00e700110039c24b400e703ff0039c001c00e702990039c01cc01e703ed0079c135401e703eb0079c06e401e70b730079c20c401e709f50079c03cc020304a30080c1a2c020306350080c0404022b003f008ac2d6c022b0451008ac044c022b0419008ac0614022b0429008ac290c022b0665008ac0704022b0693008ac276c022b09f9008ac056c022b01dd04144044e13ea011380fe8044e045a011381d78044e11f6011383108044e13ba011380e58044e13f2011381e68044e0796011380ec8044e0d120113826c8044e073209ca8080c07f4020302990080c2a54020302d90080c27d4020303430080c100c020300070080c000402030aa50080c1154020301550080c146c020302890080c2a8c0203014d0080c0e740203016d0080c15f40203015b0080c290c02030a210080c2774020304290080c13bc0203033f0080c073c020304830080c0e540203029b0080c187c020309910080c113c020300750080c00e40203007b02b6403ce154a00f38213803ce05b600f3816e803ce00e600f380dc803ce13ea00f3826a803ce106200f38000803ce189600f38008803ce125a00f3814c803ce07da00f385b9803ce055e00f38441803ce12ce00f38202803ce08a600f380fe803ce10ae00f381ff803ce080600f38203803ce081600f38207803ce08de00f3832b803ce000e00f38331803ce01e6010184ae8040602020113801f8044e16b6011382288044e0ff60113808980456116201158521804560cca011580e0804560d26011584ed8045613f2011580ad8045603ba08288089c0fb4022704070089c24c4022707350089c2a94022704270089c0b6c022702dd0089c06e4022709f50089c0a6402270b730089c07f402270a950089c0fac022704d50089c215c0227040b0089c103c0227046f0089c195c022700070089c0b4c0227010b0089c0ab402270113008ac33cc022b06df008ac08b4022b03af008ac23ec022b005f008ac2774022b044f008ac09941681011382078044e0f9a0113831b8044e13de0113821a8044e13ea011380fe8044e05320113854a8044e08de0113832b8044e000e011381398044e0d9e011384d08044e021e011381db8044e0416011380e08044e04be011382f38044e13f20113829e8044e14760113845f8044e02b6011381ed8044e020a011382188044e0b2a01138356806a2021f09e10087c27d4021f0a210087c2774021f04ef0087c072c021f09f90087c0f2c021f01d90087c143c021f025d04ed40436055a010d85528043612ce010d82028043608a2010d81ff804360806010d8203804360816010d82078043612ba010d8157804360cc6010d816c8043605b6010d816e804360372010d826a8043607da010d8229804360686010d800380436098e010d842b80436084e010d8237804360cae010d803d804360362010d84db8043604e6010d8150804360dbe010d802f8043616f2044e8085c0b4c0217040b0085c103c021707cd0085c18dc021709ef0085c10d4021704150085c2574021707350085c1d54021702d90085c0b6c021702dd0085c06e4021703430085c2a94021704270085c10940217046f0085c195c021702990085c01d4021701b10085c09cc021708fb0085c1b7c0217044b0085c18b4021706490085c03b40d91010180fe8040605320101854a8040605b2010184fa8040606860101820180406000e0101800080406154a0101822a8040602aa0101828d804061546010180a680406073a010180b6804060afa010180ad804061486010185108040613ba010182148040609de0101819f80406039e0101824180406072a0101814d804060c3e010184c880406089e0101803a8040600720101803d8132201e700010079c220c01e703ff0079c100c01e704070079c01cc01e702af0079c198c01e703ed0079c24c401e707550079c2a9401e704270079c07f401e702990079c312c01e700110079c24b401e702db0079c0b7401e701b90079c2a5401e702d90079c27d401e704d50079c20c401e70b730079c259c01e704050079c114c01e703430079c215c01e704250079c102c01e7040f0079c001c01e707530079c034c01e700d50079c03cc0203003f0080c2d6c020304510080c1fec020301010085c0ab40217001f0085c042c021b02170086c290c021b06650086c09dc021b01c10086c276c021b07150086c2a5c021b09f90086c07741085010b80698042e1062010b82148042e115e010b83308042e0632010b82438042e01c6010b84518042e0ade010b805c8042e0542010b82218042e02e20a2a8080c1094020307530080c1d54020302d90080c0d0c0203040b0080c103c020306c50080c3204020300750080c1984020302770080c09cc0361) (ReplayFast.packedGroup 3 0xf3830e803ce05b200f3815e803ce0c6a00f3820c803ce083600f385a3803ce01fa00f38156803ce00c600f3851b81152013b0001004ec312c013b0883004ec2a94013b0967004ec1014013b0299004ec0044013b092d004ec109c013b0073004ec31cc013b07fb004ec1144013b0b5b004ec114c013b0857004ec0b74013b03ff004ec100c013b0407004ec102c013b040f004ec001c013b0c7d004ec27d4013b0455004ec03cc013b04a3004ec18d4013b0119004ec046c013b0123004ec10a4013b009d009bc0ab4026f0063009bc2644026f041b009bc09e4026f024d05914048e13ea012381408048e14860123863d82c32013b0299004ec2a94013b0427004ec128c013b0635004ec0464013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d8202802760532009d8000802761896009d800880276125a009d82138027600e6009d86398027616b6009d84418027608a6009d81a180276084a009d816e8027605b6009d81ff802760806009d820380276000e009d804e803ce056600f385a9803ce0e4e00f380dd803ce077200f380de803ce0ede00f382dd803ce198e00f38251803ce15e6) (ReplayFast.packedGroup 0 0x9d85528027612ce))))
def a14 : List (Nat × Nat) := [(57,0xe283c01c20980488104060021), (78,0xe283841900980488104060021), (128,0x76b07c03841bc0d00500274102041), (133,0x6b032e87142020f00708340192079038010407c03801800b4052021), (134,0x1ac0ba21c50a084041f00f007083241620af05602a011c07002080fc060021), (135,0x3fc1c80e106b03501a00cf064831417c0b7057828013a084), (137,0x3f41e00e4070835019e0cc064831415e0ac0500274122084), (138,0x6b106002000dc06402080f807003001780b405200e), (139,0x76b32f18d81e20e4070835019e0ae04f010407e02f), (140,0x76b070835019e0a004e8244102041), (141,0x6b132e87141e20e106a02b8122085040010407003001780b4052021)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2990001c02240007015b0001c0a9400070afd0001c0624000700030006c128c001b068b0006c18d4001b04290006c006c001b000d00a5c0ac40297020300a5c182c0297042d00a5c323c02970c9300a5c10240297014b05844000e01ee000380748000e00f60003803c8000e083a000381ff8000e0806000382038000e0816000382078000e08de0003832b8000e0822000382228000e081a000382168000e0812000382028000e08a2000383fd8000e0b8e000380268000e1922000380198000e0c6e000380018065e1636019780628065e0fce058080c4c03dc031300e900c4c01e40313042300c4c0ea40313069500c4c274c031309ad00c4c107403130c5d00c4c17cc0313040d00c4c182c03130c8f00c4c10440313060900c4c1a6c0313068b00c4c02940313028f06434056e154a015b84948056e01d2015b82538056e0d2a015b81ff8056e0806015b82038056e0532015b80ad80626019a01898251806260d160189831a8062608520189800d80626001a01898101806260c1601898216806260c0e01898204806260c12018984c58062601ba04548066c100c019b04070066c102c019b040f0066c1044019b04450066c1034019b042d0066c1024019b00cd022a4056e18ba015b82298056e081a015b83058056e0c1a015b82088056e0c12015b82518056e0d16015b831a8056e0f7e04288093c25ec024f0acf0093c2824136100cd820e80336067600cd825380336135a00cd82108033608de00cd832b80336000e00cd855280336125200cd803e8033601d200cd807b80336022200cd831d80336006e00cd802680336013a00cd818d80336163600cd859c80336014a00cd806e803360fce06c4804ec1074013b0429004ec1efc013b05c5004ec1f34013b02cf004ec0d5c013b035b004ec2df4013b062d042c40226000200898625802260022008984968022600e60089821180226075200898253802260d2a008984d680226083a008984418022607fe0089820180226080e0089820580226081e00898237802260cae0089800380226154a0089814c8022603fa008984fa802260306008984948022600f2008980748022601ee0089804e8022609460089833f802260d160089831a8022608520089800d8022618ba0089822980226081a00898305802260182008980668022615fa008982f9802260fae0089835e8022611e6008980448049e19660127852c81c22019b01fd0066c1834019b00a90066c181c019b013d0066c1a6c019b01550066c0e04106100a9823e802a6015200cd824080336019a03e48055c0e04015701390055c049c0157038702954027600e6009d8552802760532009d8000802761106009d81ff802760806009d8203802760816009d82078027608de009d832b802761896009d800880276125a009d834a8027603fa009d84fa802760306009d84948027601ee009d803d8027600f2009d820e802760676009d825380276000e009d820880276081a009d8216802760812009d862e80276080a009d804e802ae15fa00ab8228802ae0ff600ab82e3802ae192200ab8026802ae006600ab831b802ae000600ab858d802ae0fce00ab8062802ae11a200ab85b6831ba000701110001c03dc000704210001c1074000704290001c031c000707d70001c1714000704b90001c141c000700030055c0b3c0157035b0055c2df4015700ab00adc1b6c02b705e900adc19a41205009d820880276081a009d820480276080a009d85528027618ba009d81ff802760806009d820380276085a009d814c802760816009d82078027608de009d832b802760d2a009d80fe8027613ea009d80c1802760846009d81d480276083a009d819d802760842009d80038027608aa009d801c80276013a015b80ad806261062018980aa8062605120189809e8062602660189821b806261052018984878062608a2018981ce8062602da015c80c1c0b640307097b00c1c08b40a75015d820e805760676015d84d68057608de015d832b805761252015d803d8057601ee015d82648057609f6015d814d805760672015d806b8057601a6015d82418057612ba015d8458805760d9e015d816282f4a02b7033b00adc0ffc02b7040300adc101c02b7040b00adc103c02b7046f00adc195c02b70aa500adc0a6402b7038100adc04e402b7053700adc08b402b7097b00adc243c02b7045100adc049c02b7038702954027603fa009d80ad802760702009d824480276013a015d81ce8146a02b705b500adc20c402b7013d00aa402760846009d81d4802760976009d834d8027612aa064a8039c000400e70c4b0039c004400e7092d0039c220c00e703ff0039c100c00e704070039c2a9400e702990039c0b6c00e702dd0039c109c00e709670039c215c00e701fd0039c101400e704530039c0d0c00e70073004ec31cc013b0b5b004ec1144013b07fb004ec027402b703ed00adc135402b701b900adc2a5402b7083d00adc27c402b70b7300adc20c402b70c7d00adc0b6402b7027900adc09fc02b7025500adc115402b7015b00aec01d402bb007900aec01ec02bb00f700aec03cc02bb04a300aec19fc02bb063500aec106c02bb042900aec106402bb08df00aec238402bb04d100aec12ac02bb0a67040f403ce154a00f384b3803ce084a00f38205803ce081e00f383aa803ce0e9a00f38079805760636015d831a805760c7a015d83d7805761672015d831c8045a02b709f500adc07f402b7000700adc000402b7029900adc0ab402b7005d00adc264402b7038900adc0ea402b7013700adc0edc02b7020b00adc070402b704f900adc07c402b7084300adc0df40f15013781d4804de071201378510804de13ba0137850f804de168201378352804de0266013781358166a024700790091c01ec024708e104e34045e0686011780008045e154a0117803a8045e00fa011785d68045e1506011783c78045e177e011781fe820ba01e703430079c215c01e70aa50079c259c01e704270079c000401e701b10079c045c00e9) (ReplayFast.packedGroup 3 0x9f50044c1624011302070044c108c011303a90044c1a54011304bb0044c10740113039d0044c04bc0113000d0044c20c4011301550044c04f4011301330044c20a4011309870044c070c0113016d0044c1754011301ef0044c1f54011304e10044c300c011309e70044c2d64011301910044c267c0113026500d340036040e000d81d48003606ba000d81c080036070e000d80558003618ca000d84aa800360736000d847d81632000700730001c2a94000700010001c220c000703ff0001c100c000704070001c102c0007040f0001c11bc000706570001c312c000700110001c24b4000706950001c049c000709290001c03dc000700e90001c01e40007041d0001c0cec000704a70001c001c0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42300a5c001c02970aa500a5c0a640297039d00a5c00340297083100a5c05540297028900a5c04f40297013300a5c10dc0297082900a5c05b402b90089807b8022600f20089834a80226083a0089814c8022618ba0089822980226081a0089830680226082200898251802260d160089831a802260852008980448052e0be6014b835e8265a0113) (ReplayFast.packedGroup 0 0xa5c081c0297040f00a5c11bc0297065700a5c1a540297012700a5c12ec0297))))
def a15 : List (Nat × Nat) := [(1,0xf007083501900980488104060021), (6,0xf8070835019e0c905d82e01640a90500274122085), (57,0x7141c20980488104060021), (68,0xba21c40a083c01c20d406783241800b705702b013a09104000c0058021), (78,0x3b59abc38817e0bc05c01f00f007082000ec04f02480e006002f), (84,0xeac7030b802000e2068026812406002f), (85,0xc40548274122085), (102,0xd605f90e203e01e00e1067032015c08002080c005a021), (121,0x3581974ba41c507e03e01e20e4070835015c08002080f807003001780b4052021), (139,0x35798d8ba40ae04001c80dc064027810407c03801800bc05a0290110084024004), (145,0x35785041fc0f803f01f40c803001780b4052024), (147,0x73f0e203e01e00e106a0274102041), (155,0x1c20de06b035017c0bb05b82c415c0ac050027412203a), (165,0xd606870e203c01c20d4067832415c0ac054827412204101800b4054021), (173,0xba21c407803841a80ce06402b81580910400104060021), (174,0xd5e1c407c03c01c20c005c02b81580a9053020009a04101800b405400c), (193,0xe7e0f807803841bc0d00500274102041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89900cbc1e9c0d8d010785528041e0d2a010782518041e0c6a010786568041e12520107807b8041e00fa010782148041e0412010781668041e083a0107819d8041e094e010782118041e0842010780038041e18ba010782298041e008e010782068041e0c16010783068041e031e010783048041e1956010780298041e0b9a010780268041e006e010782e28041e06b209b88046c0004011b08830046c312c011b00110046c24b4011b00730046c000c011b01890046c0824011b04230046c0ea4011b04a70046c1a54011b09ad0046c1084011b041d0046c0ffc011b04030046c101c011b040b0046c103c011b046f0046c195c011b09d10046c001c011b0aa50046c0a64011b04110046c0014011b04450046c1034011b042d0046c0a7c011b018f0046c0e74011b04090046c3174011b09cd0046c2c24011b04370046c00e4011b01910046c0b64011b0cad0046c2ecc011b049b0046c2b74011b02bb0046c0884011b0a210046c268c011b07ab0046c2824011b04e50046c139c011b04ed0046c0b54011b02670046c067c011b019d0046c0b2c011b09eb0046c0f04011b0caf0046c118c011b02c10046c08f4011b09c10046c273c011b08290046c13ac011b029d0046c04cc011b051f0046c0b24011b0ba90046c0a2c011b004b0046c041c011b04c90046c0ce4011b05770046c10ac011b09090046c193c011b008d02e14064608420191801c80646000e019181ce80646083a0191819d80646094e019184d680646154a019184948064600f60191803e8064601ee01918264806460c760191814d8064606720191819380646053a0191802680646006e019184e0806460b8a019185da806460852019181638193a031302cd00c4c129c0313069500c4c26b40313042100c4c2a940313029900c4c27d403130c7300c4c0014031304a300c4c18d40313011900c4c10a40313092900c4c01ec031300f700c4c04440313004700c4c013c0313045100c4c10140313060d00c4c10240313003900c4c10340313060b00c4c051c031304c900c4c181c0313022b00c4c18a40313048d00c4c0adc17b50147807b8051e0cfe014782518051e083a0147819d8051e0672014781938051e0b8a0147855a8051e01e2014783858253a008f0aa50023c24a4008f00f70023c01e4008f04a70023c1074008f00070023c114c008f05f30023c1834008f002d0023c3114008f06bd0023c2244188d0005820e800160676000582118001607fe0005820180016080e000585528001608220005820680016085a000582048001618ba000582028001608aa0005822880016121e000584628001605b20005802380016144e0c848001c01cc000706950001c000400070c4b0001c00440007092d0001c220c000703ff0001c100c000704070001c102c0007040f0001c11bc000706570001c0a64000701270001c000c000b02070002c0014028f0afd00a3c052c028f008900a3c051c0313082b00c4c04a40313013902784052e154a014b84948052e0222014b807b8052e00f2014b82538052e083a014b80038052e0532014b82518052e0d16014b831a8052e0852014b800d8052e0be6014b835e8052e1122014b86598052e0d0a014b85538106a01130aa50044c24a4011301090044c03dc011300810044c01ec011300790044c108c011303a90044c129c011306950044c26b4011304210044c1074011303ff0044c100c011304070044c102c0113040f0044c11bc011306570044c001c011302990044c10440113040d0044c102401130c5d0044c1014011304510044c1fec011300350044c1f340113095d0044c22c4011306370044c1af4011308910044c27bc011304350044c1294011306a90044c010401130c6d0044c10640113056d0044c0fc40113022d0044c0a24011302950247400d6067600358207800d60d5600358341800d61552003582b5800d6050e0035827a800d605120035809e800d60e4600358069810da000b02070002c2a94000b03ff0002c100c000b04070002c102c000b040f0002c11bc000b06570002c1a54000b01270002c24a4000b01110002c03a4000b007d0002c129c000b04230002c1084000b041d0002c001c000b02990002c0224000b0005001ac128c006b068b001ac18d4006b0429001ac006c006b0c5d001ac114c006b040d001ac1834006b0609001ac0374006b0009001ac181c006b013d001ac08ac006b0a23001ac0554006b020b001ac0a2c006b0623001ac253408350009840680026155e047c8002c081c000b02af0002c2a94000b09290002c03a4000b007d0002c1074000b033b0002c129c000b06950002c26b4000b04230002c1084000b03ff0002c100c000b04070002c102c000b040f0002c11bc000b06570002c001c000b02990002c1044000b04450002c1034000b0c7f0002c320c000b04090002c3174000b029d0002c0c84000b004d0002c0e74000b04550002c00e4000b00350002c00dc000b014b0002c0014001304370004c04f40013022b0004c288c001301550004c082c0013028b0004c188c0013089d036f400160f9a0005831c8001608420005801c80016053e000584948001601ee000580748001600f60005820e800160676000584d68001608de0005832b8001602ba000582648001619120005800480016000a018981938062608b603e280a5c2a940297029900a5c1724029700dd00a5c10dc029706c700a5c04f40297028b00aa40226040e008985528022607fe0089820180226080e0089820580226081e00898237802260cae0089834a80226024e0089849480226094e00898003802260532008980448052e029601898251806260d160189831a806260036042880a5c2a940297000700a5c0ffc0297040300a5c101c0297040b00a5c103c0297046f00a5c195c0297069500a5c049c0297092900a5c02240297007b00a5c01e40297042100a5c10740297041100a5c10340297040900a5c11540297003900a5c052c03130c9f00c4c146c03130c8500c4c0a1c07d1) (ReplayFast.packedGroup 4 0x8d800180236059a008d803980236083a008d819d80236094e008d834a80236135a008d8210802360002008d8625802360022008d8496802361106008d81ff80236000e008d8552802360312008d80468041e09460107833f8041e0c6a010782148041e195a010784948041e00f60107803e8041e01ee010780838051e009e014780cb8051e08a2014782028051e0c1a014782048051e0072014782068051e0c16014783048051e028e019d831d806760ade019d802680676006e019d844c806760e16019d855a8253a032f0aa500cbc1a54032f04a300cbc18d4032f0cad00cbc24a4032f00f700cbc01ec032f042900cbc0824032f02cd00cbc108c032f03a900cbc1074032f033b00cbc26b4032f042100cbc100c032f040700cbc063c032f09cd00cbc065c033b045500cec1024033b040d00cec182c033b060900cec32ac033b060700cec014c033b04c900cec0ce4033b032700cec1714033b00f104dc4065e154a019784948065e01ee0197803e8065e00f60197834a8065e09460197831a8065e08520197833f8065e094e019784d68065e08420197820e8065e0816019780cb80676064e019d80a380676156a019d821680676129e019d8304806760e16019d801b818ea032f003900cbc0cec032f000700cbc2a94032f029900cbc1324032f056d00cbc15bc032f05eb00cbc0a24032f063b00cbc328c032f004d00cbc0a2c032f))
def a16 : List (Nat × Nat) := [(1,0x7803841a80980488104060021), (2,0x6b02e887101c20c805702b015009d0488104060021), (4,0x6b10b802000f2071037013c09a030), (26,0x1ac0d0e12c09403e01a00a004e824411c07102080f007603701800b4052024), (35,0x6b12e887101c20ae05602a010007902080c0058021), (68,0x1ac0ba21c407803841a00ac054027412208e0400104060021), (70,0xe106a032015c0980488104060021), (165,0x6b12e887101f00f007083401580a80400104060021), (200,0x1abc3880f807882c0152080027813409204101800bc05a021)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x580cd8001610520005800b8001601060005804080016000a008b816c8022e042a04d28041c062c0107082b0041c05bc0a010005800b80016041200058113800160532000582118001607660005850f800160272000581c1800160b4e000584148001605120005851180016094e0005834a8001608420005814b8001607fe0005820180016080e0005820580016081e00058237800160cae0005800380016154a000580408001605b20005865680016176600058269800160a760005831a8001615ba0005815b80016094600058119800160822000580028020e088a0083821b8020e081a008382168020e053e008380c78020e073a008380b68020e023e008380508020e08120083862e8020e0112008382938020e09ee008385848020e1382008380258020e01160083804a8020e058a008381458020e0072008385018020e0ab2008382548020e0f5e008381648020e0106008d81f0802360132057a8040c0b34010302b30040c10740103033b0040c129c010306950040c001c01030aa50040c0a64010309290040c01ec010300810046c03dc011b01090046c0444011b00890046c1034011b04110046c128c011b067b0046c19fc011b07810046c18d4011b04290046c330c011b01890046c0d5c011b04d30046c0adc137d008984d6802260842008981ff8022608120089862e8022618f20089822a80226031e008981ce8022602da0089808f8022600720089826f802260536056c800bc089c002f0299000bc108c002f03b3000bc287c002f0139000bc0e0c002f05a7000bc20a4002f0421000bc0ea4002f0689000bc067c002f019b000bc0664002f0295000bc0a24002f0a23000bc0acc002f0695000bc1074002f03ff000bc100c002f0407000bc102c002f040f000bc11bc002f0657000bc2a94002f0053000bc24a4002f00f7000bc0444002f0089000bc005c011b040d0046c0054011b04110046c081c011b02150046c128c011b067f0046c1a2c011b0c8b0046c13bc011b06350046c106c011b02bd0046c10a4011b00ef0046c233c0d210089809c802260d2a008980038022615fa008984158022602de0089828080226029e008980a58022200a702d90029c2bdc12f5001785528005e18ba001782108005e07fe001782048005e08aa0017801c8005e094e001784d68005e083a001782018005e080e001782058005e081e001780038005e12520017803d8005e01020017807b8005e18f2001785938005e0ada001781ce8005e02da001784ec8005e0672001781938005e02ba0017821b8005e12be068a800ac129c002b040d000ac182c002b001702084000e00e60003834a8000e0846000382108000e0002000386258000e0022000384968000e1106000381ff8000e0806000382038000e0816000382078000e08de0003832b8000e0532000380018005604120015800a8014e011a00538029804a6031601298083804a6025201338421804ce105601338099813ca011b02090046c0b64011b0a0d0046c2ecc011b0a09056e4014e0412005381668014e094e0053834a8014e135a005382108014e083a0053814b8014e000e005385528014e0532005384948014e00f20053803d8014e00fa0053807b8014e0212005380888014e011a005380978014e0812005382068014e0822005382518014e0cf6005383c08014e0c6a005382148014e009e005380298065e08a2019783068065e03120197854a8065e141a019783048065e057a019785048065e10b2041a80c4c0afc0313027900c4c09fc0313041b00c4c32fc08310053834a8014e0822005382518014e0c6a005382148014e154a005384948014e00f6005381048014e0846005381d48014e135a005382108014e000e0053814c8014e031e005381ce8014e18e6005384e68014e17be005383048014e0c0e0053814d8014e19560053802981322025f03ff0097c1154025f00390097c051c025f018f0097c0e74025f012f00c4c2f7c031304f100c4c0a6c0313028902b64051e07fe0147822a8051e193e0147863c8051e0ce2014781438051e0512014783968051e051604f48078c31cc01e3023f0078c111401e30c630078c0a740c75008d8552802361252008d803e802360412008d8253802360d2a008d8211802360842008d814c8023618ba008d822980236081a008d8306802360822008d8251802360c6a008d821480236008e008d80c78023618e6008d809780236047e008d83048023609ee008d8631802361956008d814580236053a008d80298156a002b0003000ac0824002b02cd000ac01cc002b041d000ac0cec002b04a7000ac1a54002b09ad000ac108c002b0421000ac0004002b0c4b000ac0044002b092d000ac220c002b03ff000ac100c002b0407000ac102c002b040f000ac11bc002b0657000ac001c002b0aa5000ac0a64002b008d000ac0a94002b07b9000ac26d4002b083f000ac062c002b0107000ac0a1c002b00bf000ac24a4002b007b000ac03dc002b0147000ac00cc002b0411000ac1824002b04a3000ac18d4002b0429000ac013c002b0cab000ac2c24002b0053000ac1024002b060b000ac005401e301890078c0ce401e303270078c171401e300f104dc406260ada01898264806260ade01898144806260c0e0189816480626045605208019c2a94006709290019c051c006703ff0019c100c006704070019c102c0067040f0019c10340067042d0019c1024006704050019c2c24006707fb00194051e18ba014786028051e081a014783058051e0822014783eb8051e094601478214818d2017f02d9005fc2ecc017f0add005fc093c017f0a090591400ce083a0033819d800ce094e003384d6800ce084200338237800ce0cae003384e8800ce000e00338552800ce1252003383eb800ce00f20033803d800ce021200338088800ce0852003382e3800ce0ad60033849a800ce009a00338019802fe017e014782528051e0e0a014785648051e0d6a014782158051e149e08b68083c13dc020f04f10083c04e41055) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11803e80046083a001182658004600220017820d8005e17b2001781ac82462002301090008c19fc002304210008c0afc00230c8b0008c2c84002300af033c400160c6a000582148001602220005807b8001601d200058208800160cfe0005815f800160182000583df80016015200058304800160c0e000584fa8001603e60005800280046056e00118056800460c420011842e8267a000b06350002c10a4000b041d0002c0cec000b06f10002c2c8417b5000380008000e1106000380038000e0532000386258000e0022000384968000e052e000380398000e0842000382118000e075200038001800160766000581138001607060005850f800160d12000582d38001605120005809c800160332) (ReplayFast.packedGroup 2 0x1782778005e17ae001780ea8005e0a2e0017828a8005e03a200178122826ba002306350008c10a400230aa50008c24a4002301090008c001c002302990008c0044002f02b7000bc13bc002f0621000bc0aec002f0419000bc033c11810011831a800460852001180888004601ee))))
def a17 : List (Nat × Nat) := [(1,0x1c20980488104060021), (2,0x1c0cd121c40a083e01e00e106a0280100071024810406002f), (8,0x1c0cd621c407c03c01c20de06802000e204d02080c005e021), (10,0xcbe1c407c03c01c20d50640104060021), (11,0x7083781b80d006783341920b705682a414008c), (25,0x1a20ba21c407c03c41900b005602a010004101800b8042008), (41,0x73f07d03e01e00d505e0274102041), (65,0x7882f816e0af055024410e084), (68,0xcbc5d10e204b01e20c005b82b815809104380c004200c), (95,0xe7e0f807883841a80be05d82dc15e09d048820408203b), (120,0xd6068709703c41920a9050027412203e01d80c005e02d), (131,0x3401600af0500274122088), (151,0x18d8ba212e09604a01e20d006482dc15c0ac050024407c03c01d80dc06002d), (163,0x31b174425c12c094034015c0ac054028012203e01d80dc06002d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x998069802660e260099805c8228a002f0001000bc2a94002f0967000bc1014002f0401000bc26f4002f0883000bc0ffc002f0403000bc101c002f040b000bc103c002f046f000bc000c002f044d000bc133c002f0011000bc301c002f0425000bc19b4002f07cd000bc1d4c002f09d5000bc29fc002f02dd000bc109c002f092d000bc0a64002f0727000bc2dcc002f08ab000bc27bc002f0755000bc11dc002f0745000bc20c4002f0c35000bc310c002f0453000bc0d0c002f0007000bc0554002f051b000bc0a24002f013d000bc0534002f0aa3000bc30ec002f07e3000bc05b4002f077f000bc0a6c0dcd00118000800461106001181ff8004608060011820380046154a001180018004613aa001186218004612ce001182028004608a60011820580046081e00118237800460802001184de80046089a001183e6800460cda00118212800461156001184f7800460eaa0011823b800461242001180708004601d200118213800460e8a00118418800460e4e0011861a8004606860011853f80046125a0011816e8004605320011819f8004601aa0011803a800460762001183f680046003e0011809e800460db6001186518004611a204508001c000400070aa50001c0afc000700030008c1fcc0023095b0008c1034002308570008c22a4002304110008c107400230cc10008c19ec0023067f0008c1e04002306350008c00b400230cb70008c32e400230011000bc24a4002f0017004cc0acc013300f7004cc044401330429004cc21740133041b004cc03bc01330aa7004cc233c01330aaf004cc1a1401330a59004cc1a4401330507004cc11e401330aef004cc1a040133034b004cc0d240cb5002d8660800b60c6a002d8200800b6154a002d8166800b61976002d8494800b6005a0099830680266147e009984da802660c220099830780266009e009984248026608520099847880266142e041a8016c2a94005b09290016c18d4005b02bf0016c00b40133060f004cc223c01330611004cc023401330a17004cc26a40133041b004cc1be41979008d8210802360072008d807b8023600f6008d831a80236083a008d819d80236135a008d821480236011a0099820d8026601de0099855a80266113200998193815ba011b00f70046c01f4011b06350046c19fc011b041d0046c0b5c011b0b210046c1c2c011b0b0b0046c00dc1335002d8166800b6154a002d8016802361092008d82148023611e2008d850b8106a005b041d0016c00b4011b0aa50046c24a4011b00f70046c01e4011b00070046c1af4011b08910046c311c18890011800180046154a001180008004612b60011842b8004619820011831a80046081a00118208800460f020011833f80046083a00118454800460fe60011820080046057e001180038004605320011865b800461972001184948004601d20011807b8004602220011800b80046085200118045800460c1e00118008802360c1a008d84d5802360c22008d800d80236166e008d8158802361642008d820d8023601de008d855380236119e0b048008c000c00230aa50008c00040023095b0008c215c00230cc10008c18d4002307f30008c32dc002300170008c10a4002309290008c03a40023007d0008c01ec00230cb90008c1034002304110008c19fc002304210008c22a4002302990008c0044011b06110046c006c011b04710046c22e4011b02b1055840046000200118001800460fe6001185528004612b60011842b8004619820011831a80046196e0011800b8004619720011800880232011701110045c03dc011700790045c1074011706bd0045c2244011706850045c32cc01170aa7020d4005e000e001785528005e1432001785148005e0742001784388106a002308570008c2a94002309290008c03a4002306350008c1034002304110008c001c002302990008c10a4002300050008c02540023060b0008c183c00230011000bc0804002f01f7000bc181c002f0609000bc037400110011831a80046082200118045800460c12001184fa80046002e0011800880266028206068046c2a94011b00010046c000c011b095b0046c215c011b0cb70046c24a4011b01110046c03dc011b00790046c32e4011b0cc10046c18d4011b041d0046c1034011b04110046c22a4011b07f30046c1004011b00070046c21cc011b04290046c02340133060d004cc26ac0133060f004cc1af401330891004cc1a1401330cb3004cc2a9c0835008d800180236154a008d80008023612b6008d842b802361982008d831a8023610e6008d821480236196e008d84948023601d2008d865c80236081a008d8208802360fe6008d8003802360532008d8002802360c16008d804a802360c1e008d8046802660402009980fb802660c0e009983048026601ba0008804ac03dc012b0079004ac1074012b06bd04cb40236154a008d8000802360006008d84ad80236081a008d842b802360822008d866080236196e008d865c8023610e6008d831a802360116008d83048023613ea008d8008802360c0e008d814c802361252008d8002802360c16008d8214802360846008d81d38023601ee008d820e802360676008d825d80236000e008d81ce80236070a008d800b80236027e008d8419802360b1e008d80b680236024a008d8398802361806008d829480236059e008d82c680236058a0bd28045c10a401170aa50045c24a4011701110045c0424011700e90045c26b40117041d0045c1044011702bf0045c0a64011700dd0045c0024011706070045c022c011b02b70046c01cc011b02bb0046c08a4011b099f0046c1064011b07d906594022e01ee008b820e8022e0676008b80408022e1642008b820d8022e11ca008b8578826ca010300f70040c2acc0e8100738277801ce0c460073815e801ce10b2041a800bc2a94002f0929000bc0424002f0635000bc26b4002f0411000bc001c002f0299000bc27d4002f0011000bc181c002f00170039c0aec00e702290039c267c00e704190039c1f641965) (ReplayFast.packedGroup 4 0x26600060099800080266137a009983368026608220099820680266002200998552802661106009984ea8026618a6009983e680266125a0099800b8026618ba009982048026607fe0099820180266080e0099820580266081e009984558026613de009984948026601d20099803e8026600f6009982538026608420099820e8026605320099822a80266194e0099845c8026608e200998144802661222009985588026605160099815880552002f066d000bc1044002f040d000bc1024002f0405000bc108c002f03a9000bc24a4002f007d000bc01e4002f04a7000bc26b4002f0421000bc1074002f03ff000bc100c002f0407000bc102c002f040f000bc269c002f0a1d000bc04ec002f0671000bc1144002f0455000bc3124002f0687000bc232c0ff100118552800460002001180018004613aa001184418004607fe0011820180046080e0011820580046081e0011823780046000e0011814c8004605ba0011821280046084e001184b3800461886001182028004608020011822980046137a001184968004614fe001181a1800460cda0011845580046089a001183a2800460eaa001183938004613de00118267800460f9a0011861a8004610620011823b8004616e6001184908004601d200118070800460022001786038005e002e009980c38026616b6009982288026600ea0099800f802660db600998468802660fda00998331802660cca))
def a18 : List (Nat × Nat) := [(1,0xe104c0104060021), (8,0x7141e00980400104060021), (11,0x2e887101c00c005682741220800388180082030), (22,0xd625d30e203c41c209002080f8060021), (57,0x3b585f81c20dc06c034014008003c813c06e02f), (64,0x6b10e2050410007d03c81c40b0038), (69,0x3b59ac438814107082dc10007903880f8060029), (70,0x3819ac438814107c03c410006002080c005e02d), (74,0xd621c40a082dc10007903880c005e029), (76,0x2e903c015c0980400104060021)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25816a80096089e0025801c800960f4e002585448009610160025847b800960092002580258009600b2002584db800960ef60025835f800960cc6002582b9800960b8e0025801781162004700110011c0b3400470aa50011c0004004700030011c2754004702990011c02640047041d0011c1084004704a70011c3144004709290011c03dc004701110011c00dc004704010011c1014004704090011c1034004704110011c19b4004708b50011c009c004700250011c008c009b0ac10026c0b9c009b094f0026c32d4009b0bdd0026c3284009b0c730307400de154a0037804c800de125200378088800de02120037807b800de00f60037803c800de000200378001800de13aa00378629800de0c6a00378267800de18a200378253800de135a0037820e800de002200378441800de07fe00378201800de080e00378205800de081e00378003800de0532003784de800de125a00378336800de115600378208800de13de00378206800de081200378202800de016e0037862e800de006e004d84da80136107e004d8228801360ff6004d8222801360d7a004d8448801360ff2004d83858013618da004d820c801360fca004d852782bfa006f0003001bc0004006f09bd001bc19b4006f0411001bc1034006f0099001bc2a94006f0299001bc001c006f0883001bc2754006f0011001bc314c006f0c51001bc24a4006f0079001bc03dc006f0109001bc24b4006f0409001bc1014006f00b7001bc3174006f007d001bc01ec006f04a7001bc1084006f041d001bc0ffc006f0455001bc00dc009b0c850026c0814028d0037804c800de084200378001800de0002003784de800de0cda00378208800de081a00378552800de053200378003800de1106003784ea800de002200378629800de18a200378494800de00f20037807b800de021200378496800de081200378202800de016e0037862e800de00720037803e800de00f60037820e800de067600378253800de135a003781ff800de080600378203800de081600378207800de18e600378078800de088a003783f6800de0b9a00378026800de006e00b982e2802e6067200b981ac802e6194a056e805bc26b4016f0423005bc1084016f041d005bc0a8c016f018d005bc2ab4016f0c55005bc1af4016f0891005bc0b24016f0249063040266002200998552802660002009980018026613aa009984418026607fe0099820180266080e0099820580266081e009982378026605320099816e80266084a009982138026612ce0099862180266080a00998229802660802009981a180266137a009984968026614fe00998336802661156009982268026618e6009983aa802660e9a009983938026613de009983658026616b6009982288026618fa0099822a802661512009983d380266013200b78057802de00ea00b7803e82a0a015f00070057c0004015f02ad0057c007c015f00630057c0bbc015f0275041c402660002009984418026607fe009985528026612ce0099814c802660006009984ea80266084e0099816e80266002200998202802660802009984968026608060099820380266137a00998336802660e4e0099863e8026608aa009986398026608a2009985ad802660816009982078026608de0099822680266099e0099839a802660c020099853f802661886009982298026606860099842b80266084a0099800380266180e0099804c802be00ea00af8156802be003e00af84c8802be00c600af836d802be05de00af841c802be04e200af8176802be015e00b78161802de0e0600b784ed802de1386044a8057c102c015f040f0057c11bc015f044d0057c133c015f0c070057c0d5c015f066d0057c1c9c015f04270057c27a4015f07550057c1104015f08ab0057c27bc015f09330057c1c4c015f076d0057c0974015f01050057c1b040f4500998000802661106009981ff8026608060099820380266081600998207802660006009985528026612ce00998202802660802009984de802661156009984f780266084a00998336802660eaa0099823780266089a0099814c8026613aa009982138026605ba0099800880266125a009983938026618fa0099822a802660f4e009983a6802661512009986398026608a20099831a802660d960099853f802661886009982298026606860099803e8026603620099854180266055a0099800f8026600c6009981778026604e208e88008c2a94002300010008c000c002309d50008c220c002303ff0008c100c002304070008c102c0023040f0008c11bc002300070008c0a6400230011004cc0b6401330bcd004cc00ac0133097d004cc2b5c01330bcf004cc0b7401330427004cc259c01330c43004cc19b4013303a1004cc095c01330b2d004cc101401330745004cc1c9c01330697004cc20e401330401004cc30d401330831004cc0ec4013301b3004cc24b40133013d00aa40046154a00118000800460006001184ea80046000e0011800880266083a0099821080266094e009986298026618a200998494802660f9a0099803c8026600f60099803e8026601d20099807b80266013200af8200802be080a00af8204802be081a00af8208802be0cda00af8050802be0c2200af8056802be0c1a00af857e802be0c1e00af8192802be112200af835e802be0d5606848056c19fc015b04210056c1074015b08b90056c11c4015b06850056c2ac4015b06870056c1aac015b00b70056c0134015b033902f240286080200a1820280286081200a1820680286082200a184d380286143a00a1830780286012a060c804cc2a9401330011004cc24a4013300f7004cc01ec01330079004cc000401330003004cc275401330c53004cc1f3401330c51004cc10840133041d004cc220c013303ff004cc100c01330407004cc102c0133040f004cc001c013309bd004cc24b40133066d004cc10440133040d004cc102401330405004cc005c01330c5d004cc026401430afd0050c1144014307fb0050c2244014306bd0050c1aac0ff1) (ReplayFast.packedGroup 3 0x2990008c1814002304530008c100c002308810008c101c002307450008c20c40135000380038000e0002000385528000e0532000384418000e07fe000382018000e080e000382058000e081e000382378000e0006001184ea80046051a001180088008e00460025816c8009600da00258038800961792002585e6800960056002580348009605ba0025821280096084e002584b38009610ae00258621800960cda0025845580096089a002582028009608a6002583a2800960eaa002583a6800960f6e002583938009613de00258267800960d960025820080096192a002584f88009615fe002584968009608a2002583fd8009613d20025841c80096052e0025863e800960f82002580d68009608aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6350012c1f34004b00dd0012c008c004b04070012c100c004b079f0012c0ffc004b07970012c2cfc004b001303be4008e01ba002382e48008e0816002383a98008e01fe002383318008e081e002382ae8008e0852002384778008e149a08bc8008c2a94002304270008c07f400230c430008c259c002304050008c0b74002300030008c00040023) (ReplayFast.packedGroup 1 0x4b00e90012c01f4004b00110012c310c004b0aa50012c1094004b02dd0012c0b6c004b00030012c001c004b00010012c0a64004b))))
def a19 : List (Nat × Nat) := [(1,0x4c0104060021), (8,0xd601c5078038415c09102080c0058021), (17,0x1dacd6065d0e285c01c20a004c824410007102780c005e02d), (18,0x70335807142820f007082b812208002080c005e021), (80,0xba61c40a082dc15a09104001e40e2030), (86,0x70335887102f017009704b016e08003c81c40c203e01800bc05a021), (87,0x3e41e20e4070035019e06002080fc05e021)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x258212800960022002583458009601ba00258251800960c6a002582138009603fa0025800380096098e0025842b8009612ce0025816e800960006002581cf8009600020025814c80096193a00258012800be0686002f8017800f60072003d803a800f6055a003d83cf800f61322003d8031800f600ba003d8203800f60712003d820d800f611da003d83a4800f613ba003d8134800f6007a00498418801261052004986518012606ea004981bb81d1a007b04a3001ec18d4007b09dd001ec09a4007b09f7001ec10a4007b067f001ec0b74007b02db001ec176c007b04d5001ec29cc007b01bf001ec00dc007b0b4f001ec20e4007b0af9001ec03e4007b05f5001ec09cc007b0713001ec235c0831003981a1800e6193a003984fa800e603fa00398198800e606660039819f800e6085200398526800e60436003982db800e60832003982d6800e6057600398068800e610620039823d800e6194600398082800e6051205668017c0094005f0aa50017c109c005f02990017c0b74005f00030017c3274005f09f50017c1094005f00110017c1a2c005f00dd0017c128c005f06350017c07f4005f0c430017c001c005f04c70017c215c005f09670017c0e7c005f00010017c01f4005f00e90017c004c005f002f001cc10a400730027001cc0ab400730991001cc018c0073005d001cc0e240073041b001cc23b400730749001cc277400730269001cc00dc00730831001cc20a400730ca3001cc0dd40073037703a3400de05b6003784a2800de0bb60037826a82652005f01090017c01ec005f0aa50017c109c005f01fd0017c310c005f02dd0017c001c005f039f0017c0a64005f021b0017c0544005f05ad0017c0a24005f083100aa4009e05b6002782128009e01d2002784a28009e01ee0027803e8009e01ba002782518009e0c6a002782138009e14b6002783998009e1286002782ac8009e007a002785578009e0d0a002783518009e101e0027820c8009e056e06208012c0a64004b02dd0012c000c004b0c9d0012c0044004b0aa50012c109c004b01fd0012c310c004b09670012c1014004b08570012c0b6c004b00070012c0004004b06050012c114c004b08810012c2cfc004b037f0012c1b94004b0aa30012c24f4004b003b0012c0554004b006b04184004e154a001382128004e05ba0013816d8004e000e001380008004e080e001382018004e0f3e001381ff8004e0f2e0013859f8004e0026077c8008c2a94002304270008c07f400230c430008c0b74002300030008c0004002302990008c0044004b0c4d0012c146c004b04890012c21d4004b09830012c101c004b08810012c100c07fd0011801380046154a001182138004603fa0011800380046098e0011842b8004612ce0011816e800460006001180008004605320011809580046193a0011800880096055a002583cf8009613220025802e80096080e002581c4800960e8a002583db8009611da002584188009610520025865180096119a002581ba8009606ee002581d8800960b5e01a48008c000c0023002b0008c009c002300250008c04ac002300110017c0d0c005f0aa50017c109c005f01fd0017c310c005f08570017c1094005f02dd0017c0b6c005f00070017c0004005f02990017c01d4005f032b0017c0cc4005f033f0017c10a4005f002f001bc100c006f03ff001bc2204006f0797001bc2cfc006f037f001bc2584006f01af001bc1b94006f0013001bc08e4006f0aa3001bc1514006f0155001bc0a54006f0831001bc186c006f0745001bc1cac006f05fd001bc1ebc1235002f8214800be0256002f80fe800be05ba002f8203800be0816002f83a2800be0eaa002f83db800be081e002f8418800be0f5e002f8498800be12ba002f849a800be1946002f820b800be0046002f83a9800be0512002f84e8800be01c6002f82b6800be0efe002f8387800be0072002f801e800be086e002f8068800be089e002f8218800be119a002f80f2800be0856002f8414800be0d1a002f81cc8315a0057012b0015c2a94005704270015c0b74005700070015c0e7c005700010015c0a640057021b0015c1b340057066f0015c16b4005708250015c13a4005708810015c20a400570a650015c0e64005703ff0015c2334005708770015c100c0057075d02034009e154a002782138009e03fa002786218009e12ce0027816e8009e0006002780008009e05320027822a8009e0bf2002781ff8009e080e002784408009e0e8a002784188026a004b00030012c04ac004b0aa50012c109c004b01fd0012c001c004b04c70012c215c004b09670012c0004004b02990012c0094004f02ad0013c1e7c004f09910013c0174004f04070013c0e24004f07450013c23b4004f08310013c20a4004f0ca30013c2334004f03750013c0ddc004f075d0013c16bc0349002580128009e00fa002785528009e084e0027814c8009e05ba002780018009e193a002784fa8009e03fa002786218009e084a0027816d8009e000e00278013800ae1692002b8372800ae1546002b80aa800ae0516002b8418800ae0c36002b83a2800ae0e56002b80df800ae08de002b831b800ae0efa002b821f800ae13de002b806e800ae086a046a8013c0094004f01110013c03a4004f00110013c2a94004f04270013c1094004f00030013c0004004f02990013c2204004f03ff0013c100c004f04070013c102c004f07550013c1cd4004f07b70013c33a4004f040f0013c24c4004f06370013c105c004f09ef0013c009c005700230015c2574005708b10015c10d400570a4d0015c09dc0057046b0015c1064005706df0015c18b40e31002382058008e081e0023816d8008e0b920023806e8008e0046002b83a9800ae16e206628013c0004004f08810013c0ffc004f04030013c101c004f07b70013c24c4004f074d0013c03a4004f007d0013c0d0c004f0aa50013c259c004f04250013c0cfc004f00ff0013c10d4004f0c3f0013c11ac004f0bbf0013c2c3c004f06c70013c00f4124d) (ReplayFast.packedGroup 3 0x2f81ff800be0c0a002f8203800be1102002f83cb800be0686002f81bf800be003e002f862b800be189e002f8551800be02aa002f8423800be0286002f8418800be0292002f828d800be1862002f83e1800be0d9a002f801c800be0852002f803a800be01d20aec8012c0044004b068b0012c19fc004b04a30012c2a94004b04270012c07f4004b0c430012c259c004b04050012c1094004b02dd0012c0b6c004b00030012c0004004b02990012c0374004b00250017c3134005f051b0017c1224005f0a9f0017c13cc005f05570017c260c005f08370017c0a24005f08810017c2c94005f03ff0017c1144005f04030017c0cf4005f04070017c2a3c005f00a50017c028c005f0607021640096154a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1450012c154c004b0c430012c259c004b04050012c0004004b06050012c114c004b04030012c2204004b0235020340046154a001182138004603fa001186218004612ce001182128004605ba0011816d80046000e0011800180046073e00118000800460532001180088009609460025833f800960d160025831a80096004a002f822a800be0bf2) (ReplayFast.packedGroup 0 0x12c0b74004b02990012c2a94004b04270012c07f4004b))))
def a20 : List (Nat × Nat) := [(8,0x1c5078038415c0910400104060021), (9,0xcb81c509702b815806e02080c005e021), (17,0xd6065d0e285c01c20a004c824410007102780c005e02d), (18,0x6b00e2838415e0990488104058021), (19,0x1ac438a14107083781a00c005002000f207101f00c005e02d), (21,0x6b00e283e41c20a904c8244082021), (27,0x1ac4cba1c50b8021410007903881b809e030)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41820180106080e00418205801060f6e0041839380106046a004182078010613c2004184fa801061102004186748010608a2004183fd80106067a0041803a80106055a0041800f801060db2004180208012e12ba004b80268012e0096005982148016604360059813b801660cde0059820d8016610520059802f80166089e005981c48016602fe0059824b8016602e2005984ed8016603ba005984288016613f2005984ee8016603820acc8026c0ab4009b02990026c2a94009b04270026c101c009b07270026c27d4009b0ce90026c1edc009b02dd0026c07f4009b01450026c154c009b08570026c001c009b039f0026c09cc009b02310026c2974009b041b0026c189c009b09dd0026c017c009b075d0026c113c009b08fd0026c0e24009b03ab0026c1a94009b0a530026c2524009b018104ed4012e05a6004b82018012e080e004b82058012e081e004b84ae8012e154a004b84b38012e080a004b814c8012e0006004b82138012e184e004b82288012e0e4e004b83db8012e1886004b842b8012e05ba004b80038012e073e004b82988012e0832004b81ab8012e0016004b83318012e086e004b81578012e11fa004b85298012e0092004b81c78012e0712004b862b8012e098a004b82278012e07ee004b86058012e058609268024c131c0093039f0024c2524009307490024c2d8c009303f70024c05bc14e1000b81a18002e0162000b8005829ba0083033d0020c102c0083040f0020c1edc008307550020c0d0c008302dd0020c07f4008301450020c154c008307530020c0104009306610024c2f44009306630024c03140093097f0024c1f4c0093091d0024c0a74009302a10515401060ea6004183938010613ea0041867480106081600418207801060f6e004183aa8010605ba004180fe80106028a004182a98010600820049821480126149a0049813b8012608320049838a8012601a2004985e88012610120049833180126018a08a28020c0514008301fd0020c030c008301850020c1064008302730020c1c54008307790020c1f4c0083091d0020c0a74008302a10515400f60002003d8552800f607fe003d8301800f60f2e003d819e800f6003e00748017c000c005f00110017c0094005f02dd0017c0a64005f0aa50017c109c005f01fd0017c0514005f05530017c309c005f0c430017c259c005f04050017c1004005f08570017c1094005f00070017c0004005f00790017c01ec005f01110017c00bc007b040b001ec1d54007b0735001ec1edc007b0727001ec08d4007b040f001ec2784007b09f5001ec2204007b0ce9001ec0ffc007b0451001ec1fec007b0403001ec0cf4007b0039001ec2574007b003d0020c0ab40083001f0020c1b64008300410024c10a400930a4d0024c086c009302770024c10640093066f0024c307c009308290024c113c0093017f0024c125c0093029d0024c171c009306630024c035c11d50041801e8010605320041855280106084a004180018010600220041801280106005e00418213801060e4e004184fa8010619d2004184b380106080a004186138010600020041816e8010603fa004180a2801060aa60041811a80106110200418228801061886004183fd801060072004183e680106082a0041820580106081e004184ae801060e6a0041843a8010601ee004181a180106082200418169801060362004180868010604e60041852e801060c42004182168010608360041822580106056e004180638010601da0506801ec0a64007b0aa5001ec1094007b0003001ec0044007b0025001ec00bc007b0427001ec1c9c007b09f5001ec33a4007b0967001ec1014007b0c27001ec0004007b02dd001ec07f4007b0145001ec154c007b0235001ec2204007b0451001ec310c007b07fb001ec00e4007b040b001ec103c007b07cd001ec18dc007b09ef001ec10d4007b095d001ec11bc007b0735001ec1d54007b0111001ec00f4008304290020c2934008302770020c10640083041b0020c19240083062d038c400f60532003d8552800f6084a003d8001800f60022003d8012800f6005e003d8213800f60e4e003d84fa800f619d2003d84b3800f6080a003d8613800f60002003d816e800f603fa003d80a2800f60aa6003d811a800f61102003d8228800f61886003d83fd800f60072003d83e6800f6082a003d8205800f6081e003d84ae800f6067a003d839a800f601ee003d81a1800f60822003d8169800f60216003d80d8800f6085a003d8139800f614ba003d8310800f6018e003d820d800f60896003d815b800f601da0506801cc0cf40073040b001cc103c00730755001cc03a40073007b001cc01e400730343001cc0b6c00730a8b001cc00e4007b0661001ec2dc4007b04870331400e6081600398207800e60eaa00398074800e60072003d837a800f61012003d8214800f604ee0714801cc102c00730343001cc034c007300d1001cc198c00730437001cc106400730121001cc08a40d6d002f803c800be0006002f8008800be004a002f81a1800be05ba002f814c800be154a002f8213800be03fa002f80a2800be0aa6002f8613800be084a002f816d800be000e002f81cf800be0002002f8203800be0806002f81ff800be0c06002f8440800be0f2e002f859f800be067a002f8192800be06fe002f80d7800be1202002f800f800be0bfa002f8627800be050e002f82b5800be0ad2002f85ae800be058a002f81a8800be005e0039801c800f612ba003d83a8800f60ebe01ec801cc0e7c0073037f001cc313c007301fd001cc06bc00730111001cc00e4007b0429001ec2934007b065d001ec09dc007b0419001ec0564007b041b001ec290c007b0965001ec0b440c6500398192800e602120039803d800e600f200398357800e60bee0039837d800e60d5200398020800e6083200398264800e6116604368017c0c94005f01110017c01ec005f06ab0017c0314005f05f70017c103c005f0aa90017c193c005f0a4d0017c09dc005f04190017c16fc0835) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41849e80106189e004181438010600ea0041803c8010601d2004185ae8010608ee004182598010612fe004181818010607de004180dd807b2005f02dd0017c0a64005f05530017c310c005f02db0017c000c005f00070017c0004005f04070017c100c005f03ff0017c1814005f06030017c2204005f0b3f0017c0d0c005f033d0017c0c94005f09010017c17f4005f003d0017c0a1c005f00790017c01ec005f056b0017c1aac0fb90025816e8009605320025855280096084e002580fe800960022002580a2800960aa60025800180096184e002586218009612ce002582028009608020025800380096098e0025842b80096084a002581cf80096000200258012800be0686002f801780106007a) (ReplayFast.packedGroup 2 0x10605ba0041814c80106154a004182138010603fa004180a2801060aa60041800180106184e004186218010612ce004182028010610ae004182128010605b60041800380106073e004180008010608a6004182f8801061102004183cb80106167e0041819e8010606fe0041848080106003e))))
def a21 : List (Nat × Nat) := [(5,0x17e8ba20ac05401f40f204d02080c005a01d), (18,0x6b00e283c01c20910400104060021), (23,0x358997038a0d0054024411c0800388104060021), (28,0x6b032e871428210107803841bc0a004001c409e04101800b4052024), (30,0x2fc050015008002080f0060021), (32,0x3ab1c0c38a0e1057824410007102080c0058021), (36,0x18d8bf21c507f832018e0be05b82c815e099)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2dd0038c0bac00e303ef0038c05a400e30a250038c2b3414550069800f801a6055a0069819e801a60082006981a1801a60c6a00698552801a6084e006980a2801a603fa0069842b801a6084a00698001801a60532006980c2801a6083200698026801a608360069802f801a6089e0069806d801a60c6a0069814c801a6154a00698213801a6028a00698212801a603fa00698020801a606860069819e801a6030a0069820c801a6018600698169801a605b600698001801a6000e00698000801a617a200698034801c6014a007184bf801c60fa600718070801c601f200718451801c60ad60071825b801c6010e080e8034c07f400d3006d0034c27d400d30a5d0034c279400d3006d0034c27d400d303890034c0b7400d301fd0034c051400d305530034c0e7c00d300690038c189c00e303cf0038c252400e302eb0038c23f413f1006d816e801b605b6006d80dc801b6037602ea8034c0eac00d303890034c013400d302dd0034c07f400d301450034c154c00d304c70034c0e7c00d309f50034c297400d306270034c277400d3045d0034c0bac00d306a50034c065400d303ef0519401360466004d813982e0a005f03430017c2a94005f04270017c07f4005f08570017c1094005f02dd0017c0b6c005f00030017c001c005f00010017c0a64005f08810017c1e5c005f0b3f0017c06bc005f001f0017c113c005f00750017c0ccc005f033f0017c10a4005f0a4d0017c09dc005f04190017c106c005f00d10380400760946001d833f800760082001d81a180076154a001d82138007603fa001d80a2800760532001d800180076184e001d8017800760c6a001d862180076051a001d84b380076080a001d820080076084a001d816d80076000e001d81cf800760526001d80008007600f2001d803d8007601d2001d807b800760212001d808880076128a001d85bd8007608ee001d8026800761102001d8228800760ff6001d819e8007612fe001d803480076003e001d836c8007600d6001d821480076149a001d820c8007601a2001d846a800760d46001d82b3800760fba001d800e801b606aa05108035c030c00d70b570035c15c400d7056b0035c0c7c00d7031d0035c11a400d7008501a3401a6094600698552801a6084a0069833f801a605b6006984a2801a608ee006984bf801a616f6006981a1801a60c6a00698146801a6084e00698001801a6052600698003801a605320069802c801a6085200698526801a604360069820c801a601a20069846a801a60d46006982c1801a6058a006983ee801a60ec20069835d801a6059e006984eb8106a00b3033d002cc030c00b30b57002cc1c4400b3056b002cc0c7c00b3031d002cc11a400b3008501a3401360946004d833f8013605b6004d84a28013608ee004d831a8013606fe004d8627801360096004d84ca801360c0e004d821480136085a004d852680136102a04188025c0b74009701fd0025c0514009705530025c0b6c009703ef0025c06ec03d9) (ReplayFast.packedGroup 4 0x4010008c215c002304270008c1094002302dd0008c000c002300070008c0004002302990008c310c002301fd0008c0044003b0145000ec309c003b0025000ec128c003b067d000ec19fc003b068b000ec18d4003b0041000ec0d0c003b001d000fc00f4003f0403000fc00bc003f0451000fc1fec003f033d000fc01d4003f001f002fc1e3c00bf0069002fc127400bf0b49002fc06bc00bf044f002fc017c00e3041b0038c09dc00e302730038c10a400e30185020c401a6067a00698020801a606860069831a801a6154a00698213801a6028a006980fe801a6084a0069816d801a600060069814c801a600d200718214801c6149a0071820c801c601a200718038801e6128a0079805e8228a00e300410038c18d400e300030038c0a6400e300690038c10a400e30a4d0038c106400e300d10038c0cf400e303430038c2a9400e304270038c051400e301fd0038c109400e304770038c2f4400e30071003cc205400f300c50451401c605ba0071814c801c6154a00718213801c603fa007180a2801c60aa600718001801c6000e0071810d801c60cde00718414801c6149a0071820c801c601a20071800f801c6055a007181a1801c610ae007181cf801c6000200718036801c613ea007182db801c609da0071813b801c608360071802f801c6089e007181c4801c602fe00718038801e607da007984b4801e6025a007983b2801e6152e007980e6801e614aa05128038c01b400e309f50038c131c00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d83728007614d2001d81ff8007608aa001d820180076080e001d842b80076084a001d816e80076075a001d806f800760052001d8251800760d16001d8579800760c6a001d806e80076003a001f82148007e067e001f84ca8007e01d2001f800f8009600ea0025824280096068a002582278009608320025832a80096045a00258667820a2003f03ad000fc0dfc003f0007000fc131c003f0857000fc2a94003f0967000fc0b74003f039f000fc0004003f0299000fc0ab4003f0991000fc018c003f005d000fc0e24003f041b000fc1cc4003f03bd053540076075a001d81cf800760436001d832e800760b5a001d80ac800761052001d851080076026a069c8008c2a94002309670008c10140023) (ReplayFast.packedGroup 0 0x7606fe001d801d80076000e))))
def a22 : List (Nat × Nat) := [(8,0xe283c01c20910400104060021), (14,0x6360e283c01c20c005702b41520a004f02741320900400104060021), (37,0x38a0e106783341900af0500274132091), (38,0x1fe0fd070833c132091), (44,0x2f012806002000f2071032013009004502080f80780300148090030010), (53,0x5e025008003c81c40c804c02401140700300148090030010), (54,0x38a0d504f013009001e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1670 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1670 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1670 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1670 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1670 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1670 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1670 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1670 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1670 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1670 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1670 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1670 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1670 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1670 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1670 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1670 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1670 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1670 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1670 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1670 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1670 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1670 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1670 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1670 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1670 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1670 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1670 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1670 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1670 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1670 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1670 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1670 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1670 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1670 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1670 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1670 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1670 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1670 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1670 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1670 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1670 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1670 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1670 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1670 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1670 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1670 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1670 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1670 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1670 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1670 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1670 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1670 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1670 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1670 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1670 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1670 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1670 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1670 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1670 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1670 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1670 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1670 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1670 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1670 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1670 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1670 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1670 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1670 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1670 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1670 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1670 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1670 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1670 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1670 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1670 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1670 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1670 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1670 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1670 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1670 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1670 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1670 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1670 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1670 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1670 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1670 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1670 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1670 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1670 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1670 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1670 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1670 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1670 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1670 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1670 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1670 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1670 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1670 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1670 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1670 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1670 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1670 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1670 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1670 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1670 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1670 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1670 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1670 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1670 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1670 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1670 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1670 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1670 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1670 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1670 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1670 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1670 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1670 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1670 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1670 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1670 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1670 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1670 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1670 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1670 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1670 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1670 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1670 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1670 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1670 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1670 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1670 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1670 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1670 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1670 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1670 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1670 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1670 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1670 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1670 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1670 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1670 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1670 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1670 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1670 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1670 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1670 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1670 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1670 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1670 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1670 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1670 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1670 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1670 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1670 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1670 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1670 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1670 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1670 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1670 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1670 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1670 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1670 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1670 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1670 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1670 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1670 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1670 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1670 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1670 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1670 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1670 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1670 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1670 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 5, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1670 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11141) : outRef i%2≠0 → outRef i/2<1670 ∧ newAt (outRef i/2)=i := by
  by_cases he0_87 : i<5568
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
    · by_cases he43_65 : i<4160
      · by_cases he43_54 : i<3456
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
          · by_cases he48_51 : i<3264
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
        · by_cases he54_59 : i<3776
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
              · by_cases he57_58 : i<3712
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
          · by_cases he59_62 : i<3968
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
      · by_cases he65_76 : i<4864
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
            · by_cases he73_74 : i<4736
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
        · by_cases he76_81 : i<5184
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
          · by_cases he81_84 : i<5376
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
  · by_cases he87_131 : i<8384
    · by_cases he87_109 : i<6976
      · by_cases he87_98 : i<6272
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
          · by_cases he92_95 : i<6080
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
            · by_cases he95_96 : i<6144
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
        · by_cases he98_103 : i<6592
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases he100_101 : i<6464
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
          · by_cases he103_106 : i<6784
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
            · by_cases he106_107 : i<6848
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
      · by_cases he109_120 : i<7680
        · by_cases he109_114 : i<7296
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
              · by_cases he112_113 : i<7232
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
          · by_cases he114_117 : i<7488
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
        · by_cases he120_125 : i<8000
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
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
          · by_cases he125_128 : i<8192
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
    · by_cases he131_153 : i<9792
      · by_cases he131_142 : i<9088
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
          · by_cases he136_139 : i<8896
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
        · by_cases he142_147 : i<9408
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
          · by_cases he147_150 : i<9600
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
      · by_cases he153_164 : i<10496
        · by_cases he153_158 : i<10112
          · by_cases he153_155 : i<9920
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · by_cases he156_157 : i<10048
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
          · by_cases he158_161 : i<10304
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
        · by_cases he164_169 : i<10816
          · by_cases he164_166 : i<10624
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
            · by_cases he166_167 : i<10688
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
              · by_cases he167_168 : i<10752
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
          · by_cases he169_172 : i<11008
            · by_cases he169_170 : i<10880
              · have h := routePg169 ⟨i-10816,by omega⟩
                rw [show 10816+(i-10816)=i by omega] at h
                exact h
              · by_cases he170_171 : i<10944
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
            · by_cases he172_173 : i<11072
              · have h := routePg172 ⟨i-11008,by omega⟩
                rw [show 11008+(i-11008)=i by omega] at h
                exact h
              · by_cases he173_174 : i<11136
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11141 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11141 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11141 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11141 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11141 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11141 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11141 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11141 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11141 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11141 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11141 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11141 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11141 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11141 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11141 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11141 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11141 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11141 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11141 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11141 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11141 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11141 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11141 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11141 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11141 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11141 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 6, newAt (1664+i.val)<11141 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1670) : newAt i<11141 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
