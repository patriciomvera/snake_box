import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x6ae9ab306bc1ae6b0dabd06a9ab76ad6b94ae3ab84adeab6cad6eb4eacf4fdc3f7502658a550a3d90f6c5c36b79ad68cc133b2b59acec9fe47752f6addeb69ad62b3a48005deada2b574de43c94ddc3c84ddab5647e823d47e6b4828fc3ba337c3b628dc22c179c5d9120837e0df4337 else (if page < 2 then 0x853a14981de0766831a0daf76bd2ae92b63ad56bd1ae8dd0261c1cf77712bd0ae8ab615d7d7627355dac549552170f5522af4d33e6cdebbeae82b5fad01cdf71acf8c3e25c293e28fa13e2dc2c39a8e5b39a1cf16e22ba631acc7c6cb1b7dae7dc1116dc5f217c5c2f706c48f6af848e else 0xa0ca64fa2f291da0ba8ae60a981996a56d89c9a4278fd640c906272187ba7b287b27b087ae15f9c7e0c183020bf9c5a0bc8f3e3618d823908e3e3418ea23a78d2a38292ce59b92be1d6966a1d4874e15285564b6852a25b850614084fe2e88b8e2e28962260896a25986a61a8869e147)) else (if page < 5 then (if page < 4 then 0x9ffe811a93e808a036a4dabbe7939e7aa1d9e6ea1b9b226c999d6616a85ea8f910243c90fa2db6f71bd87171c5b715a27589d29dd89ca9d987dea2487d2a21a88216585929d7858a9ce831e9f483129eda7b1ad06b65ad86b5a6816a29a966a1da886a6da89994265aa2be657a096663 else 0x7991e447901e27788de0f7779dcd7715db976b5d9575a5d1e741dcfb73a5cd672ddc7f6e61b3b65b568959c5545517138d4d392173ea0e6e33f0c8129709d122885f512503d60d1c1b4a6daac6a6f2ac7abf69bdab22affac0698ca63e946a31e8c8aa56a97ab9aae9a9ca841a122a66) else (if page < 6 then 0x66c17d058015505e0156b06ec18b029e167505af75fcd6b75a4d4af52b94995259493523948d51cd3cf4f053b94e812a04a7d29d4a492753b6ced73b58ed43b00eb73ad8ea53a6cda23650d8a3610d6f3598d5a3564d4d350cd3c2c54b002bd0ae62b6893323f48f3678e9c86aa9e68 else 0x91ee88a9bb21d887021bd86be1aa824207d81ee0227ff9fd87f320807f35fbe5a1de13784938a46b1aca6b25ac8770dd8833e8cf873cca59250493924e1cd424dc13a6340e5151018355f20c604ca89c427297d327249c85a15684066919d442017c26e492623b08dd23703be08c41fa))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x278aa099188e9d4255090ac0e7bb9efea2b9ef6a29abc2aeea7ee729ab96728a7e6ae39be29e8a79e9e6ab92ad8ab52a28aaaaa25930ea9492029e4a78e9e2aa46a7ea9e9fb4982a7ef97ce966982691497f67e9a44e5599e1a5429562785a29654ea292461920e6fb91e66f7a3fa891 else 0x9b550aba1ba77a3c7a630860c8bf004d0f700440240060016268d6f9530d3fb4abd82d7569c8e702cdb72d1dda37609d817295ca46de9dbd01c1b1c78dde3da645bf4798de59b046c09b022c05b012c03b00ac01b002bffaff5e5700fc18b81ae401157e93e32ca2c7a932a1a4010fd2) else (if page < 10 then 0xa1cea68a1aa13683ea0dd87f20ca83466ac9ac286ba1be86d8a461099cd67c988d5e9a864203d70b8da334fac158f7db1001711725de650202e1897154de6c9a9925ba161b92b03a47e2d20b3f750e14d932e76c8b490af00e5e7f07223ca88bdead7fc685141858b775c6c0b70e1529 else 0x38bcf7fa8e21389a5228981b840c2c618c362e9b6b15b804c424d09d455517410f42e80b90447643c501148056816002aa25e228d907a01980b694283de453883681498be4a3a99c2b0884a4cca65695f98ba4c586665b2893dcfc963eab9a61a96393460ef96e2a2d96ea29583322c3)) else (if page < 13 then (if page < 12 then 0x60bd6fb5315b1e723d23f749495c9809c85a520411a07e03f4ad67ac5b283c047351bd747c41425d51522d5a854a77e803a1c68fb8fde3917fe1a555ee5e8d90421c4837a9238ff01db35a290297be056a286060818e7ab8649f8585fa90b7cfea78a4f4ffd2d50c1225a894a064a7e3 else 0x54a01a48e69c210b3d8688ca5d6f9f00311b03d14d25198bd4831d5863d9c2403922149c2e65e6c01b0175358c2250c2e323ad8f7b04c2a2101ea5f75ba865252c90870ec09b72022514530945b0599007219c25a16c53d708204303add987248e1151bdd837031b7c4ff52b17035cef) else (if page < 14 then 0x41a9fde65391b9486419e8e659048ade6ce9d8a0270431d740b40c483f8c0942e58952071c2ad280507708ddd20457c3af30c05191102375845e3de879e1e1996e8c44d512c80bd4195727de562ab0b349c0cdb23458a89530149b84116b9022857d15543c663eca431454528152c2e9 else 0x763de1a16a261989409130a1d6503ed1cc4241903b08e92cc3e1c51e594a0d2839e85362a44ecaa20fd970669fca1591de72f0a02765aae025801b7652e92202ba041653506ea15565585d5024705dcba17d02b9935538e90b4b9554745a254d1d9106e6a863e2222e38380bf8a2c44f)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x88d0d9a15751864630e568aad0038aec2bd9261a90908a86ca4b109406c212a7d013632dae95c3eca8ceab799fd1028120025951f51ed48b7eb8f8154805702410903518c55214a908542723b6a368ff0a32ddf9650994036ccef72d25c847528f0c36e451b43f10fd39bde79636dbb5 else (if page < 17 then 0x843222783a9e868d663c18a09aa13cec2ba7c8a7f894c9e9e7a00d1c880df2160ac06384ee3d27c7d2ad751125c3c1628a8e88b1e4ea27d1735e04e84e9ee6a2d5ee8236dee779ba48d86f18f3030190563d14a56099796484857213b8e60a26216915e5fbaa9e51b32705d216365651 else 0x97d824522f05624175fb70424598301d4eb10752bd3cd8510425d2d331898f57a41e881430baa15957187c2c2b60b6cbf84588982a5f297b2d2ce3225e69749070b7e0ecd1767b3950259fd6d2a8e5c1f51212c6970e61a8ca8b9e8f5da8f78ee34874ed8f98b1457e68421748351303)) else (if page < 20 then (if page < 19 then 0x3179809a3423f8685a7014d70c1a921cf605575f6c64fc0e1420e9267a7d6708eee0816a362ae8a6a1e60abe25d2959cc22f362418398014908e952a53e4257029cb87e88c137025f2469dde393f3905059b5ebd31c611d9e5e23b7b496548a642b58e118de7a52c0c74a22baab4df68 else 0x7b1299f5e528126f2c18c367200e9a72a36a95692a3eb56cf02e961e7c35f718f09f7ba8e9fac7e5e84f909a8607d5e39d7eb5f957b6df307e2e1e87b79ed99a6a6a1646a413904a41100d28897ebdf7095728449c39faa7d76a569306718a989e11ab46a5799e2671a9cead0b066393) else (if page < 21 then 0xa37e85da6941b26f959184d7da6246067139eb5ebf7d998dc5a0d71490a65b6596d899593a0eb699d9eb53b5fe76f31a6b8b6164f59581deaff0bb4afee171962de9354642b81041a0981fdfe48135e717b29eba550c5767ae1bfb038812f8d600937fb1f057cea2867f69f107640cc6 else 0x3ce984168d8c028ad51a46398533791580b8ce922a5b725f8300553748ad7b13e18310027258a7cb5f372416633752d098386a7c170b63c4701c1b68ef15f27651f7a14fe32c6368f8f25f835c3289c0358269e133ec43b1015bb79ace7f090aa42b6979a5f6935a59a505a566981a58))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x4bb9f196e7c2fd7b91bac5f3117b5e4e5b77b2e9fe65a27c281022106b19941a46592640a9c3a303df327a86951868a1c9981c8f572f9ac70681e1969b5d2604d5d495f8169f72e5a71a04e3b0753e3ae7fb9d0f7471bbe900c43c635c5a79cd93127ba5ee16d5cc046d618a3541aa50 else 0x39b410239b1fbd979da25a7328c6a84a83402f019715440920305f2f7c38246592dac59b4954f4fdaa48042d55a7558126755e7447a45f9463625aa10fdeb57d260863faa38d33d1b2362901343fb1b9c026993d2d1819625688ea6fb4db6255cdb47baa0187fc1930a440ff12d3e5ab) else (if page < 25 then 0x8d4a05c554df077c1858615d5fdc049601e61520e38d5d55550017ca946233e7c6e3368e304651198a27332555c562e38745ba41d411a4995bbda3c61da92006467e20b621678e250aa7aca2538fbcd958d98bb06bfc1b57c21eb3637dd3f0008ffe41997d1a84e0e4a85a84a8cede28 else 0x3e14b8804b01832e94ba40608c1d2e980f13258fcc311666114c8083239c4ea0eb453a93200991458f8e22e08b90d3ce4a8f963e618343ac90143a78fa581c0eed11e01b406a08d4fdb0178087255035b25bc8a98f9c0ea2eb00662ead11f2d709d3a2c005b019c357430a36b67d18ff)) else (if page < 28 then (if page < 27 then 0x69a56572e3564763ad1e6353956d420a3bd8ee4307557e3378e0201b0439f1d06045593f4e38b04da8a31569b9d3f990483dcd56b8ee955932543065599f1a82668c3559cfd1406d95165219526bedf28653d9507a2c8c1315df79144dfa448e4c832e3d57730780f403dc8af2f80bca else 0x4b59420549911c23a0f20161e414560d0281758f2125c5f03048551e4b6cb9901a237b7e4c0ee8da00fd3c5181390381278df0b6637196118df8f903c91a797e85a76a2c5a7d2a08b628d31a7527bd77f5dfa58601dc439045842550790a97e9854281c4dbc22dcf8d5b1052d3790dc7) else (if page < 29 then 0x4e155704540867c0992f7fbce577cc5a0868b23a08df63380410e0098b193869a9f167b05f17751e3ad64e68a72eec1d67b9572b8b8162b69ea7782dc96482e1902769ec5078fc90728a38bb18f763b804a41332e1c0fc8d2c1082e08e43044c456026010122b9f2603c1f273912415 else 0x2c1c0791a653d1853569998ee35d98ef3c61a21422180235dd78a45740fb04c0d6b555958a8e0cf2b68f978963c8111152a3813d663448e60f6a3c8853c3dc96c385084f47c823e47c49f2c0378122)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x7851f82afb12a7633ebec25fabec41bdee5afb2becafb2becafb2becafb012bafb2becafb0129645d912047c12cafb0e8a1454d5735ece2a25fd4dd630947e70885a242181c34a64fdeafb000115a18bc8c38125091e25d453d559630e382146175e631555767fd8c67b658c40edd8c7 else (if page < 2 then 0xafb1674afb2bec0746becafb2705afb175cafb0b5bafb03556924f3bafb1f68784dfc5691a11c7ada1174086becafb2bec7de22b779a638aafb2bec8e0d022afb0f106942bec54fda52afb2becafb2bec3888000645986f3a2c0ff78e2bec6466bec3559088376925054bebecafb0b82 else 0xafb2bec8dbda07afb2becafb2becafb010d6332becafb2bec97b901e8e698ceafb18cdafb2bec632abec56a2bec8d9abec7c0ebec5d7ebec8dd2becafb1a42afb2bec7cbebec01bd41261ba34643008a7166856aafb2bec5bea9ae5544e231482301afb2becafb2becafb059d041ebec)) else (if page < 5 then (if page < 4 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec3556becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec) else (if page < 6 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec352abecafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec7c02becafb2becafb2becafb2bec) else (if page < 10 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb003eafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec)) else (if page < 13 then (if page < 12 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec) else (if page < 14 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb0535afb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0xafb2bec578abecafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else (if page < 17 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec)) else (if page < 20 then (if page < 19 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec7b7ebecafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec) else (if page < 21 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec))) else (if page < 26 then (if page < 24 then (if page < 23 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb175dafb2becafb2becafb2becafb2becafb2becafb2becafb2bec) else (if page < 25 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec)) else (if page < 28 then (if page < 27 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec) else (if page < 29 then 0xafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec else 0x2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2becafb2bec)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x5d028813408ba40a2049022e2819408a005c502a811400b8a06502a8117140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da084668008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c008304102041018ff02080fc05f0407e03700fc101f80ec03f0407e03b01bcec25b3b08fce817407a01f00f007603200d7b01d80ac0373708fcdc2333605b00f8070037019009802d3605b01d807c03801b80c804d0406202f014cbc25b2f094cbc23f2f08cef01780ac04f780ac04e00f9684a65a11fd603b01680afb01680ac017ac05e02d015de02d015802fb01780b40572908fe701780a404f780a404e007dc05e029013c7c23b7c03e01b00bdb00f806c017d807c03a01bf807403600bdc03e01900bfc032017003ef02780bc01f3c05e01f007cd016807401b3403a00d005da01d006802e480a4032009,0xadf0ab10a830a540a2509f609c709980969093a0924090e08f808e208cc08b608a0088a082607c2075e072f070106d306a506770661064b05e705b905a3058d052904c504970481046b0455043f041103e403ce03b8038a035d032f030202d502bf029102640237022101f301c50198016c013f011300e500b70089005b002e0000) else (if page < 2 then (0x1920a9048822724132091044e48244112087a9048822410f020790308106040fa061020dfc2fb7f0b0dfc2837f08fdfc23b7d0b0df4283f40f606d02eff03d816c077fc0f606b02dff03e81ec0d7790b0de42837908ff903b819c06ffc0f207701bff03c81dc0affc0f2077033ff037813c05fbc0ce04f017ff037819c09fbc0d604f017db42d3e40d2049014f9034819c093610a7d842836108fd842330206102e8167081740b2051fe05f027807ef815c09e01ffe05f02b813ef816c09e01ffe06102f807f0817c09e01ffe06102f813fe81840ba01dc205d0268077081740b601dfa06102e816f081740b604dac8517c8164092019f206102c8067081640ae049c205102781369e141c205f028813e9c0ce03701780a004f025003b3c0de04f007e7817c09e00fcf037817c09f9e06f028813ee813408a00dda05d02681168813408a00d,0xa2909fa09cb099c096d093e090f08f908e308cd08b708a1088b08750847081907eb07bd07a70791077b074d071f06f106c3069506670639060b05f505c705990583056d05570541051204e404b60488045a042c03fe03d003a203740346031802ea02bc02a60278024a021c01ee01d801aa0146011700e800b9008a005c002e0000) else (0x1fe0c105f82bf0417e0af04fff830417e0b7ff06082fc177820bf05d82bf0417e0bb05bfd02f81780bb05902a8075f40bc05d82c815409a01d7d82fc17609bf605c02dc1640a604b00dbdc17e0b7053f88304162091f105882a4123e20b10568247c41620af048f782fc15e0a7bb05782ac117d60bb05682aeec15a0ab045f582bc15a0abaf05682ac117d20a90538226fc16e0af053f382dc14e087e7057829c10f6e0af053821f9c15e0a9053d782a414e087e10608284123c20a104c824704142099048f0828413a091c105082741234209d04c82478414209f048e0828413e091a104f82641234209f04e8246fc14209f04bdf828413e09ba104f826c12f7609f04d822f6c17609d04ddd827413608b9f04e826c117b209904a822764132097044eb82dc13e097b10508244113620a104882374412208d044d8824411a089a104882341139e0af048823f3c13e091047d7827c12208fa104e824411b9a0ad04882373413a091046d6827412208dcd04882341175a091046822e7412208d045d08264122089,0xc350c060bd70ba80b790b4a0b1b0ac50a6f0a4009ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 5 then (if page < 4 then (0x3c41da0cd056fe83c41da0adfd07883b419be20ed07282b7c41da0eb056f883b41d60cdfd07883b41d7e20e906482a7e41e20e9054fc83c41d20c9f1074839c153e20e90738326020e106c8286020e106e8287fc1be0cf04ffe837419a09df90708364193f20e106c835fc41c20d1048f8834419a091f1068833c123dc0de068033c1940c60477703781a00cf065023809ddc0de068033c18c08e02777833c19604fdf067832c09f9e0cb063813fb419a0c5046ee833418a08ded06e833418b9a0cb0628237b419a0cb062ed833c19608beb06d833c1979e0cd065822fac19e0cd065ed833c19a0cbe90648314113b20c90628227a41b20c9062e4831c18a089e9064831c18bae0cf063821f9c1ae0cf063e7832418e087e7067832418fae0cf064831f9418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00504041820a1020c041820b9020e082e4142041c105e82840830106082fc083820bf0508107fc17e0af04fff82fc16e09fff05f82ec16f7e0bb05b827efc1760b7057ff830417e09f,0xc620c330c040bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09fe09ce099f09700941091208e308b40885082f07d907830754072506f606c706980669063a060b05dc05ad057e054f052004f104c2049304640435040603d703a80379034a031b02ec02bd028e0237020701d701a801790149011a00eb00bc008d005e002f0000) else (0xff03ffd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051cd026e48126fc07f66033b1018d780beb405b5602ba9014d3809e7c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c28016020f10708306020f90788386020fd0788306020fd0788386020fd07c83c6020ff0788306020ff0788386020ff07c83c6020ff07e83c7fc1f60ef05fc041fe0fb05fff83f41f60bbf7073835c16ff20f706b82dfe41ee0e706bff83e41ee0d7ff07c83dc1cf0107883b41d30107883bc1a3e20ef06782bffc1e20ef057ff83c41de0cf,0x7880773075e07490734071f070a06f506e006cb06b606a1068c06770662064d06380623060e05f905e405cf05ba05a50590057b05660551053c0527051204fd04e804d304be04a90494047f046a04550440042b041603e603b603860356032602f602c6029602660237020701d801a9017a014b011c00ed00bd008d005e002f0000)) else (if page < 6 then (0x11404a0058a015002c500680162802400b3002d8017b51d5fa01cb7611abff81f807e03e01cff81f80e003f01f00c1f00cc06401e0098048fc07002e80f806001d7e038016c07c03000dbf01740b603e00e806dfc0e005701f80c002efc07002b80f80600177e033015c07c02600bb801980ae030013005df80c805701f009002ece06402b809c04801766032015c04c02400bb201740ae02400e805d9c0c8056013809002cf805d02b00f003a0167e02d815807c01b00b3f015c0ac03e00b8059fc0e005401f80c0028fc07002a00f80600147c038015007803000a3f01980a803e0130051fc0ba05401f8074028fe06402780fc04800f70032013c060024007b3819009e027012003d980c804f013009001ec805d027809003a00f6602d813c04c01b007b2016c09e02400d803d980ae04f013005c01efc05602780f802c00f7f038013807e0300073f819809c03f0130039f80c804e01f009001ccc064027009804800e6402e813804801d0073f016c09c03e00d8039fc0ae04e01f805c01cfc05702700f802e00e7f02b013807e01600732015809c02400b0039f80a804e01f005001ccc064026009804800c7e02e813007c01d0063e016c09803c00d8031f00ae04c01e005c018f805602600f002c00c660320098048009f002780c001e009fe02700f801c009e7831418204f02281078a0c4e2811202081,0xfd10fb00f8f0f6e0f4d0f3b0f2a0f120efa0ee20ea60e5d0e140dcb0d820d390cf00ca70c5e0c150bcc0b830b3a0af10aa80a5f0a1609cd0984093b08f208a90860081707ce0785073c06f306aa0661061805cf0586053d04f404ab0462041903d00387033e02f502ac0263021a01d10188013f010300c7008b0042002c00160000) else (0xb304add82dc1675a0a9052d5826c1175608f045cd823c1179608d045cd82341174e08f043e3822410f4e089043e2829410b8a095042e2823410b8a089042c5821e2c10b0e085e6033ee073ea073da06b015e50228097a819408bb40ca045d2065022f3035eb032fb02d806ee816c037ec0ba05bb205700bf3009db009d7009f302bd5009d100c8054026012008a004fa04101ec101e8076080f405b0407a03bf204101cc101c8066080e405328057d00af501cf2015cc02be80cf9019da025002da029012d6023e805400bd00c80573009ec0277009d40272c03600b9c02e0079c012007,0x720070b06e906c706a506830661063f061d05fb05d905b7059505730551052f051a050504f004dc04c804b40493047204510430040f03fb03e703c603a503840363034f033b0327031302ff02a80287026602450224020301e201c101ae019b018701740161014e013b011b00fb00e800c900aa0097008500730061004000200000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x11e02780f804001f00d005b8a0cd064fa03041760b705202538a0ac04f021405801eb002000c205e02e01400416003081780b80580280083f41f20f5eb06582afec1d60abfb075832fb41d60abed075832fec1da0ebef07683afdc1ce0c7ef073829fdc1de0e7e9073829fa41ce0c7f7074839f9418a0a5f50728317b41ca0c5e90728317ac1cfd60e5e7072fd836c197f60dd06dee836c197be0d704bfb837c1afaa0c504afa835418bba0d5062ec835418bb60d7db06aeb8357901a80cc0640314109fa0bd04efe82f415b7a0ad04efe830417b820bd04efe82f41777a0bb04ede82ec15b820bd05dfc82e4133f20b9054dc82a4133820b904ce082e4153f20b905bdc82dc133820b905bfa02f01700b20520253d412bea0a5a504ade8296f4173ea0b3,0x92108ca08a7085e081407bd076607440722070006de06bc069a067806560634061205f005ce05ac058a056805460524050204ed04d804c304a1047f045d043b041903f703d503b30391037c03670352030902e702c502a30281025f023d021b01f901d701b501930171014f012d010b00e900c7007e00690054003f002a00150000) else (0x39c18e0b805802a4149c00d006002c013c09c0488238118020f907883b81d80d00587883b01ce0d006782c015340060020008203c01b808003fc00df06d035819c09eda05d027813608ae406a03301900b405602a0088025c80d4066032008802400a0030012d207203501980c8022e405a02b0150044012005001800969011004801400600245c04401200500180090d01100480140060025040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eb811bb41c0060db46af06b03500ac054d60687067013ad415fc13801cb5057f04c0063961c5c1cc066e5870307201938b1bb41c8064db46b106a01536c1abc1a8054d606870660133ab1cb41d406aaa808a0420028009a20cba0c802476907e03e00f8078ed60f803c71419c0c0e2830009ddac1fc07eed60fc03e70236deb0344eae343e8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bff6907f03f00fc07caa808604200180091c02280f004001d00d0017981ac0c8063821bc419e0be05782a81232e03700f805e0230074001fa0fa07c83701773a03d00f807803b015006bb817c0b0057829811dc507283378a0e5064d0018008002080f8060020a0030010004101e00e005e020,0xe820e390dbc0d730d1d0cb90c700c340bc50b560b0c0a9d0a530a0909bf09680936090408d208a0086e083c07f007be078c075a072806f606c406920660062e05fc05bd058b054c0527050404e104bc0497047f0467044f0437041f040703ef03d703bf03a7038f0350031102ba027e023501eb01a1014a010100de00bb00640000)) else (if page < 10 then (0x4001e20ee07603a01610007883b81d80e80687883b81d80e806802c3a01b00d00648318111b00b8050026412c088d0058028012208e0446802c01400910470232c01400910470230111a00b00500244118088e106f03701b00d00504001c20de06c03401410007883b01d00d00584001e20ee07603401610007883b81d00d00585f028013e09a04b023ae01600a90530290111f00e907303901900a8fc07683a81c80cc0567602f01600ad05202333015809c0468228109d40ba05602ac115c506482175883540c205f027f141c00d504e0180039c506a82a013802800e740381f8833c17c0af0530246d007803801a40cc06402472035019006e029013804801400496013407803001680a8049c505b80de000c105f02c013a099aa802f00f803c009c505d80ef0008203e01e00e006002f015009804000ec805402601120860427f83c41c20de06e0334141c5066032015c0a801700a2000f1077039418a0b0e2819409bc08d63c80cc064031412b698130018e283e01980c804c01e0031c507e03801980c803e0183901a80cc06282a41220898003e01c20dc06a03401900a004c7883b416e0af054f702f81600af055023b801bc0c005f027c13809a04c025804155001400600268033014009c0488238114088042554042802800df20f107083781b80a0048de02c015a0aa05202333015809c0478234109a00c50580280122085f107603a01c20d006082c2c008003081780b80490228082f808003e81d00d805c01e75638181a80cc064dd86afeac70307201fc0de064027f4038b81bc09e02f,0x121b11d11187113e10f510ac1063101a0fd10f880f3f0ef50eab0e610e170dce0d850d3c0cf30caa0c610c250c020bc30b790b2f0b170ace0a770a0809b1098e0944090508e20858080f07b90762071806f506dd06a1067c062505ce0578050704cb0482040503d30363033102db02920249020001aa014600ef00b00098003f0000) else (0x25804d01d80bc05a02900ed800fa061027813408201f8003f41e20ee074033c19bf20e706c034019e0c90444001da0e106c033418a0a0d006483041520a0048823b3c1920a604b02381100878e01f40c202000e80500195803c01640ac0540240062f808003e81e80e806c01e5f010007d03d01d00b803cb601f00e006d03501900992e03700f806002f013003a1804c00e004001a00a00258010006102f01600a0020b002000c205e02e01600412803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240065f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260074b80dc03e01800bc05400e8c016007002000c80500111c02e00f004001d00d0053b419a0c5058028012208e8003c41d80cf05782477018a0bc04e826810b8a0bc05802b41540858003f41e80f107582eee014009d04c8258111b80bc0500274134094dc05e02741340940467f030017e0ba05b02bbf81800bf05d02d813dec0de06c035c18c0968003841bc0dc06c034230058010006402c008dc05e028013a0940467c03001720b60540262020fe07e03e01c00c08003f41e80ec06e02f3f81800bf05d02b813dc00c00508278138098ca055026811c08c045fe030017a0ba0560273b01b80d006683281197c04001f40f406c02e7d03781b80db065026a000ff07d03d81dc0de8003fc1f40f607702fa000fd07d03d01d80bce006c83581a80c804c5c028013209604a0223801ba0da06a0330139f80e006e83681a80ccfc07003741a80cc04e6f02f813e09a04b023b401600910470230111dc0b005782a814c08e,0x13ea1393133c12e5128f123811e2118c113510de108710300fd90f820f2b0ed40e7d0e260dcf0d780d210cca0c730c1c0bc50b6e0b170ac00a690a1209bc0972092908e00896084d080407bb0772072906e00696064c060305ba0570052604dd0494044b040203b9036f032602dc0292024801ff01b6016d012400db009200490000))) else (if page < 13 then (if page < 12 then (0x65c05d00eb1a02d806d8d015c02ed0c0c80246b106b03500ac054bf40ac05400b0051c581c80e003201830010005802080f006e01f00c8052000fd07a036c17609de046af02d01580a9fc0fd07d03e01e80e006e03001791c01e008003a01a00c8032000f1076034019e0b0057f1419a08596013407802f01680a8053960ae05602aef81700b205702a014e09604300da8203b01800b404001d005cb809e03e01800bc0540269401a00ca03801800a404df00e003c01a80cc0640304700b803c00f807403200c8e013407802000e80680292802480e006002901300923c04f02080dc03e01a00cc001e20e50678314161fe0f1070835419e0c58003c41dc0e806802b7c41dc0ec0740384161fa0f907b03c41d00b88003c41dc0c90548247b015e0ad0520274123e20e10628304122085fe07e03e01c0081020de010007903981a0071900a804c023c1120848003c41dc0cd0568246ec14009d04a0244117e20cd056824411c088ff07e83b81bc0c105df883941780ad05502462c05601b006002e006d505b027006c01c8003f41f40ec05cf8833415a0a904edb02781300970437f03e01ee0e605b5b02b81500a70437302d81500a70437502e815c0ac055f502e815c0ab0457202b01500a50425d027813809b0457f03ec1d40da05d6a02701300950427e03e01ea0e406a4001fe0fd07a03701778008003081780b805002080f80600208f017807c037010007c034019b002000c205e02781240400198c01a409204501c00800320148c012407002000c80580291c03e818408a02000e8017fc1fa0f107703401600ad,0x12571232120d11e811c31184114511061096104c100d0f9d0f460eef0ecc0e750e460dd60d7f0d280cd10c7b0c240bcd0b760b1f0ad50a8c0a4209f909b00966091d08d4088b084107f807ae0765071c06d3068a0640060405c7058b054f051304d7049b045f042303e703ab036f033302f702ad023001cc0168010400ad00560000) else (0x1cf8e2a06f02780be5806c02280f006002d002c001820be05c02c013a091d6206102f815009f18030815407002000c8023b51abc0f606603201580a803bdc05e0274134094048eb103501980c90007f03f01e20e806803381980b005702b2aa00a403200a004f57358eb1011eb1009df00fa07a03a01b00c203cc6c5d105702a006e027d620e00305f810007f033815c09e03ed5e0e003f817c0a804fe406402d01580a804c0240114024004db06682ec13a0940467c83b81ce0cf06482dc14df40de06e036c1940bb04feb032e8714098048d5c1c50260123811abc1d80d606a033c19a08c0305f010007d03981b00795500272801c00c00520230044600b003801000640277e04001fc0fa06e02d813c07dcf8ddb1801c00800320130044700c204d01e008003a0140067c83c41dc0ec074038419fda8d5e06a0330193e41e20ee074038419e0b08003081780b005001c008003201600a4d816c03e01c00dc04c013e806ed03f81bc0c804feac7032aa04b80dc06401f00c005e02d00700135783800c005a02b0153c41d60dc0678334119da8d5e023e046af009f6a381df810007f039813c07dac40b405602a70235781fc0be054027ff83e41e20ee06803241611e02d813c07c03b010007c01dc08d5e06102f815009fab838a085d6255406a015003e01d00d805c009ab838a065d620d702d01535885801a8080030815009e04d01000771b02d815c036017714072019344833809dab819804cbf00ac0165f805400a357033809db6c1b405a,0x1171113210db108410450fee0f880f3f0f0d0e820e430e2b0e130dfb0da40d580d330cdc0c900c140bcb0b750b1f0ae00aae0a3b09f109d9098f094508e108c9087f081b07c50786073006b3065c06100576052a04e104bc0497047f0435040303b7036102fd02b1028c021901f401c20142010300de00b90094006f004a00250000)) else (if page < 14 then (0x2c008003081780aa04501068031416009104702171a02d815c04101fca00ca04501c00c0052026c680b605702a004f2802280e00600290130016000c105f02e015e09d048f4035785f810007f03e81b80c805e02a00fb641ae0be050027c11dd00e605c02d81600ae0548293e41ca0c505c02d81600ae054e282e016c0b005702a410b55025c06e01f00bc05a02900f8013ab1c0c1cc0e4033019300100079034016008203e01e0080032008c004001840bc04f024810407802f00ce001f40c205e02801340820380180082aa04b80dc03e01780b405200e0026001d008203e01900c004801d00ccf024810406e01f00d0064029550250030014809803200a00360010407c03000e806402c0089b02d808203b01b809802d6003f81f40c204f02680825003701800a4048019003ff03800fc06a03301900c12802480dc06002f01480923804d01d808003a019005d040f205501e00c80480198f017808203700f806401d2c036010405e02d0120033f419a0a004e8268123f20f105802a4148088f106782ec15e0a6048f583341600ad052022eec1600ad0520274117f20d7067832416e09ff907a039c1b00c905bcb00fa06501800b40552803400dc05e02d014ca006e02f01680a40112c01800b405401d002d140f807803a81900a9cfc1fc0fc03f01f2e9027813001e00c55507002600c0018f907282c01520a6afe0fc04e01f003974813c09c00f0072e9027013001c00c55507e02b80f802eaaa0cc057013005df20e104e8264111c00b6042818006dac4aa811e06a01780a803e010007c03a00e0026002000dc04101f00f007003001780a801d80080037010407c030017809804000e9d04b00f403e01d80c005a024005df810007f03e81ac0bc04f01f58010007d030815c04001d00bc780ae04f01f008003e0190074780bc03e01d808003e01d0074b80dc03701800bc05201f0074a00f204901800a4048008,0x15ee1597154e150f14b81479142213cb133e12f51292122f11d91166111a109010130f960f230eb30e510deb0d880d310cda0c830c2d0bd60b7f0b280ad10a7a0a3109e8099f0956090d08c4087b083107e7079d0753070906ca068b064c061005d105920553051404d50499045d03c3033902bc024b01e70183011f00bb00570000) else (0x1c507e033019007c032eb1039e5c09702e815c0ac03700f806000e8003f41e80f10668277f41d80db068033c19a08c9d02e807c03c01d80a80277807c038010007c03201600a00380117e01580a802080c6c012c04001840bc04d02280f006002d01480837607140b40568f017807c02000f804e800c003c818408203e01e00825c06e01f00c005e02900f801e5807d03580bc05a029e046af02f815009e01f8f018409e03e010007c03400ec680ae0540104063e20d0060828012208c0446803341820b004e82441110007883b81d80c906282c2f808003e81940b804501e47807c02000f804c01dab838a0d5a0030008203e01e00dc060020d5c1c5030814409fac0cba1c50660322000f1072834018a0b09b02d80ec03e01d80e006e026d5c1c502acd816c07601f00dc04c016d6065d0e281975707141cb1802c012405202000c805358197438a005d505b02b808203fff07e83d01b80c105deb12aa053819c06e02f01500a004f0268038009ac0cba1c5042e362fc82d815c04101feb10b002000f206102a013c092020f107703941a00c505863405702b0082031ee074839c1600af05602381158008003f81d80dc05e02080f80780380106b032e87140c2051027eb032e87140abc5060014401f8005802080f806001d00c8023e01c00d906402632e02e815c0ac015fe83c41d00cd0608247c8124082030014809003a019d6206f034819009e02fd6212e03d81dc0dc06401f00c005e00ed6207f037819005fac038a085032eae0e2801758197438a0d5d6205f02a013c03f760b005682a814808cd6216004001840a804f024811404001daa804f017803c009b20c906282c01400910474b00d803c01800b405200c,0x1395134b133312c01276122011c9114d110e107610440ffa0f960f320ee80e9c0e380df90da30d4d0cf60c9f0c550c300bcc0b8d0b4e0b040aa00a7b0a2409f209cd09760944090808bf082507f307a7073406eb06ac064905bf05730541051104ae0472043303ea0388033c02bc027d024b022601f401b5016c00ec00ad00570000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x7883ac1780b00568290119c5067033019009c02700725c03e01800bc04600ec6c5d109402d815006801800bc049970c6812c05d02b815806c02080f00496003e81840bc05802080777816e0a004f826811d8008003f81d80dc05e02080f8060020ee06082c015e0aa04f823a3007902480dc04001f00c80238a0f605c02dc1640a604b7141f20f107603901a00cf05801078a0f107703941800b0048fe83c41dc0e806802c3fc1fa0f106e0334177ac42c00f804001840bc05a02800838a04d002f883941700b00548223901a80c5060827413409904b02132e04e817407301f00f00553c09204101d80dc03e01d00cc001fa0f407583701798006c02080ec05e02d0148082000ff07d03b81bc0b7d6065d0e283970017e06102a81063805c020808003a014006756381955025c06402780f805e02d0148013ab1c0caa812e037019008203e01780a401c004ed46af037819009e02fcb80bf04f80e805dc505f82ec16e07e026012005de20ee07603a01c80d40678314160084bf02000fe07a037013c08201feac703037819009e02feac7030a703380dc06402f014009e02b013803b0010004f02080f8078038010007c0278004f02080f8078038018008003e013cbc0c105f82dc07403601760010407c03c01c00c005e023010003b5884780ac05402780f804001f00e803b58197438a16004001840bc05802780832e87142c00e004001780aa020e283841aa09f048c001f20e506b83141714003c818408203e01e00c00410007f83e41e80d805beb108083040fc070c680b604f010407f8d015c09e02080feaa83f813807e00e55507002780c001eba009800c76a2d381680ac054aaa0fe07001f80c174013c01eba009c00e5d008f02780ae04f01f00880400190075d02d3808ae916a4045748b4e09e011007aec13e09b04302138a0fc066032013804101ef141fc0ce06603200fc04e,0x159b154514ee14a4143113b1135a13111294123e11da1183111210bb107210290fb60f930f4a0eda0e810e1f0dd50d720d280cf60cba0c630bd60b3c0af00ab10a4d09d0096c092008860809078c073306b6063605b60550051304c90465041b03dc039d035e031f02e002bb027c023d021801f30173014e012900ea00ae00570000) else (if page < 17 then (0x3c41700a90530290111aa0c505e028013a08cd006282c014009f0488223401980b0050027012e091044021358197438a0cf05802801320918003041780b805b82bc140091f106682c0140099048823b2f8714083ac425c06e032013c07c03001780b405201f8c018409204100e8064011e20ee06802f815e0a00488213f41f20f107703401920adf907883841bc0d00500267a018a0b705802a412208a04267833414009104602201097402000c105f02e016001e00e68033c18a0b00500244119dc0d005f02c015e0a00488213b818a0be05d82c015e0ad01d5d004c00dc04401700500132412208a044f402ec1700ad05482901239e0cd05802b414009104255507e02a00f8028aaa0fc07001f00c155415c0a801700a2aa83f013c07c00f6803241600ad050024411de20cd054828013e091aaa0c804c012003155415c0ac01700b3b819e0c505d82dc1600af056edb06d015eb412208d0436282a412208a044cf824411e0848003fc1c80d406782f816f9e0910478212bf15540255e09104782122810c084f606f035c19e0c904c825af014009d04a023c117ac42fc0d404001fc0fa06e032015009e03ed625d004f021009e00f0026b10bf02000fe07d03701900bc05401f6b10bf03901a808003f81e40c805402780fbe015c09c03c01840ba05602a00bbf41b60be05d82c813e03abc02000f206502c01140717804001e40ce058013cb80dc03e01780a805200ebc04901b80bc04001f00c805001d6004001840bc0580280076000ff07e83e01dc0eb06b02f816d780ba05802b815a0a4046022a5c06702780f806002f014803be41e20e906a033018a084d841c506a5fa2e882b0150025ba409e04e026003c015d5e0e003501980c8060fc05d027008203dc6c5d105702a0082031,0x145e141513cc1376130612a0123c11e611c1113410dd107a10240fce0f6b0f150eaf0e590df60d930d3a0d0b0cb50c5f0c200be10ba20b630b0d0ac40a850a4609e309be098f0953092408cd089e0879084a082807d2078906fc06a306230596052604d00479042f03d80369031202a1023e01da0184015f012000d40088004c0000) else (0x7e834019a0ca05682765c06e02780f806002f014801ec207f03e81e40e406e03201780a803e01c0088025ab838a0b605701b809803e01800bc05202400770235785801a808003e81840a804f0248114041fa0f907883b81d00d4068033c1900c50426b12aa047810805402780f806e02000f80131a02d81580a8024811407c03b01800bc01d8008003c815c08203e01e00dc040019f8078833415a0a904881e4082031017dd00f807603001680a804001d00d00330010004902080e006e03001780b405380080037018409e04101800bc04c01fdc05e01b80c005e029010007c03200ee0465d0e2858010007d03081780a0020d5c1c50a082000fa07901c00c005a029c004001840bc04f024810407c03c00cf030bf039010007f03e81900ae04f01f6d832818e0b1055027c1220890426c034019a0a004f82641220880425802b813c08203e00f807403200efa079024811408203e0180074033a007c03b01c00bc05a029013003afc08003f81e40b604f01d80df3c19a0cb06282801320910425b00f806e030014808c02c008c004001a008202d01480800115008003c812406002901000675704a016c04c01800bc052024fa079026810405a02000e8052000ff07e83b81c80de06a02fa000ff07c83b81c80de06a02fa7813408203700f80740340199601b009a03001680a403b1c03e818404001d00d0052000ff07e83901a80cf05f7f83f41e20cf06682bc1231c030813405a02000e80663c05e01d80bc03e019005cb00fa06b01800bc05a024de05d82dc14009f0470212fc07f03e818409e03b017d901a80cc06401d00d8067ec0b7057827c10e036ff07e83c41d00cf066eaf07f01840be054027df00fa079030813405b2802480dc05e02d014ea83141760a004f8276000fd07a03c419a09ddc056828013a094048c600c20490148074033fa0f105682a8148091fa06082ec16e0aa020f3f07f03e00fc078fd0668274132091d5e0e003981838185f81c808003f81f40cc06402f013c07de20be05782a814c08e9701fc09e03e01800bc05400eed20fc07c02040c2041ee07502c015e0ac0530238115e20cf0578244118088bc04a010007903380dc060029,0x18f318aa184617a11707166d15e3155614c9144c13cf135212d5125811dc115c10dc105f0fdf0f6f0eff0e900e210db20d4e0ceb0c880c250bc20b5c0afa0a960a3209d00979092208cb0875081e07c70770071a06c3066d062405db058f054504fb04b20468041f03d5038c0343030402c80296020901c0015c011000ad00640000))) else (if page < 20 then (if page < 19 then (0x10007d03c81b00d006102680f0070019be05e02ec1540a004e823011603afd07c83c41da0e807202de000f907883b81a00a9048f3f07f03b81c80d006682c010207e0380107c41ca0b805802a414d7e8ba212c05602a009a03c01800ab811abc2c008003f81840a004d01000676018209d04c825a6c0b603c815c07603801b807f1a050416c0ae05402100dc04f01f00e0061fe0d406782dc14009f04265e31b02e815c09e02080feaa04b80e406e032013c07c03701800bc05a01200265d0e285801f80f80728380130080028013c041fe0fd07a03b01820bbde06782f816e09f04d02281099701800ae05600c74019e0cd05802a4140091b0053828012208c043e082b4152041ff06a030414009f04d023b0417609f04e825811d960bc05802b414808bba011805e028013409804600e004001900b0022e016e0b005682a412208dba009e04c00dc02fc08cba1c502d015ac007d030813c09202000f80679418a0bc05802b4119e20cf058028013a0910447b03681980c8022009002800c0048003f41e20ee072032418a0b0048c001fa0fa07283141790007e83e81aa0c505e4001e20ee0738324160091d601c5072833809d97438a0e502af2033c17c0b705802bc1096003081780b8050024808003397438a0e5067013a000f107203141820be05e02e01600af0540244109c506682ec15e0ad0488107b584001dc0e406f035017c07e03c6001fc0ec061027810407c03001780835785801fc0c005f82000c2058028013c082020e2833413e091018f703901bc0d406783341900c5058028012208e04265d0e283581a806102c8130033d00b00548298111f20f607a03a01b00a9ec05802b415408cee07203041600af054827c11c084c6c5d105702b0082031be05d02ac14009f04e025811d74023009c04c00e004001600466827c13a091cbc0ba056010407b900a80538260112084ed4741357e5d0e283800d40660306082c015e0aa053027c11dc58d6065d0e283935019e0bb05b828013e084,0x16ed1670160015aa155314c6147d140a138a134e12ea125d120711ae1107106d10240fc10f820f2c0ee30eb40e5e0e150dcc0d320cdc0c9d0c5e0bfa0bb10b5b0aec0a7b0a3109e709900951091f08c9086508260781072a06b7063a05a0056304bf0459041d03d40398032802dc0279021301e401a5015c013700eb009500560000) else (0x1bc0d405f028013e0990470213f41f40f4078839818a0c1d6217806282000fe079035015408a038f1072834019c0c505802bbe01dc0e907203681a00cf066032015008e046813b8a0cc0640270038005e2833019009c02a8073e41b00c5050026410b0007c83841a80cf0648283f41f20f1072036c19e0cd8003fc1fa0f907703ac1ae0d4067fe83e41e20e4067833417740060010407c0300128083401820bb05b82c014009104380daaa013c03e00f0025f818207f03b01b80bc041018f141fc0f907203781ae0d0066830014009f04e0244109dc0d4068033c17c0a004f821358197438a0f105f02bc140091e406782ec1600af04f8213f41f20f107703a819e0cd8003e41e20d4067832418a0b00424001e20ee06a034018a0c10548213ec1e20ec07203841a00c10587f83e41e20cd0580247fc1f20f1072034019a0b0d406782f814009f04c8213e41c20d606a033c13a091fd07c83c41a80d006783141600848003c41dc0d406803141600a904277039017c0b705802bc11c084f1072033c17c0b70578244109c80b705782ac14e084e406782c015e0ad053022fb81c80be05d82c015e08e0427703901820be05782b411c0848003841b00d406783241410007c838419e0cd05075734385f819c08003f80fa000f907883b81a00ad048c001f20f106782b4123f20f1070833c15a091d5e07203501980c80220050018009740b6059c001e20e806a033c18a0b00427e03741a80cf06602f814009f0427f83f41f20ee07203781a80cd05f8267c41de0e4057f5639683d81dc0ea074039018c0a6e406f034019e0ca06302bc109a80cf05f028013e09d04270837c1a80cfdf06e835012fd40e405b82a414fe20ef072033fab81cbfc1e20ef0727f837c1a80cfff06f835013fbe0d4067827f681ac0d4ea0730393b41cff8419a0bc05802a413a091,0x152514c2146c13ec139612f212a8125e121511be116810f710a1104a0fda0f9b0f370e850e220dbc0d660d100c9f0c2e0bcb0b820b2c0ad60a800a10099f093c08d90890083a07d70774071d06d3067a062305d90590051d04fb0497042703aa037b030802a5024f022001f101b50186016e013f011000e100b20090006e00560000)) else (if page < 21 then (0x10007c83d01ae0c705c4001fa0f1072033c19a0b0e284001fa0f1070833819a0c1e283381980c802700178a0af048813b2e87142fc0e507002000fe07903700fb2e04e817409e04e00f80780320157a03b81c80c506082c015e0a104a02381080419601bc0d603c01800b40498e0b6054029f2c1740ac055fa03b81c80c506082f81780b805802bc12808e0427703781820b0057828013e084cb85f805782ac08203dcb80fa06082bc154037019eb10a081f40f206102080ec06fe20e1066032018a0c1048fe83c41ca0e006a033018a0c104e71409c031d6208003f81f40f206e03201840a804101f00f31b02b81580a802080c74018a0c1058027c122088f1072035019a0c506082c015c0ad04f02441080418003e01e20e406783301900c506082c015a09104201380837e018204101880bfe01c00d406403141820990488217b81bc0d006782c015a0a0048823809de20e406a03141820af05482441080418003fc1f80f807202f81740b605802bc11d7e8ba20ac05401040637441820ae02080c6e800ec05a02500e806c00dac4ba0555d6211c030816407601d00cf6a3579740aabb00c1050026412808d0457141fc0fc06d03041760b704d6402a01300970448213541820ba056027c13609802080bfc818408203e01e00c004001d00c80232f03541740b605702b015009801f00f00340180066a830413e0980300107041740b705802bc15808e045021f8a0c805e02e014009d04c824410b8a09d048823410da00c8060828013a098048823810c084de06a02f814009f04e8238109e20e406a03141820a004e824411c084cba1c507f03380de02fd6212e037019007c03001780b405200ef1072035018a0c1050026412208e0426b00e283381980c80275d009701c80dc06402780f806e03001780b4024004d626362aa04b816c0ac037019009e03e01800bc009c80d4068033c18a0b00500264123abc25c072037019007c03001780b405202200700133818a0b0057028013c091042fc03941c00d406403141820b605002741320910427883901a80d10628244109c80d406803141600a004e824411d8a0b0050024411c085e283581a80c1057828013e09d04882132e871410a065ed61c507f03f01f008003700ec06e01a,0x19b9196f191818b4186a183a17ba174716b01659162a15fb155714f414a8144f13e91393132313001266121a11c41120106110220fb20f350eb80e2d0de10da20d490d240ccb0c990c430bdf0b960b260aaa0a0309ba094a08d9089d082007bd074006f4067405f705ab0504045d03ed034602e3023f01e90179013000b200800000) else (0x5d0067030416c098027010407c02600fdf810007f035817809e03e01deed07f038019a09d04081071a02d815c0a804202000dc04f02080f006002000cdd00e283501820bb04f827411d7e01d00c1048822005a025ce01edd005b02600bc03e01c00dc06402f014808003e00eed61c507703501820bc05d82740fc07cbe05e02ec1640ad04e822c075a00c8062830415a0a804e82601237e8ba20c102080b00518d8bf20c105d829812c0368003841820bb05b82c013b40040010407c03c0180080033ac438a0f9037819005f7e018204101600a2f008003c81cc0b0038d5e0fe02f815009e01faa804500b802801355025c06e03380f806002f0168038009c507d02f81780bb059026a000f107603901a80c505802ac1220848003c41dc0ec072035018a0b004882138a14008f010407c03c01c008003e013fe070037c1aa09ee820fe07001f80c1c50b003f01f00cc064030412208003081780a0020d0e16007c033010006102f014004001d8003fc1f80f807883901bc0d606602f816c0b00567141aa09e030817c09ffe0f106082ec1700a0048d550e2835419c04ed601c5066032000b0006082f81780a9050024758997438a0d506702000fe07902780c32e87141980c8032f7039017c0bb05802bc13e084d6217e08f02000fe06e02c815009e04101f008003e00edc06082b413a094048e5e0e283fc1e80dc066032018209c02080f7811b0c1c005f027807f2f17e41740ae02f017009e02000f807402955025011801b80c005202601000640159701740a804001e808203e01e00c806002000d7141fe0fd078833c19804ec6c5d109402d815c0ac05401a00610007883b81ca0d0062dd004f02700b601bba009c04c02000b804101f00c004000c8002e010407c038018008003a01400671410204efd07c83841bc0d00504001e20ee07203401920c506082b6000fd07883b81c80c90628304123fa0f107083781980c506082479f83f81f80f80408107b583f01f0081020eed0e283f01f00e00660320102041dda0fe07e03801020418003f41f20f107482ef7683f81f00e00408107b583f81f0081020eb107c0380102041,0x187b17fb1797173e1697163115d815c3151c149c143913c9137d132412cd1269121d11de119411481109108910320fb40f360eb80e7c0e3d0d980d180c730c290bd30b940b550afe0a7e0a3f09dc092808df08520806077906f9065f06080595054b050c048c040f03ec03a3033202c1025e021201d30160011400ca007e003f0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0xaa813609704a016c06e02280f807003701800bc053bc0d406082dc13e0910426860e283380aa04e94019408a03801800a4011e20e406082f816e0af04702132e871419c0650275fa0540260082039d621c5096019809a03b01800b40497804001e40d005502280e38a0ff07e83941c00d40608273fc1a80c104f827411c084d5c1c506603230415e08501ff883b81d40e807203401980b00567141aa085fc07003501980c105e028013a09404665d066032018a055022e5e05d02d813c04101fc001fe0ee07203781a80be05de081fc08203fe283000fa06102f013408203e01c00835881fc0de064027de023008003c81d80920450100067c41dc0e406f034019e0be0578244109fa0f1072035019e0cd062827411808b0424001fa0f4073037018a0bcfd078834019e0cd04e8230117b80ab050027412808bfd07083501a00c105e02763805c01e008003a013d6065d0e281c80d406602d015b5881f40c205d02b01178a16809401e00e006601c00c0052005eac6af039ff83b81a80c105f02bc14009f04201078a0e006603200ca060cb80e005d02d815c0a804f02600dc06002780f80700300027141fc0e006603200fc060e284041e20ef07503041760b7057823808203ad601c508083c41ca0c104f818408203f01b6b00e283940ab8d41e20e5060827c12208d020c001fc0f107283141600aeff078833418209f048ff83c418209f0488183fc1e20d4064830413e091e283c41c80de066032018209f04882178a0fe07883901980c8060827c12208502f6af0e283f81c00cc06402780bfc507e03c41d20de0678330190091042013b501980c806283041740ae05682472e02e815c0ac04f027007c0300100032fd02b013804101ee5c05d02b815809e04e01b807c03c01900c001df00ef07483901900a8a082000f20510248114060029c105e027413208f0427c03c41dc0e9072032017c0b00578238109fe0ce060826009c04cbf00a804001e40920300100067381980c102701335885f02f008003f81f40f206102a0104079ac42fc0d404001fc0f206402f015007c02ffe070037c1aa0ce,0x18201779172316e4168d162a15eb15ac153914e2147e142813f613c71357133412b7126b121f11bb118c110e10cf105e0fe10f570f000e9d0e540dfe0db40d4e0d020c840c5f0be20b980ad70a8009e8095b092908c3086c082307da07840706067b0615058a051a049a045b03c10378031402cb024101f80192015600c9003c0000) else (0x1c08db26b034384001fe0fd07881840ba01dd606870e283f41f20f1072035010808103201840a805002080ec03e01d00270236c9ac0d0e1c508003f41f20f107201840ba01d8003fc1fa0f907883901b00d406282135707142000e106f034014009d8103f8106000f906c035c1920c7062c001fa0f906c035c16f0007c839c1ae0c98003c41d80d0062830415f7e0aa80f106002c412206c02080f805a02000780135807142000f107603401800ae056010407c020002dd008f027813005702780f804402000776a3579970aa80c005702b00dc06402080f807002000700131b155015c09e027803c0090007e83c41c80e106a034018a0c105682441090007e83c41b20cc06483141820a004e02441092e03f813c07c03001780a400fac038a10007c83c419e09102080c7f01980c806281f00aa045f1075039016e0b00548292e803841a00c0058024411c08c02080f806e030bf455507c02b00f002ce284001fa0f9078838419babc25c072037019009e03e01800bc05a029011007c009740aaa1c5070830015c0ac054028412204f02080f8070030d5e5d02aa83800c1970afc13a09702e815c0ac037013c07c03c0148013b51740aaa0e00307883b81ce0d006602c01580a9c8054029c1420910448213fc1e20ee07083501a00c505802a4109c5066032017409c02080f7741ac0c504de002000d804101f00e006002f0168090019a00b004e826412208e04272035019e0ca06483181800af050827813809804267832416e0a604c823810fe40c205e027812408203e01e00c0041c80d406783141600a004e8247811abc2f807f03e81e40c205602a00f0037c502701275885f02f00fc07002000fe07902a0104079fc0e407003501820ae04f02000fc06002f01040780380180013c81840bc050024810407c03c01800838019c09e03f817c0a804eed46af2aa04b80dc06401f00c005e02d00700131b02d815c09e02080ffb51abcba455504c00620008a04101d80e005e02d010001758997438a11806a01840b405402600e004001f00c80523004901c0080032013e2827c09dac4ba455504e0072aa050407c03b01c00c005e02d0100074032014ba00de06a030417c09f04702100398209d04c823c1098a0c10500274134085cf06282c0140091042e5e0e283f81740ae042810407ffc0fc07d83bc1754007c02d8150080030810407c03c0180082380ec068033419404101e008003a01a00cf5033019609b,0x1be91b5c1a6719c0194218dc18ba1863181917dc178516de163715b714f6149d1405136d13091296124011ea1150110410ad0ff90f380ef90e520e130db00d5a0cdd0c860c570bcd0b770ad30a7d0a01099e091108ee08610796071a06c4062a05de05920522046e0424040103c2032802b50279023001e70181014500ba002f0000)) else (if page < 25 then (0x1e20cf06282a4140099048eb032e87141c20cf064028013a0990436b106002000fe07d03701900bc05402080f807803801878833c15e09d04c8244109f20ee07203501a00cf064031414009d04c82441098d0ba014106802d815c0a8050027412208e04200f8070030016803b1a15f82820d005b02b81500a004e824411c08401f00e006002f01680a401de20cf062828012208e042d5409b02d813e09904b821008203b01b80a4009b80c505e028013a085d6214104001fc0fa05e027811408203bee07203781a00cf066832018e0c505d02a814009f04e0244111c507883501a00c00578280132091d5c65c0e2850425c0fe07883801a80cf05702b014009f04882100c004f01f00f0070030e284b81fc0f807002040c004f02080f806002f016df8078834013e09104701040730007c835c18e0a004f82678a0ff07e03c41d60e407003581a80d006782b81580a004f8270132091f1072035019e0c50548280122084d4068033c1980c9063831414009f04e0260123e20d4067831415e0a004e82472f18d8ba212c05d02b81580a800665c09602e815c0ac05400331b174438a13605d02d815c0a8020805b2f18d8ba213a05d02d815c0ac01f00f0035d58e066340a082d815c0a8042019009e03e01c00c32e04b81740b605702b015004f01f00c3c419e0a905002741238008003b819c08203e01e00c0052024f107603a019e0af048eb10bf05801a808003f81e40c8061027811407c020e283d81820b7059029812dec0c105d82dc14c036e7e0fe07c03c41d00d005802b4102041e0617c07e02000f207203601980c803b8083f81f40f807a03c41c00dc06002ee3806102d80ec04001d002c001fe0f107403401600adc680b605702a00dc04f01f00e006002400f80238a0cf0668280132091046022b3c18a0b0056828013a091f107703901c00d0066032418a0c005b02c015e0a804f02701320910420083ac1980af055827011a084f107703a81c80d006603241600af048823811b820b705782a412355419809c02600739418a0b00548264123ac4180080030814009e04101f00e003a019aaa0cc064013009197438a0cc06400178a0d105e02e01640b004e8264122084ee05982c015e09e04e826412208e0427141f80cc06402b008203de820f807001e00c12004401800900400140090030013811abc18008003f81b80c205e028010407c0300106af0b003f810006102e014009e04501063605b02a00820398003fc1f20e806b8327c41a00ad0500274122088e106d0364193fa0f1070834019a0bb0587141f20e1067830017e0ae050027c130091e7e100078833c18a0ad04881f80f8078,0x1e311ddb1d5b1ca71c511bad1ad219dd198718ed18a41824175916e815cc152714c1146a13841314127d121a11a7114e10ce10410f9a0f1a0ed10e540e0b0d640d0d0cc40c440bc40b460aef0a9809fe099a0944085207fc0765072906ea06a1061405d505960518049b04440405039602ef026f023001e601900161010b00800000) else (0x6af070017c0a804f00ff0235785040c205e028013408a03b0100074033d00dda55409701b80c804f01f00ec06002f002470180081030811408203e0180074032005d5c57e0e283000dc04f02080f807803b01800bc03a019d5e5d00e28380180078037018009e04101f00f00760300178074033c506001e00e406002080f807803b0180074032005e046b032e87142c0080030814009e02000cf022e8071418008003701840b404f02080f80780300178074033550180080037013c08203e01800bc03a0190024780c204f01f00bc04001f00d65c0a082e813c09c037013c08a03e01e00c005e020e0465c0e2830017409e040018408203e01800bc0330007f83901a80cf05d827f81174038a0c004e0260100061027810407c03a01800bc03c00eaa80c004001b808203e01800bc03a019007001357071423811801e00e004001d00c804ee8071418009c04c02000e406e02080f8074030017807802400e8e00f005602000e80640178d8bf21c508f03901820be05e02ec15205e01f00d804001f0077141ca0bc05c02c8138098e8055409703901c0064030013c07c03001780b401c004cba5d00e2847813805e01f008003e01900765d0e283800be04f00feaf2e8071426c11e08c038016c0ae04f026009e04101f00b803e012d5e5d00e284d823c11807002d815c09e04c013c08203e01b807c025abcaa81c508f04601c008502780f807002000f806401c00acb81c506803001740b004f026012208e030010407c03801b80773c18a0b705802bc15a0a9048e783141760b005782b4152091e041c50a082d811404f02080f806e02f014007c03a01900b0043b01800b404802000e8064017c80d0067831417c0af05682465811c01e00c005a024010007402800bc505d82dc15a0a9048f5832c1760b005782b413403a9600f006002d012006c0177e8ba21c509604a01580a801e00e0060023cba5540e2847811404f01f008003e01d005001357955023c11807f013c08a03b01c008003e01900500130016c04101f00ec06e03000e806400ffc0f406e02f010407c03c01c00c0041550230038014808003e01900a002800974825c09c037013c07c03001780a403801b0070012e8955038a12e08e030015c0a8037010407c03a018007803a01b00c8052fc955038a0c005b016808203e01d80c005e01d00c802a300c0040012408a04101680a4032014cba5d00e2807c03a01b00c805c0258a0bb05b82c015a0a9048dd00e2830015c0a802080f806001f00e806c0320170026b12e807141800ae04f010407c03000e8066e8033c18004f02080f806002f00f807403200a0026b12e807141800ae054027808203e01800740332e09402b815004f02480f8070030011e342e807141800b205702a00f006002080f8074036018007c03a01b00cd5408f046009e03e01c00a404001f00e806402d0007f83901a80cf05d82df2e974038a05a00f806402e01200500131a17401800ae054013c08203e018007c03a0190050013b5071425011805b02b815005a02b015006e030010006402400a82021f1070833c15a099048e5d0e283c41c20cf0500264122081027810758997438a17e066032010007f03e81b809e03e,0x2457240b237122d7224c219820bd20181f8b1ebd1e231dbf1d181c711c1a1b4c1ab21a321964190d183f17e8173416a7165b158014a513e4131612b312501182112110be10400ff70f940f3d0eb00e160d620ce50c690be90b420a5a09a6092808b5085f07ab071e067705dd055f047703dd038603060252018401700127009a0000))) else (if page < 28 then (if page < 27 then (0x7141c80e1060827c122084020e3406082b8082031d5e16007f033019008003081500a004f0100074033c5072035019e0ae0500244082031c681c50a083f81c00ce05b0278130084027810407d97026c0ba05b02781300410135f807602bc14809101600735798d02820e006002d813c098027811408203c01865d2e807142c00f80700278130080030814009e020e406a033c18a0af0568280123c80d4067831415e0a90500246e8046013809802c010401197027412e05d02b8158080037013c08a04101c00c38a0e106a033c1980c9050027c138098048ea83141820ba050027813a091c505e02e814009e04e8217ab1c0caa812e037019007c03001780b403e004e406a033c18a0b005682801220848c011407002000c805800bac4ba011e04f02600a804f01f00ec04000ed6065d2e8071423c0fe067027813004f01f00ec05e020d0064830415a0a004e82471a07142820c005b02b813c09802a010407c0300027141be0d405f02f01760b805beec36187141fc0e0067027813007e03701800a004f01f008001dc507f038019c0cc02f815009d8d02820c105d82b813c09802f013c07c03a01800838a11e07f038013c09803f018009e03e01075638198d8bf21c50bf03901820bb04202000fe07903701900c203e00feb132e87142c00e006a02000fe07903701900bc04101f00f0061c80d406783141600a905002471a07142820d406082ec15c0a804f02100dc04f02080f80700308f017809e03e017808003e01aba00c004e02600b004101f00c00118d02820cf06002d815c09e04c013c08a04101f00e8061fe0d406082ec13e0910427141a00be05d82e016e0b0050024410f0007f83e41ca0c505be342e805041fe0cf06002fc1760ae04c013c08a04101f00e8061abcba011e070035013c09802a013c07c037017808358974023c11804f026010804f02280f80700370107141fc0e505d02d808203fbf21c507f03901740af055829c08203fcb80ba05b010407f55438a0850260123b81c80cf05f02bc15209104265e2fc82e815c04101fe5c05d02b808203fe283f81dc0c005f82d81600af056827813a0910460224109abccb855407703801800b605802bc13c098047020009e04502080f8025abcba05540a0838013c098027811408203700cf2033c16e0b0057827c109abc2820e004001fc0dc06002a013c07c02000f806401dfe0e406782dc1600af0425f806282bc13a0910460224058028aa814102f013c08a03e01e008003e01d00d702357858010006102f014009e02000e8067811abc180080030817c09e04502080f8061c08cba1c50b002000c2050027808003355023c084030813c07c03b010007c032004e046af2aa04780c2054027810407c01f00c80135798d02820e005b027813004f022810407c0190095540a082100bc04f022810406e01f00ceec2aa071423c04f01f008003e019,0x20cb206720281f811f101e691e031daa1d031c5c1bf91b961b3d1a961a0b19a8195218b8184817f1176416b0165a15b3154f1481141d137612eb1203113510d210040fa00f2d0e790e230da50d5b0c8d0be60b3f0ae80a680a2909ea0987093b08fc083d075506bb066505b1055b04e8045b03ce034102c10234019a00f300730000) else (0x12c07f838419e0c506002bc12208002080f006002d014e5e2e884b825812807f83501a00cf05702a014009f048821007c030016eaf2aa87141fc0c8037813c05f2e02780f806002f011e5d0e285040780380100074032013cba5d02aa071428209c04c02100bc04f01f00f007002000fe5e32e97e4aa81c509703f81a80ce06082b807c030016803bfc1e20e106a033818a0c105702472e07141c20c105602a4138099048810407c030cba5d00e285041a00b0050027813809804882380780380105d02aa0504138098042013c08a03c01c008003e00fcba5d02aa07142820f1070833c1600a904e024410804f01f00f007002000feaf2aa05041fc04f02280f807802000f8074034014e283841a00c005b82b815809f04e0264122084aa812e037013c07c02f01680a4009abc1fc06f032013c05f550180080032811408203e01800b40535502820de060028013e08e022810407c03801800b405201d00cd54094030008203e01c00c005202400e8064014004f1070835019e0c505602a413e09c048ff83c41c20d006783141600a90426342e8047019e0c005702b009e04101f00c003e01d00c8013c41c20cf06282a4132091aa814102f013c08a03e01e00e006002d014808003e01d0026342e804d825c12808f033c16c0ae054013c08a03e01c00c005a029010007f58197438a0f107083301800bb05782b413809a04880ebf41e20e1067831415a091c6c5d009b04b816c0ae05602a013004f01f00ec07003001600138a0f1070833c15a09f04e02470016c08003c813c08203e01b80a404c01f00e80678a141067813c07c03c01d80c005e02000f80771b030416c0ae02080d8063f80f107083601a80cc0648304138091cba1c507f017c09e01fcba5d00e2847813808502780f804001fe1062830415e091020ff83c41c80e106783141600ad04270835018a0c105702b413c09904881078a0ff078838419e0bb05bf802440837481c20a104880700311802480dc04001f00e80678a0e1066830016c0b1057027c132091e4067033018a0c105702a413c09904881077017809e03e01800bc04c02000f805b2e07142820c906082b81500a004f024410806e027810407c03c01c65c0e283901980c906082b813c099048821010006e027810407c03c01c71417c0bc05d82dc15409ae0465d2e8071413808a04202000c205e027812407c03c011008003e00c00265c0e285041dc0d006682bc158099048823810e04101f00c403e00ce0465d2e8071418009e04e02000a804101f00f006002200271428203e01e00ec05402000e80680192c077034019a0af054826412208e04200f006002de006803341800af05682781320910470210041fe0e406782ec1600af042702358197438a141040018409e03e010007c01d5e0ad0548264110087e065d00a081f00f006a03301900bc05d02a013c08a03e01e00e004802000f8076e807141d80e407003341800bb047022010e080037010407c03001780b403e012d860fe070017c09e01fe283fc1c80d006783341760b805b829811c08401b70235783801a80c004001840bc050027811408203e018007c03a00eba01c5070030010a06e02080f806002f014807c03b9702820cf05d027813804f02280f8078030017808003e01d,0x25192467237f231922cf225c219b20da206a1fd01f0f1e681d731ccc1c341bc11b751af51a2719801903189317d2177c16bb15c6151214bc13ee138a12e6124e11f51178112c10ac10630ff30f760f1f0efd0eb10e5a0ddc0d520cd60bfb0b130abc09c708ec082b07ad07080671061b058105380436033402e80243016800c10000)) else (if page < 29 then (0x1da8e2e6af31a04b815c0ac054013c07c004d5e65c070835019e0c005702b015009f048821010004f022810407c03801876a3579974c6c5d00e284781fc0ae04f02600a804f01f0080009c08d5e55408f01780a804f01f008003e01900700138a10107c03c41c80e106a033c19009d04c0244109c507f02b813c08502080ff841a00cf062827c122085d5e1c504881e408201d8003c41c80d4064031417c0af04882137687141f00c0057827012208103001079f87141f00e106082b81320910408106000ff07e83c41c80d406803381900c505802b813c091f107203841a80cc06283041580a904e02478a10007c03c41c20cf04f8270130091c6811c067830015c0ac04f026009e04101f00c003a004cb81c50a0833c1740ae04f013c07c03c018008003b0007b03b81bc0c005f82d815c09ee283301820b8057828013c09102080ff8a0c105f02ec1700b70578280122084020f141e20cd06082bc13e0910427141e20d505f02d81600af050027c1380980470213c41c00d506703041760b704f8244109bb41e20e0060827c12207e0307141f00f106a030417c0bb05b827c123c5066030416c0ae04f824408203fff07883901bc0d406082f81760b78e03c41cc0e407003781a00cd065032018e0c005f027c13004100e8067901680ac05401b007802e0120037883901820b70578238109abc2fc0e004001fc0f2064030017809e03e01bfc03801a80d006703201820b005702a413c099048823efd17441e20e406082bc13e08e0420104063c5064830415e091020ff83c41c80d006683041600a9cba1c508e04601c00d4066015009804101c007c03a019e283fc1920c10570244082031aa81c50a081e40c204d01e00e004001d00ce5d2e8155038a1410700278138098042013c07c03c01c00838a0cf0648304122041cb8141060817807c030017808003e01d00c803bf81f00f107703801a00c906002c0152091d6065d0e28580100079030817809e04c0107141e20cf06482c015a0a9048823b2e87141c00cc064030010004101f00e003a019f106482a414c091d006783141600ad0548280123974aa81c5064030012208d04202000dc04101f00f007003001780b4009744aa81c506002b815a0a804f824410006e02080f80780380180013579974ba05550e285041c00c004000f007002000e8066aa050419e04f02280f807803801800bc05a029010007c03a004f106782b413e099048e342aa04d825c12808f033c16c0ae054013c08a03e01c00c004001f0026342aa04b825011c08c02d815c0a802780f80780300100074033740aa81c508e03801800ae056827813009102080f806001dba011806282a4138098048822407003701100800092c07703401920b8054824408202f0168032aa03901a80c506002e01640a9048823411008404001b808203e01e00e006002f016803800955019e0c0040013c08203e01c00dc06002f016807c03a004d5e65d2e8155438a160070030010002000c804bc41c80b705682a4122084cbc55409d04701800ba05b02b808203e01800b803a01900278839018a0bb05682a4122084cb85d00e285041800ae05682a413c09102080f806001de283fc1e20e1067030415c091,0x247523e822f32225217e20d92082202c1fe01f621ee21e621db01d261ca81bf41b4d1adc1a5e19d3196f18ca184d17e7176916f8168815a2153314dd14431392130512bb125811a4114010b30ff20fa80f0e0e840df70d860cec0cb00c4d0b650a8a09d6090808bf07d70709064805a1051603ed032c0292023c017b011800640000) else (0x357997038a14107f03c41c80d406803301920c506082f816e0b005702b014009e04e825812208f042013c08203e01e00e006d970aa81c507f03f01a00cd06082dc13a09a048823c10808002080e005e02d0036a03141820ad04e8268122084020eb035797e038a14107f83801a80ce06082b813a091042010407c03801800bc03fabcbf05540e285041fe0f107203801a80c104e824410804f01f00f0070030016808003e00eff06a03141820ad04e8244108041d5e1c506a02b813c09c04882000f204101f7141c00d4067830415c09e04882000f204101f00735787141c20d4057027812208003c810407dac0cba57e0e284b823c0fe06700f806002f010007f5787141800ae04881e408397438a16006a8278100079030816009e020e283e01e20e407003501800be05d82dc15209f04882100758d815c09e04e010407e01ccb814007203141800ae048821010004101f00e358955025c12c06002000cc04f022810407c03001780b4052024d5e5fa09703801580a804e01900c004f01f00c005e01c00275638197e8aa812e05602a00c804f01f00c005e004d5e65c0e285041c00d406002b815809f048820008203e01c00732e05041bc0ae05602a014009f047021010006e027811408203e01c00c32e04b81fe0d406782fc15c0ac054028013e08402780f80619e0c505802b413e09d048eb132e85801980c804001e40c205e02a013c04001fdda1c507c03c41c00d505682040839702800e4062830015c0ad048821010004101f00e35885f81a808003f81e40c805e02a013c07dabcaa81c508003fc1c80e006a030015c0ac05401900c005402080f807001f00255408003c41dc0d006002000bc04502080f807003001680a403e00e8003fc1e20d406783141800ae056827813a091d6265d0e285801c008003f81780b0056027810405e01fd6065d0e283c419e0b704e8264123fc0fd07c03c41d80e006a033c18a0c00568274123da8d5e65c0e2830015c0ac04e826412208002080f807001fed46af32e974038a0f80700278130080028013c07c02000feb135785f02f011e070035010007d03c815009e03e01e00e004001f0076b03579974ba01c5070035018009e04c02000fa07902080f803ffe0f106a033c18a0bc05b82b815a09804b024411808401b7f83901a80d0067832418a0960488238113abc2820e006a013c08a03e01c008003e01900b003a000f106a033c18a0ad05002441090007e83c41dc0e406802b01520918003901c20d4067831413a0910427f83c41c20cf06282a4122084e8071731b16a025c0ae05602a013804f01f0070024004e807172aa04b809e03e01780b4052004,0x1e3e1cad1bab1b3b1a39191018a01813176e16e1163a15e115541495143c13a212d41213116c109e0fb60ef50e9f0df80d850cde0c510b4f0a7409dc092808b508110750068f05a704d9041b039102ea027902080197013400800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1901 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11292 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x80000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000200000000000000004002001000111222408150016042801000000000000080025140000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11293 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11293 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11293 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11293 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11293 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11293 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11293 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11293 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11293 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11293 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11293 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11293 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11293 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11293 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11293 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11293 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11293 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11293 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11293 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11293 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11293 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11293 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11293 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11293 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11293 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11293 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11293 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11293 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11293 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 45, refAt (1856+i.val)<11293 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1901) : refAt i<11293 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11293, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1901) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11293, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1901
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e5800481b960aa206e5850f81b96081e06e5869f81b960f5606e583b581b960f2e06e583c581b96129606e585f381b96001a06e5820d81b96106606e5837281ee60cc207b9831181ee6013207b981a2815820dcb00090372c287c0dcb040f0372c1e2c0dcb041b0372c36c40dcb01690372c0a140dcb0a0f0372c21c40dcb04270372c321c0dcb073d0372c355c0dcb0ec70372c105c0dcb0d7d0372c37040dcb09e5022c4162e015a058b82148162e01b6058b80328162e1ce2058b87628162e1d92058b87658162e1b62058b80b48162e050a058b87668162e027e058b85078162e04f6058b84388162e084e058b81108162e1d9e058b80bd8162e126e058b82c581b9614b606e585d681b960c1606e5849781b9616ea06e5822981b96087a06e584c781b960ff606e5825781b960cd606e5833081b96127206e583c881b960f2e06e5804c81b960dca07b9840d82bfa0b170db102c5c09ec0b170ec502c5c3b240b170ecd02c5c39c40b170ecb02c5c05a40b17028502c5c04fc0b170a0f02c5c08840b17017b02c5c24dc0b1700ad02c5c01ac0b17006302c5c017c0b17087102c5c109c0b170c8702c5c1ee40b17045f02c5c183c0b17041d02c5c1e440b17079702c5c33340b170cd102c5c0c2c0b15093781d3824de027e09378142824de161e09378510824de080a0a0c83dcc3b140f730db103dcc05a40f730ecd03dcc08840f73017b03dcc0a140f730e7103dcc3b240f730ecb03dcc04fc0f730a0f03dcc3b3c0f7300ad03dcc01a40f73006503dcc21c40f73042703dcc108c0f73041f03dcc1ee4126f0791049bc290c126f0df9049bc1e1c126f041b049bc1fec126f0269049bc101c126f0405049bc12cc126f07cf049bc3074126f0273049bc199c126f0833050a41fee131e07fb850581fee138a07fb827281fee04da0aa283dcc3b140f730db103dcc08840f7300ad03dcc039c0f7300db03dcc02fc0f73006303dcc3b340f73013f03dcc39c40f730ec903dcc3b2c0f730af303dcc05a40f73032b03dcc0a140f730c8703dcc33440f73000903dcc1eac0f730d3f03dcc08fc0f7307b903fdc12bc0ff7066103fdc3a540ff7062703fdc10c40ff706c103fdc3ab40ff7040503fdc263c127d07b9864381ee6001207b9803181ee619a207b982a881ee6047607b9869f81ee6047e07b986d881ee602d207b9811081ee602f607b9814281ee6027e07b9850781ee61d9e07b9803281ee610e207b9821381ee60f9e07b984c781ee6141607b983ed81ee6138a07b9827281ee614ae07b9813681ee61da607b9855181ee61a62046080bdc0e3c02f7017b033d402b601de00ad806d802b6017e00ad8738802b61d8a00ad8764802b61d9600ad86d8802b602d200ad8142802b61d9a00ad809f802b6141e00ad8195802b6050600ad8643802b6084a00ad8210802b60bf600ad820e802b60f2200ad83fd802b6095e00ad8330802b60c4e00ad83dc802b6086600ad8056824de0dfe09378581824de04d20937840e824de14420937804c824de171e079683dcc1fec0f7304af03dcc189c0f73042503dcc10840f73041d03dcc28fc0f730ec903dcc19840f73066b03dcc1e440f7305fb03dcc3b140f730d7d03dcc01a40f73006703dcc39c40f730ecb03dcc36c40f73016903dcc0a140f730ecd03dcc04fc0f730a0f03dcc0cac0f730c8703dcc08840f730ecf03dcc181c0f7307b9049bc24dc12ff026904bfc101c12ff040504bfc12cc12ff0a7904bfc09cc1abd09378212824de084209378142824de1d9e09378303824de1b6209378110824de04fe0937820e824de074e0937809f824de15e6093780b4824de0656093784c7824de141609378510824de15a2093784e2824de09ca093785c7824de04e209378302824de04da09378585824de0f2e093784bf824de062a0937857781fda0f73009303dcc01a40f730af303dcc05a40f73028503dcc00240f7300ab03dcc3b440f73026903dcc27e40f7307bb03dcc09640f73056703dcc1ee40a9507fb821281fee084207fb820e81fee0f2207fb82fd81fee1d8a07fb86be81fee00d207fb803181fee1ce207fb876481fee1d9607fb86d881fee02d207fb814281fee1d9a07fb809f81fee141e07fb819581fee190e07fb876981fee15ae07fb85d681fee126e07fb822981fee141607fb851081fee16f607fb82fc81fee046a07fb85c781fee07fa07fb83aa81fee0ff60cb183cb832c6160e0cb186a6832c60f160cb18362832c60fbe0cb182a8832c608360cb182fe832c6001a0cb18419832c6082e0cb1824d832c613ca0cb18459817fa15af032b056bc3b1415af0ec9056bc39c415af0ecb056bc3b3415af0db1056bc05a415af0285056bc04fc15af0a0f056bc109415af0421056bc35f415af05fb056bc107415af0791056bc3b4c15af00bf056bc01a415af0063056bc0bbc15af027b056bc321c15af0009056bc362415af0df9056bc1d5415af0d3f056bc1e2c15af023f056bc106c15af0833056bc3b5415af0607056bc2e7415af0269056bc101c15af0405056bc27e415af0b2b056bc378415af0abd056bc096415af0227056bc152c15af0ad70658c2b2419630027040242e76084a0b9d821082e76050a0b9d86d882e7602d20b9d809f82e76141e0b9d864382e7600c60b9d82fd82e76083a0b9d83c882e7605de0b9d86c482e761a7e0b9d811f82e761daa0b9d830382e7600120b9d83aa82e7600d20b9d86be82e761bf20b9d83c582e7608360b9d841982e760aa20b9d811d82e7600be0b9d857982e7605060b9d83ed82e760f2e0b9d86bb82e7612960b9d800682e76071e0b9d876b82e760cf60b9d80ba82e760bfe0b9d85ce832c611660cb0876bc36c41daf013f076bc0a141daf0a21076bc282c1daf0425076bc10841daf0ed5076bc181c1daf0063076bc10741daf0791076bc321c1daf05fb076bc00241daf0755076bc01a41daf0d7d076bc37e41daf078b076bc106c1daf0833076bc05a41daf0227076bc063c1daf0ed7076cc3b640761) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b9807781ee600c607b9824281ee60e8607b9839e81ee61cf607b9821981ee6136607b9837281ee6090607b9868b81ee60e4e0d6e8372c364408ad040f86438103e19a2040f83d58103e143e040f820781b96080e06e5820281b960f9e06e5853a81b961d5a0b348207c0a14081f0db10207c05a4081f013f0207c283c081f0c870207c3344081f0d3f0207c08fc081f0ed50207c0024081f05510207c08ec081f08710207c109c081f04230207c107c081f0a1f0207c103c0dcb07890372c1dac0dcb0a0b0372c1f6c0dcb06e503dcc10740f730a4303dcc11740f73042103dcc159c0f73054b03dcc37cc0f73024503dcc008c0f73083303dcc11640f73044f03dcc1b1415cd06e5864381b9619a2) (ReplayFast.packedGroup 2 0x3dcc02fc0f730cd103dcc1eac0f73006303dcc05a40f73028503dcc04fc0f730a0f03dcc09ec0f730a2103dcc08d40f730b8f03dcc153c0f73079703dcc1a1c0f7307b903edc19840fb7062303edc02640fb7034502b041ee60f2e07b9805f81ee619a207b983d581ee60852))))
def a0 : List (Nat × Nat) := [(86,0x357997038a14106a02b813c09104001e408203e), (189,0x4001fe0c105b82c013a091), (519,0xcba1c50bf058025c11e07f03801a80ce06082b813c09d04882000f204f02080f805e01f), (709,0x35787142820ff06a02b813c09104001e408203e), (882,0x7023769ac0cba1c50a0838010004f01f008003e00e), (988,0x1abccba6362e807142820fe07883901c00d4067030415c09e04e824410007902780f804001f), (1021,0x31b174425010007f83c41c80d406282d81600ae0560244108030), (1179,0x7141f00f107003501820b604e8264122084), (1486,0x1abccb81c50a083f81c80e006a03381820ae04f0274122080027810407c038)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43c806cc179401b304d5006cc2c8401b30265059140306050a00c1859280306165200c184c580306164603b08056c0a0c015b02850056c2e5c015b02870056c36c4015b01690056c076c015b05bf0056c27e41afd008f86d88023e1d8a008f80b48023e1ce2008f81958023e04f6008f81428023e04ea008f86438023e1d92008f87658023e15e6008f87668023e027e008f85078023e015a008f802e8023e14b6008f85218023e1afa008f83c88023e084a008f86688023e08a6008f80478030604d200c1820380306080a00c184fc80306165600c183e780306126a00c1812c80306044e00c183d0803060cc200c185648030601e20ea68047c3b14011f0ecd0047c39c4011f0ec90047c3b2c011f0db10047c05a4011f02850047c04fc011f0a0f0047c2bcc011f032b0047c321c011f00ad0047c0174011f04530047c290c011f0a5b0047c0a0c011f0a210047c2e3c011f07970047c023c018304af0060c1984018306270060c0264018304330060c030401b300bd006cc0364060b00ed0182c2074188500c18521803061b6200c180b480306050a00c1809f80306141e00c1851080306171e00c183cb803060cc200c1804c80306147e00c1811a80306141600c182298030614b600c186be80306084a00c183c88030619a200c1843880306084e00c1814180306190e00c182a7803060aa200c18362803060d0e00c1811f80306001a00c186e0803060182030581828121e00f2048786848121e082e048784f281162060b038f0182c1e5c060b07910182c1a1c060b01690182c3564060b05f70182c1ecc060b04590182c0edc060b067b0182c089c146d00c18257803060c4e00c18219803060cc200c183358030614b600c182128030619a200c181958030610e200c1821380306050600c1850f80306149e00c1874f8030601e200c1806e8030613c200c1840e8030601a200c186a3803060ce200c1857e81162011f0ec50047c39c4011f0ec90047c3b2c011f0af30047c0cac011f0c870047c02b4011f005d0047c290c011f0db10047c05a4011f02850047c3b34011f013f0047c283c011f0a210047c2e3c011f07970047c114c011f0a5b0047c35f4011f04250047c1e44011f0cd10047c1c94011f07430047c121c011f008f0060c02f4018300ed0060c0304060b009903d640306090a00c1822b80306111e00c181708030601c200c184c88120a011f0ec50047c39c4011f0ec90047c3b2c011f0af30047c0cac011f0c870047c02b4011f005d0047c35f4011f04250047c1cf4011f07430047c1c94011f0a430047c36c4011f01690047c0a14011f0ecd0047c04fc011f0a0f0047c2884011f0b8f0047c1e5c011f02350047c282c011f04530047c10a4011f0a5b0047c1e44011f0cd10047c09ec011f08710047c109c011f0acf0047c153c011f05510047c1a1c011f0e7b0047c08fc011f000d0047c10cc011f0ed50047c295c011f04cd0047c1c9c011f0d6f0047c03c4011f00c10047c03a4011f09b30047c023c060b02730182c120c060b09c50182c2ebc060b022702184023e0f7a008f804780c16068e0305818283232099b0bcb0266c18bc099b0015024d4121e1d8a048787388121e1d92048787658121e15e6048781958121e190e048780568121e00ba048786be8121e084a048783a18121e0e4a048786d88121e02d2048781428121e1d9a0487809f8121e141e048785108121e171e048782298121e14b6048785218121e0f22048786688121e04f60487850f8121e0b160487805e8121e01da048780708121e0e4e0d6e8070c121401c304570070c223c01c304cd0070c264401c30acb0070c278401c307bd0070c034c01c300d10070c18bc01c300e102434162e149e058b86be8162e084a058b83928162e1b62058b80b48162e050a058b809f8162e141e058b85108162e171e058b811a8162e08a6058b852d8162e1486058b83c88162e19a2058b81d38162e10e2058b82138162e190e058b82a78162e1a62058b86ab8162e047e058b82308162e08b2058b876a8162e02ea058b866c8295a08a70db10229c05a408a708710229c109c08a702850229c088408a70ecf0229c38e408a7017b0229c295c08a703950229c103c08a703cb0229c0f4408a703d703764103e02d2040f85058103e1c7a03b08056c39c4015b0ec50056c3b24015b0ecb0056c2bcc015b02850056c0a0c015b0db10056c02fc015b00db0056c039c015b00ad0207c10a4081f058b0207c103c08a70a5b0229c2eb408a7060b0229c24bc08a70b750229c114c0f8f043d03e3c12bc0f8f03fd03e3c189c0f8f0b0703e3c10cc0f8f007503e3c2eac0f8f0ba503e3c089c0f8f0a9303e3c09cc1a89040f82c58103e015a040f80778103e01b6040f805f8103e00d2040f80318103e1ce2040f87628103e1d92040f87658103e1b62040f80b48103e050a040f87668103e027e040f85078103e10e2040f82138103e04ea040f820781f1e0f2207c7820e81f1e08be07c7850f81f1e0f8e07db851081f6e165607db83e781f6e14ea07a083e3c21c40f8f042703e3c1e440f8f041d03e3c117c0f8f0a1f03e3c290c0f8f0af303e3c0cac0f8f042303e3c107c0f8f028303e3c08d40f8f0b8f03e3c1a9c0f8f07c703edc12bc0fb7066103edc189c0fb7009903edc10cc0fb7081d03edc02a41a8907c7843881f1e084e07c7821181f1e083e07c7835381f1e190e07c7839281f1e0f7207c783e381f6e013207ac83e3c1cf40f8f074303e3c21c40f8f042703e3c1e440f8f041d03e3c117c0f8f0a1f03e3c290c0f8f048503e3c108c0f8f045703e3c223c0f8f079903e3c26440f8f0df303e3c1f1c15d107b9832e81ee6114a0d488207c162c081f00ad0207c03bc081f00bf0207c01a4081f00630207c3b34081f0e710207c3b14081f0ec90207c3b2c081f08710207c109c081f0db10207c321c081f0cd10207c1eac081f040f03dcc117c0f73041d03dcc1ee40fb7026903edc101c0fb7040503edc1f3c0fb70ea703edc3ab41669) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x32b0182c21c4060b04270182c108c060b041f0182c321c060b00c10182c0364060b08390182c282c060b0a210182c286c060b04f50182c1e3c060b069d0182c08bc060b041d0182c290c060b0ae30182c117c060b005f0182c01a4060b00db0182c03bc060b0df90182c1904060b07890182c1144060b08330182c0c1408a704af0229c198408a706270229c026408a706770229c19e408a704330229c207416050305820e80c1608420305821280c16190e0305852180c1605060305814280c16050e0305857980c1615c60305803480c1610e20305821380c1608be030586d880c1602d20305821180c16085a0305839e80c160e0a030586f980c1615d20305822e80c16048e0305846480c161092) (ReplayFast.packedGroup 2 0x114e1072045381418114e050a045385cb8114e050e045385798114e0272045384388114e084e045386438114e0302045384c58114e1a72045384aa8114e1722045385be8114e16360453811f8114e1486045386278114e00da005c8182c02b4060b02830182c0a14060b0b970182c0a1c060b0af30182c04e4060b0db10182c05a4060b))))
def a1 : List (Nat × Nat) := [(71,0xd5e1c506a02b813c09104001e408203e), (86,0x7141c20c1057027c122041), (96,0xe283fc1e20e406a030413e091), (108,0xe283f81e20e4060827c122085), (112,0x35785f81fc0e006082000f206e03201800bc054027810406201f), (386,0xe283901a80c1057027c12208003c810407c01c), (519,0x1fe0f107203501900c506082a4122084), (553,0x7141fe0d406603201820ae04f824410808002080f807001c), (614,0xd5e5d007001800ac05400f806c00c004), (988,0x357871423c0fe070027813005f02a013c07c020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181852c80606086201818113806061276018183ea81652012700930268405e6050601798142805e6172e01798143805e615e60179809c805e6077e017981dd805e60336017980ce805e61b62017980b4805e604f601798438805e6084e01798643805e6164e01798110805e6030201798049805e6074e0179844f805e60a5601798558805e60a72017980bd805e609820179855d805e604660179811f805e614660179852b805e6170a01798517805e608be017982fd805e60c1e0179825a805e600ca01798033805e601b601798584805e60c0e01798212805e608b20179818a805e611020179816a805e616e2070c8049c0a0c012702850049c0a1c01270af30049c066c0127019d0049c096c0127032b0049c21c4012704270049c108c0127041f0049c321c0127078f0049c27d40127041d0049c290c012704210049c117c0127005d0049c10940127009300bcc02fc02f3070d00bcc2adc02f3073100bcc12bc02f3066b00bcc134c02f30b9500bcc0a9c02f307bb00bcc1c1402f30095039b4023e050a008f81418023e00ae008f80ce8023e1b62008f87628023e0336008f852f8023e077e008f81dd8023e033e008f85b18023e02d2008f87388023e0656008f86438023e02f2008f85668023e163e008f80478074614b601d185d68074603a601d1809f80746074e01d1829580746156201d185138074603a20219857980866157e021985838086614f20219850c8086605760219816b8086605a2021983c08086600ba0219825f80866096202198257808660cd6021983898086600d2063080e8c075c03a3083500e8c264c03a301d1010cc0db4128501d381418074e050a01d380cf8074e033601d380ce8074e16c601d386d88074e02d201d383fe8074e03ae01d3841a8074e132601d380e9808660432029b842f80a6e1496029b81b98136204330db1010cc075c04330283010cc0a140433019f010cc264c04330b63010cc20d4043301d1010cc0ef4043303bb010cc066c0433019d010cc05a404330191010cc065c043304e5010cc2c74043303db05a64023e02f2008f81428023e0506008f80ce8023e1b62008f80cd8023e14be008f81dc8023e077e008f81dd8023e16c6008f812d8023e190e008f804780866027e021981d3808661ac602198295808660a72021982da80866047e0219851c808660432029b852180a6e1afa029b83c880a6e084a029b838680a6e183a029b833080a6e104e029b875680a6e017a0760810cc12f404330283010cc0a1404330287010cc2bcc0433019b010cc06740433025b010cc0cac04330c87010cc0174043300bf010cc352c04330425010cc1c3404330661010cc3ab404330ab9010cc2ecc057d01798142805e60506017980ce805e61b62017980cd805e614be017981de805e6077e017981dd805e6033e017985b1805e6076a017981d9805e602d20179813d805e60442017984c7805e604320179814d805e6027e017981d3805e61ac6017980bd805e60a5601798558805e602f2029d82c780a761576029d856280a7608ea029d80eb80a76106a029d84fb8139205370bad014dc296c05370db1014dc088405370285014dc0a0c0537019d014dc066c05370a5f014dc0ef4053703bb014dc067c05370b63014dc05a40537027b014dc21c405370c87014dc1344053707fd014dc2abc053702a7014dc1e9405370a51014dc2a94053700e7014dc0a6c053b08a301544086605060219814280866033e021986d880866131e0219811080866033a021980cd8086614be021981df808660776021981da808660766021980b48086604f6021981438086608ea0219804780866027e021986b18086602f6021985588086602f2021982d882b12011f02830047c0a14011f02870047c2bcc011f019b0047c0674011f025b0047c0cac011f08710047c109c011f04230047c107c011f0c870047c1e3c011f04d10047c1a7c011f041d0047c290c011f0ac30047c1084011f005d0047c1094011f00bf0047c3ab40e19005787628015e090a005786d88015e011e005785fa8015e01ee0057802b80866015a0e52802bc3b1400af008f002bc015c043300f7010cc2a6404330281010cc36c404330169010cc39c404330485010cc0cac0433027b010cc0a1404330283010cc076c04330407010cc1014043301a1010cc0f54043303d3010cc2cac043304b3010cc297c04330273010cc2a0404330a8b010cc1f3c04330abd010cc0ea404330b6d010cc24f404330961010cc04fc0433017b010cc0864053b0937014ec2aec166d01db81418076e050a01db854c8076e050e01db802b8076e17ea01db81408076e090a01db83218076e10e201db82138076e084601db820f8076e1b6201db86438076e060a01db85428076e150601db85478076e03b6029d82df80a761cd6029d831380a760752029d85a380a7614f6029d85f080a760d3e029d834e80a760f36029d815580a760542029d854880a76053a048783ef8121e09620487803a8121e0012048786f08121e04ca048785d18121e006e0e788182c0a0c060b02850182c2a64060b02870182c0a04060b0db10182c05a4060b0df10182c263c060b0a810182c115c060b06270182c2a34060b093f0182c39a4060b01d90182c282c060b074d0182c283c060b04250182c04fc060b04210182c10740f1d008f86d88023e1d8a008f80b48023e1ce2008f81958023e04f6008f81428023e0506008f813a8023e190e008f804780c16172e0305814380c16015a030581828121e04d2048782038121e080a048780d08121e13f20487841c8121e04b2048782298121e1656048781138121e090e058b83e78162e126a058b82578162e0cce058b83348162e0efa058b83308162e0cf2058b83d08162e0c4e058b85648162e16aa058b847d810c2090f02830243c0a14090f0b970243c0a1c090f0af30243c321c090f04250243c1084090f0d7d0243c17ec090f041d0243c0174090f0de10243c1e3c090f0af70243c01a4090f006d0243c2c6c1acd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f84178023e06ee097c802bc3b1400af0e71002bc121400af027b002bc0a1400af0283002bc36c400af00570047c0674011f019b0047c0eec011f03bd0047c297c011f008f0049c2fd4012700f70049c2a1401270a8b0049c134401270e530049c1ce40127013f06b14023e050a008f81418023e00ae008f80ce8023e1b62008f87628023e0336008f852f8023e077a008f81dc8023e077e008f81dd8023e04b6008f81da8023e1ce2008f80478024e172e0093809c8024e050e009385798024e02f20093804980606074e0181844f806060a5601818558806060a720181808180606147201818516806061466018182fd80606084a0181838680606156e01818257806060c4e018182198060616aa) (ReplayFast.packedGroup 2 0x8f85ac8023e04a6008f86d88023e02d2008f84388023e084e008f81428023e04ea008f85d08023e12ce008f83ce8023e1d7e008f81c78023e097a008f81cf8023e084a008f809f8023e1582008f80cc8023e1cea008f83d08023e0f9e008f85058023e1442008f869b8023e144e))))
def a2 : List (Nat × Nat) := [(43,0x1abc38a0ae04881e408203e), (71,0x1c506a030415c09e048810407e01c), (237,0xd5e1c507c03901a80c10570278122081030010407c01c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1070068c071c01a30c450068c150c01a3082f0068c1cac01a305270068c261401a304df0068c35ac01a301490068c03e401a305210068c140401a303990068c0fbc01a304e10068c0e1401a3038902f540236022a008d80eb8023602c6008d823e80236040a008d8397802360dfa008d81d8802361c5e008d861480236079e008d8615802360822008d82808023602a6008d82cf80236185a008d81b08023601f6008d829081262008b0e710022c1e3c008b041d0022c1084008b04250022c21c4008b04270022c108c008b041f0022c1a7c008b00570022c29dc008b01810022c035c008b0dbd0022c36c4008b04370022c075c008b02850022c058c008b02050022c1cbc008b01150022c1bf4008b032b0022c0a0c008b0c870022c2664008b0b510022c0744008b00450046c095c011b00d50046c1164011b032d0046c0164011b005f0046c018c011b00db0046c03bc011b008d0068c12bc01a306270068c10cc01a30c6b0068c10c401a30225053e402360f1e008d820e802360842008d8212802361b7a008d8195802360506008d8643802360e4a008d839e802360ca6008d804d8023616a6008d80d58023615ba008d80698023601a2008d857e802361686008d830e8023601c6008d804681ef201ab0e71006ac1e3c01ab041d006ac108401ab0425006ac015c01ab0a77006ac36f401ab0181006ac0a1401ab0db1006ac058c01ab0437006ac075c01ab0115006ac1bf401ab032b006ac21c401ab0427006ac108c01ab0283006ac321c01ab06bd006ac060c01ab092b006ac091401ab0461006ac2c5c01ab00d5002c401161b620045843880116084e0045821180116083e004587388011600ae004580e880116086e004580eb80116050a004580b180116040a0045839780116022a0045837e801161332004585a8801160f1e0045820e80116084200458212801160d3e0045853b8011603020045806b801161b7a0045819580116050600458643801160762004580228074e095e01d385ca8074e0c4e01d382198074e038601d3802c8074e01b601d380778074e1a0601d382308074e02a601d380c18074e1c4e01d380ac8074e08b201d3822d8074e08ba01d385228074e15fa01d386ef8074e13f6082280e1c21c40387042700e1c108c0387028500e1c36c40387033300e1c2c5c03870dcb021840116030200458738801160f1e0045820e801160842004582128011608520045843880116084e0045821180116083e0045834f801161b620045821b8011603ae004581428011600ae004580b180116040a00458397801160886004580228070a03a3043700e8c075c03a30daf00e8c319c0d3901c3820e8070e084201c386d88070e040a01c3808a8070e02c601c382138070e084601c386438070e0a6601c3822c8070e02a601c382808070e1c4e01c381248070e02b201c385228070e065a01c382018070e00ce097280acc045402b3016300acc081402b3050100acc075c02b309bd00acc05640387085700e1c30a4110501ab83cd806ae086601ab84f1806ae0c4e0e788022c39c4008b078f0022c1074008b04210022c1094008b00570022c29dc008b0dbd0022c0604008b02850022c36c4008b01630022c10dc008b01d70022c0454008b06fd0022c0cac008b08710022c109c008b04230022c0a0c008b0c870022c12f4008b06bd0022c060c008b02450022c1184008b000f0022c0354008b00590022c0c6c008b0b170022c0104008b0dcd0022c01140357023f02e740356001e00d58035803561a0600d583a28035601aa079a80c0c015c0303048500c0c09ec030300f707364035e1ce200d783c78035e083a00d782108035e10e200d7821b8035e1b6200d7802b8035e02c600d781428035e03ae00d7808a8035e0dfa00d781028035e0e5e00d786c98035e08b200d781968035e084e00d7868a8035e08c200d784c68035e16a200d782128035e084600d7820f8035e0d3e00d7853b8035e190e00d7823b8035e00ce00d780358035e017e00d780bc8035e08fa00d786688035e0f5600d7806b8060603920181808380606038e018180e1806060a8601818417806060b2e018184ce80606042e0181828b8060603560986806bc39c401af078f006bc107401af0421006bc21c401af0db1006bc015c01af0163006bc0a1401af01d7006bc045401af06fd006bc081401af072f006bc364c01af0459006bc0cac01af0d15006bc109c01af0461006bc25b401af098d006bc109401af0423006bc107c01af03b1006bc30a401af026f006bc30ac01af0501006bc091401af06d3006bc1d2401af023b006bc003c01af0359006bc09e401af00d700c0c1a740303082d00c0c261c030305f700c0c098416850179820e805e6084201798438805e6086e017986d8805e602c601798142805e603ae0179808a805e60dfa01798102805e60e5e017986c9805e608b201798196805e6084e01798211805e61bae017986db805e608b60179822e805e6148a0dfe802bc39c400af0485002bc09ec00af0871002bc0a1400af0283002bc36c400af0275002bc3b1400af0169002bc015c02f3025300bcc2d6402f3017900c0c2d8c0303019d00c0c066c0303073b00c0c297c0303038f00c0c060403a3024300e8c2e5c03a3028700e8c395403a30d2100e8c348c03a3070d00e8c107403a307a10430406060e76018181c78060616b201818129806061b62018180b48060610e2018182138060604ea018183ce806061d7e01818212806060cf6018183d081c3202f30b5900bcc094c02f30db100bcc05a402f3087100bcc0a1402f3008f00bcc04e402f300ad00bcc394c02f3009300bcc10cc02f3062700bcc12bc02f3017900c0c10740303078f00c0c0e9c0303090f00c0c393c030304c300c0c0e3c03030e5100c0c066403030b8900c0c2cc4030308390510405e604a601798438805e6084e017986d8805e60e66017987288348a012702850049c0a0c01270db10049c2ca40127098b0049c030401270e4f0049c068416f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8710037c109c00df0c870037c01bc01ab00d5006bc1e5c01af041d006bc108401af0461006bc109401af0459006bc25b401af0725006bc1cf401af0e2d006bc18bc01af06a5006bc278c0c3900d5805f8035600be00d5843880356084e00d5814180356190e00d5868280356084a00d58329803561c5a00d583f68035608c200d5817280356083a0e928037c0a1400df02830037c334400df0cff0037c109400df0d1d0037c01bc01ab0d050422403461d1e00d1807d81692008b0db10022c10dc008b01d70022c0a14008b00570022c058c008b02050022c1cbc008b01150022c1bf4008b027b0022c321c008b01810022c035c008b00450068c11f401a3008d0068c0ff401a3010d0068c072401a3) (ReplayFast.packedGroup 2 0x7c0cac001f0c870007c01bc001f00590007c0c8c001f03330007c0cb4001f05ff0007c0b8c001f02e70007c0a54001f0cd10007c003c01ab0727006ac02640c6d006f8643801be00c6006f803780356061200d5818580ffa00df00bf0037c01ac00df00630037c0cac00df))))
def a3 : List (Nat × Nat) := [(7,0x3581abc38a0fc07703801a80c806002e816c0b0057827813008e04001e409e04c02080f803e008), (34,0xd5e1c506a030013c09c04881e408203e), (43,0xd5e1c505702440f2041), (70,0x1fc0f807883801a80cf06603141800af04f0270122020), (73,0x1c507f83501820ae04f824408203f), (104,0xff07203501a00cf064831416c09e04c024411c089), (172,0xf1072033c1980c905782b414c091), (188,0xba21c509603fc1c20c00578244100041), (192,0x357871418009c04882040f2041), (225,0x3b587141c20cf04e024408203d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d81ca8053612ea014d80b082aea02370407008dc09ec0237074d008dc258c023704af008dc03c402370627008dc29d40865004386d88010e027e004381428010e1062004385108010e01da004381d38010e02c6004382598010e032a004380218046e18320c1a8021c20c400870db10021c058c0087013f0021c0a1400870a210021c12cc0087018f0021c1024008702450021c127c008701950021c089c008700ed0021c0964008703d70021c0f4c008705c10021c0e9c00870a770021c0a0c008702870021c38fc00870db90021c0cac008702750021c321c008701550021c010c02370c27008dc05340237090b008dc289c09e1004382128010e08420043820e8010e0f2e0043853b8010e1b62004380b18010e050a004386438010e0bfa004380718010e1296004383ee8010e045e0043808d8010e1076004381bc8010e02be004384a78010e00860d7480aac101c02ab026900aac09ec02ab028500aac0a0c02ab0b5f00aac1d3402ab096300aac1e8402ab00f10753403b6050a00ed81eb803b607a600ed82e0803b6080e00ed8134803b6079a00ed8418803b6027e00ed853b803b6050600ed8143803b615e600ed871f803b61b7200ed86d8803b602c600ed8195803b604ea00ed8397803b609ea00ed83a5803b6177200ed8279803b6144a00ed8139803b6044e00ed80c7803b6020600ed81b5803b601f200ed8445803b609ae00ed825e803b6166600ed8071803b6084a00ed85af803b60e9a00ed8257803b60cc200ed83d0803b60c4e00ed852c810c201c70af30071c321c01c704210071c35dc01c70771002e402ee001e00bb800a802ee074e00bb809f802ee050a00bb802b802ee1b7200bb8242802ee04f600bb8022802ee150a00bb853b802ee050600bb8143802ee15e600bb871f802ee1b6200bb80b1802ee065600bb8438802ee084e00bb8211802ee083e00bb8643802ee0bca00bb8526802ee06ca00bb80d0802ee06ce00bb8636802ee171a00bb86b0802ee091e00bb8503802ee163e00bb85b0802ee134200bb8131802ee047e00bb825e802ee02ee00bb842d802ee04b200bb811a802ee044e00bb8379802ee157600bb81c7802ee017600e382a78038e0f2200e383538038e07f200e385228038e08b600e3802e8038e119200e380338038e017e00e3815c8038e0ede02bc805dc179401770283005dc02f4017700ed005dc303c01770b35005dc2ce401770e45034a40056050a0015802b80056001e001586dc80056090a0015813d80056008a00158542800561c7e0015853b800561b62001580b1800561ce2001581778005610e2001582138005608460015820f80056190e0015834f800561b120015800a802ee106200bb805d8038e080e00e380ec8038e134200e385248038e01ae00e3842e8038e0a8a00e380c782fb201af0db1006bc058c01af0191006bc063401af0193006bc065c125900bb83c7802ee083a00bb8210802ee084a00bb84f9802ee0e9a00bb855b802ee095e00bb8330802ee0c4e00bb8756802ee086600bb807883a9a002b0057000ac003c002b0e3f000ac0a14002b0db9000ac29dc002b0e71000ac09ec002b0a4d000a4011600ae00458007801161c7e00458142801161b720045853b801161b62004580b1801161ce20045813d801160406004580bf80116044200458259801161cde004582f280116149a004581b28011606ce0045800a80116027e004581d38011618da004585c6801161ac2004585b080116177a004585ad80116042a004581e08144a002b05e5000ac08b4002b032b000ac09ec002b0871000ac109c002b0423000ac107c002b0c87000ac1e3c002b069f000ac27cc002b069d000ac1074002b0cff000ac1084002b0425000ac1cd4002b0a81000ac1984002b0b95000ac3ab4002b09e3000ac02ec002b00bd000ac1d84002b0687000ac332c002b001503114003e1b62000f802b8003e02c6000f813d8003e050a000f821b8003e03ae000f808a8003e040a000f837e8003e0e5e000f80228003e18f2000f862b8003e0282000f80878003e1106000f80078035e00fa00d780da8035e076200d780618035e0d7a00d782808035e01aa00d782938035e041200d785a78035e03c200d7874d8035e0c5a04d6806ac058c01ab01d7006ac045401ab06fd006ac081401ab072f006ac0ec401ab05e7006ac271401ab05b7006ac07d401ab04b9006ac0d8409ad00c380aa82f0a00fb09a7003ec1f940a4d000f86d88003e086e000f802b8003e008a000f81428003e18ae000f80878003e1106000f80a08003e02c6000f80eb8003e022a000f837e8003e18f2000f81028003e0e5e000f82428003e04f6000f868a8003e01a2000f81d88003e116e000f8007801f6151a007d807b801f60c4e04568007c10dc001f00570007c36c4001f02850007c058c001f01d70007c0454001f06fd0007c0814001f072f0007c0114001f0c790007c315c001f010f0007c220c001f0d150007c0344001f03b10007c22dc001f098d0007c2d44001f0d930007c0504001f0a770007c0cac001f027b0007c321c001f000f003ec12bc00fb0661003ec189c00fb07cd003ec10c400fb0679003ec0ccc00fb0059003ec018c00fb00bf003ec036c00fb00e7003ec1cc400fb006f003ec1c8c00fb0e95003ec0acc00fb0a61015b401be0fc2006f805080fda001f04370007c015c001f0db10007c0a14001f01630007c075c001f01150007c1bf4001f02050007c1cbc001f00450007c31e4001f0c570007c043c001f08830007c3454001f00d10007c0ec4001f08b70007c095c001f0d930007c08bc001f01410007c29dc001f04850007c0cac001f08710007c109c001f04230007c107c001f02830007c321c001f000f0037c1e4400df06a70037c107400df04210037c109400df04590037c1d0c00df06530037c0cb400df009b0037c016400df06e30037c02fc00df00db0037c039c00df026d0037c030c00df007d0037c2b7400df0c450037c09c400df0c3b0037c33c408ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27b0007c21c4001f04270007c108c001f02850007c0a0c001f0db10007c321c001f000f000ac36e4002b0e3f000ac0a1c002b0af3000ac0114002b0a85000ac00540087013f0021c0e9c008700bb0021c20c400870a210021c101c008703d70021c0f4c00870b1f0021c1704008700ed0021c0964008700430071c09cc01c702070071c053401c7015f0071c24dc01c700e300aac109402ab074d00aac046c02ab015500b0c12bc02c3093d00b0c1e4402c3062700b0c09f402c30a4500b0c32b40865015f81c7821d202ab040700aac0a1402ab028300aac321c02ab0b5f00aac1d3402ab011b00aac12bc02ab066100aac24f402ab062700aac3ab402ab027d00aac10cc02ab00f103de4053602c6) (ReplayFast.packedGroup 2 0x1580b180056086e00158102800560fce00158142800560222001580eb800560dfa0015868c8005613b2001584d4800560276001586b68005618ce001585d8800561ad6001582cc800560b2600158732800560a5200158112800560b220015828e80e32001f00570007c29dc001f04850007c0cac001f))))
def a4 : List (Nat × Nat) := [(7,0x35787141a809e04881e408203e), (10,0x1c507c03c41c20d406002bc13e091), (55,0x6b10b003e010007d03081780a0020), (62,0xfe07c03c41dc0e807003501a00cf0628300160084), (97,0x3a41900a70508244112084), (106,0x8003c41a80cf06403141740af0558260122089), (107,0xe4062830415e0a80508244108041), (141,0x197438a0fe07e03941c00c804c02000f206e028013c07c020), (175,0x4001820bc05b82bc140091)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x570022c0a0c008b02850022c003c008b019f0022c2684008b0b630022c20c4008b03bd0022c0efc008b03bb0022c066c008b019d0022c0ed4008b03b30022c29dc008b01630022c39c4008b04850022c09ec008b0045004cc026401a70acd0069c2a1401a70b1f0069c2d4401a700d30074c31e401d300e9008dc14cc02370153008dc140402370111008dc29ac0237099d008dc046c025308830094c043c09e9011b81b68046e0972011b85e28104a022303ab0088c055c022304730339403a603ae00e984d0803a602c600e9835e803a6074600e98339803a6025200e980b7803a6105e00e9861c803a6029e00e980a4803a609be04e48069c10dc01a702850069c0a0c01a7019b0069c067401a70b630069c096c01a7032b0069c21c401a704270069c108c01a7041f0069c321c01a7078f0069c134401a7069f0069c27d401a7041d0069c108401a704250069c1c3401a70b950069c3ab401a700bf0069c02f401a700590069c23cc01a70b170069c2efc01a7084102d5402661b620099821b8026603ae0099802b8026605060099814280266001e009980cf802661342009985b1802661062009981df802660776009980cd8026602c60099813d80266013200d3863c8034e028200d384a18034e10be00d3844d8034e189200d384858034e020600d382808034e110a00d381e78034e07d600d3826f8311201330045004cc10dc01330285004cc0a0c0133000f004cc066c0133019d004cc096c01330057004cc29dc01330e71004cc0cac01330871004cc109c01330423004cc107c01330c87004cc1e3c0133069f004cc0604013309f5004cc107401330adb004cc108401330425004cc1c3401330ab7004cc12bc01330b95004cc189c013309e3004cc070c01330433004cc016401330b55004cc1ca401330063004cc03bc013300d3004cc153c013307bd004cc0d1c0c45004586d880116086e004580eb8011600ae0045814180116050a0045800780116033e004584d08011616c60045841880116077a004581df801160336004580ce8011614ee004580b180116090a0045813d801160b960045868a801161b26004584d480116008a0099863c80266013200e98140803a61d5600e98545803a61d1200e982cc803a6075e00e9829480e3201330437004cc2d8c01330283004cc0a140133019f004cc364c01330d15004cc172c013309a1004cc0cac01330871004cc109c01330423004cc107c01330c87004cc03a4013300ed004cc1c34013304af004cc198401330627004cc0264022300bf0088c0164022303330088c2434022305810218402660e1a00998142802660506009980cd80266033a0099812d802661d860099875680266013206a68076c321c01db04250076c17fc01db04210076c0cb401db041d0076c016401db07910076c1e5c01db07b70682403a604b600e98141803a619fe00e98561803a60cc200e983cc803a6051600e9838683472008b04370022c36c4008b00570022c058c008b000f0022c2d8c008b02830022c0a14008b019f0022c364c008b05cb0022c066c008b019d0022c096c008b0a770022c39c4008b08710022c109c008b04230022c107c008b0c870022c1e3c008b04d10022c1a7c008b01810022c2efc008b041d0022c2b0c008b07690022c1084008b00bf0022c1094008b0ead03864003e00ae000f853b8003e1b62000f80b18003e1ce2000f82428003e0656000f813d8003e050a000f81418003e190e000f800780116022200458022803a61b7200e9871f803a6050e00e9809c803a602fa00e98579803a6140e00e9872c803a6076200e981e5803a6079a00e98134803a607a200e981ea803a607ae00e981e9803a601c600e98542803a601ba00e98502803a6144600e982e0803a6076e00e9812e803a60dde00e981e1803a612a600e98271803a612de00e982ca803a6047e00e98093803a613fa00e98417803a609ae00e98515803a60fde00e98482803a604e600e984ac803a606d600e980a4803a6165a00e9852a803a6084200e982fe803a604b200e9820e803a61ae600e983b8803a60c0a00e9857a803a6023600e983cb803a600ba00e982ff803a614c600e98032803a601b600e98500803a6154e00e98363803a611020674806ec0a1401bb0057006ec36e401bb0485006ec09ec01bb0db1006ec04e401bb0111006ec058c01bb0a07006ec038c01bb0a85006ec38fc01bb0e59006ec0ec401bb0a77006ec0a0c01bb0287006ec2bcc01bb017d006ec39c401bb0c87006ec1e3c01bb09f3006ec297401bb041d006ec010c01bb0421006ec109401bb0b2d006ec276c01bb04f3006ec12bc01bb0661006ec096401bb0627006ec2b2401bb0431006ec10cc01bb00dd0074c03a4160900e380be8038e04060b3a8022c015c008b000f0022c0444008b0db10022c058c008b027b0022c0a14008b04370022c075c008b02050022c2624008b06fd0022c1f9c008b0b510022c062c008b00150022c01f4008b00bb0022c0ec4008b090f0022402ee03ae00bb80b1802ee022200bb837e802ee131200bb8102802ee16a200bb80c5802ee1a3200bb80da802ee03d200bb80d6802ee036200bb843d802ee130a00bb82d1802ee133a00bb8099802ee0a6200bb80de8261a008b0e710022c015c008b0a770022c003c008b0db10022c058c008b04370022c0814008b07e70022c075c008b02850022c0444008b06fd0022c2624008b0b510022c062c008b027b0022c0054008b02830022c0cac008b007d0022c09b4008b04850022c2a14008b0c870022c2764008b08710022c1e3c008b041d0022c1084008b04590022c0cb4008b00590022c036c008b0b6f0022c010c008b00ef0022c02fc008b04270022c3464008b04610022c108c008b041f0022c0ec4008b02570022c2484008b01370022c1a74008b08ef0022c0114017704af005dc188c01770627005dc23440865004583c780116083a0045821080116084a004583a1801161c5a0045872280ab20087065d0021c22940559) (ReplayFast.packedGroup 3 0x19f0022c2684008b0b630022c20c4008b019b0022c058c008b027b0022c10dc008b01d70022c011401330099004fc04d4013f0eaf004fc31e4013f0943004fc217c013f0c49004fc040c013f090b004fc2214013f0501004fc0f3c013f03eb004fc137c18890099814180266050a0099800780266033e009985b1802661b620099802b8026602c60099821b80266008a009984ec802660f52009980cd80266033a0099812d8026614ee009987388026606560099813d80266190e009983c78026609a2009980c080266177e0099820e8026600b20099821080266017e00998212802660e1a00998269802660e620099815380266012a009983f080266013e03f68022c36c4008b04370022c075c008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x78f004fc1344013f09f5004fc16ac013f041d004fc03dc013f0421004fc1094013f070d004fc134c013f0b95004fc0264013f069f004fc05f4013f0917004fc1fbc013f0e41004fc2ad4013f0e57004fc133c013f0913004fc0174013f0459004fc01ac18dd0099875680266017a08f28022c36c4008b00570022c0a0c008b02850022c003c008b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3bf004fc067c013f09a1004fc0ef4013f0b63004fc29c4013f0e47004fc066c013f019d004fc096c013f032b004fc21c4013f0427004fc108c013f041f004fc321c013f) (ReplayFast.packedGroup 0 0x13f0283004fc0a14013f0287004fc2bcc013f))))))
def a5 : List (Nat × Nat) := [(7,0x1abc38a0d404881e408203e), (33,0x35783f81c009c02f815009e01c), (34,0x1abc38a0c004881e408203e), (76,0x6b132e95501980c804202000f206102f015009e03e01b808003e004), (79,0x38a0f107003541820b0057827011c079027810407c01c), (93,0x3e01e20e9072035019e0c906282bc13e091), (110,0x6af0e2835018209f04e02440f2041), (113,0xff07883501820af050027c108041), (118,0xd5e65c07003001740b604f026010004f022810407c038), (136,0x1b80da05d02bc15a0ab04f0274128091)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b81988046e0656011b86438046e1b5a011b804d8046e00be011b82f88046e00b6011b81408046e138a07708081c003c0207042b0081c10a4020704250081c17f4020702670081c36c4020700dd0081c058c020704210081c10740207078f0081c1e44020707410081c10dc020709930081c1864020708350081c10d4020702850081c1d4c02070a0b0081c0cac02070d6d0081c3214020707970081c3324020704bd0081c1af40207092b0081c3314020702450081c29b402070b690081c1824020706050081c2edc020708bf0081c37140207023f0081c0a0402070cb90081c24e4130900dd800780376085600dd821480376084a00dd821080376083a00dd83c780376066200dd83c8803761b6200dd83a080376086e00dd84c9803760c3200dd841a80376086a00dd8142803760ea600dd8505803760e1e00dd819580376050600dd8643803760bf600dd800480376009e00dd80748037600b600dd83da803760f6200dd806e8040e00c2010380318040e00ce010387308040e0f16010381be8040e0836010384198040e0206011b823e8046e0466011b808a8046e0c0e011b87318046e1c3a011b85098046e0202011b81c88046e0c0a011b84e28046e1c22011b81408046e16d2011b87078046e020e011b80448046e087e011b8008834fa022b0069008ac0184022b0435008ac10ac022b0429008ac1094022b0421008ac1074022b0791008ac17ec022b0009008ac0cc4022b0619008ac10dc022b0835008ac1c3c022b0283008ac321c022b0e15008ac0434022b083d008ac0414022b0b69008ac10fc022b0bb5008ac0044022b0245008ac3444022b008902b34040e0656010386438040e0662010381418040e001e010383878040e0856010382148040e084a010382108040e086a0103821b8040e083a010383c88040e0bf6010380278040e01d20103802d8040e00c2010381428040e0e82010386d88040e0c32010383a98040e141601038081804561cc6011580a28284a0207000f0081c040c022b0255008ac1944022b0331008ac10d4022b032b008ac321c022b042b008ac10a4022b0425008ac1084022b041d008ac1e44022b0283008ac1c3c022b0437008ac17ec022b004f008ac03a4022b07b5008ac0024022b07b1008ac1e2c022b041b008ac20cc022b005b008ac018c022b005f008ac0184022b0db1008ac380c022b0c85008ac1814022b0797008ac3244022b030f008ac32740ba50103821b8040e001e010383a98040e1332010381958040e190e010381988040e0506010383878040e0856010382148040e084a010382108040e086a0103820e8040e0f22010382fd8040e009e010380748040e00b60103802f8040e00c2010386d88040e0e82010384c98040e0c320103841a8040e050a010385b48040e0bf2010384908040e028a010383cb8040e1cc6010381878040e0136010387018040e0e7e06048074c003c01d3042b0074c10a401d304250074c17ec01d306190074c10dc01d308350074c09ec01d30db10074c257401d3075f0074c23b401d30e2b05b440376001e00dd821580376085200dd8212803760bfa00dd814180376065600dd838780376084200dd821a80376086e00dd820e803760f2200dd82fd80376009e00dd800480376066200dd86d8803760e8200dd84c980376050a00dd830c803760ea600dd850580376190e00dd802d803760f6a00dd83d88037600c600dd80328037600d200dd8035803760f1600dd820d80376106600dd870c803761c0600dd84e2803760c0e00dd81408383200af0425002bc36c400af095d002bc38140ebd004f80048013e0662004f820e8013e1b62004f86438013e049e004f80b28013e02ce004f802d8013e0f6a004f83d88013e0c0e004f83028013e0f16004f870e8013e083608328007c09ec001f02850007c0a0c001f0e710007c015c001f000f0027c094c009f00450027c2d9c009f08310027c013c01bb013f006ec014c01bb009f006ec067c01bb0a05006ec2dac01bb0a23006ec0f0401bb03c3006ec254c01bb04e3006ec34b401bb0127006ec130c01bb08a904174027e1b62009f85b38027e027e009f80298027e1cb2009f84188027e16b2009f871f8027e04a6009f80b18027e050a009f813a8027e1342009f84e18027e1372009f85868027e156a009f85108027e095a009f824f8027e1a52009f81dd8027e0e1a009f85a48027e0f42009f826b8027e07d604fe8029c2d9c00a708310029c2d6400a702530029c36c400a701630029c21c400a702850029c014400a704070029c397400a701950029c0e3c00a704b30029c1e7c00a702030029c109400a704330029c276c00a7062702574014616ce00518129801461342005184e18014601a60b5c8027c015c009f000f0027c39c4009f00450027c2d9c009f08310027c094c009f0db10027c058c009f08710027c109c009f04230027c107c009f02850027c0a0c009f078f0027c1074009f04210027c0144009f069f0027c0374009f019f0027c2684009f09c30027c2ad4009f05ab0027c013c08b1005182108014616ce005184188014604a60051843880146084e005186d88014600a2005380298027e08b2009f82308027e073e009f81c78027e16ee009f81be8027e1cb6009f80a18335a008b02530022c36c4008b01630022c21c4008b02850022c10dc008b01d70022c0454008b02050022c1044008b04cb0022c1bf4008b086b0022c1f9c008b09bf0022c2d44008b09bb0022c2d74008b01350022c078c008b078f0022c34ac0839000f802b8003e14ee000f86d88003e02c6000f87388003e04f6000f81428003e0506000f8007801160766004585b180116033e004581dd80116077e004581de801161062004584d080116008a009f86dc8027e050e009f87238027e14e2009f804f803a6074e00e98558803a60ce600e9843e803a606e200e98069803a61ac600e980be803a60fde00e98533803a614d200e9826b803a6160200e980ca803a610260a468069c05dc1375) (ReplayFast.packedGroup 3 0x999008dc36c4023700dd008dc058c0237041d008dc1e3c02370791008dc1d0402370993008dc186402370835008dc10d402370285008dc282c02370c87008dc1e5c0237011b0093c1944024f05f90093c095c024f08bf0093c001c024f023f0093c049c025307030094c13b402530c5b0094c26dc025302630094c1dc402530281054e4049e1b62012780b18049e106a0127820e8049e141601278093804a60ee201298536804a617aa012985db804a606e604d88093c2664024f01630093c264c024f0a0b0093c1294024f09c50093c0524024f014b0093c07c4024f08830093c0794024f01e70093c20bc024f09850093c3114024f04f90093c0dcc024f03e70093c068c024f051704c34046e061e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4250081c10840207041d0081c1e3c020706190081c10dc020708350081c0a14020707410081c1d4c02070a0b0081c0cac020705fd0081c332402070103035e4046e050a011b83a08046e0c32011b83a98046e1416011b80a28319a0207000f0081c10ac020704290081c1094020704210081c040c02370607008dc17f402370437008dc1d4c0237) (ReplayFast.packedGroup 1 0x2070db10081c003c020700dd0081c046c020702670081c058c0207042b0081c10a40207))))
def a6 : List (Nat × Nat) := [(7,0x6af0e282440f2041), (34,0x7141800af048810407e01c), (39,0xbf00cf06002c412204f022810407c038017807c03a004), (40,0xcbc0f107203041600af04f023808203f), (41,0xe2830415e0a004f024408203f), (43,0xcb80e406283001760ae0488210082031), (79,0x1c507c03901820af04e824408203f), (105,0x7703901820bb05802bc11c084), (110,0x1c506002b813c09c04881e408203e), (116,0xe283001600ae04881e4082031), (129,0x38a0e106002d813c09c04881e408203e), (138,0x357155038a141070030016e0ae056827812208d02080f806001d), (141,0x35707141e20e106002bc132091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b863c8052e0f2e014b84418052e0bfa014b80998052e0c0a014b80b18052e106a014b865f8052e1a3e014b86c98052e01a2014b82ff8052e065a01268099c08bc02670db10099c058c026704290099c1094026704210099c0cac02670c870099c091c026709c50099c03fc02670d130099c0a04026705f90099c0cbc026700590099c017c0fd90129806e804a6001e01298215804a6085201298212804a608420129820e804a60f22012986d8804a60e820129821b804a613260129830c804a6106a0129821a804a6050a012983a9804a61416012983a3804a60e1e01298195804a6050601298643804a60bf601298004804a60206012985d8804a601d2012985dc804a6021e012983cb804a60a0601298117804a60252013380998052e0c0e014b81978052e00b6014b83da8052e0f62014b802f8052e00ca014b80338052e00d2014b83c58052e0836014b84198052e0296014d830280536062a014d836e805360d02014d82ab805360ca2014d80198178a0297022f00a5c03fc029700f900a5c17e40297041700a5c026c0297000d0296404ce050601338195804ce001e01338387804ce085601338214804ce084a01338210804ce086a0133821b804ce02060133830c804ce106a01338142804ce0e82013386d8804ce0ea601338505804ce176201338087804ce0a060133820e804ce1772013383cb804ce0282013384c9804ce04f601338643804ce075601338704804ce0c0a013380998052e065a014b82ff8052e06fa014b80a48052e036a014b842b8052e00fa014b80c382bb20293042b00a4c10a40293042500a4c108402930b6900a4c17e4029305b700a4c0a04161101338141804ce065601338007804ce0e1e01338215804ce085201338212804ce08420133821a804ce086e01338081804ce0012013386d8804ce0e82013384c9804ce0c320133841a804ce083a01338142804ce0ea601338505804ce04f601338643804ce00b6013383da804ce0f6201338093804ce00c601338034804ce0f16013380da804ce10ae0133820d804ce00fa01338118804ce106601338747804ce09360133811d804ce0ece0133804481542025304210094c1074025307970094c10d4025307910094c17ec025300090094c10dc025302850094c321c025305fd0094c354c0253094b0094c100c0253005b0094c279c025302810094c0c8c025309c50094c1dcc0253008906194040e00120103820e8040e1b62010386438040e049e010380b28040e02ce010383038040e0c0a010381978040e062a0103802d8040e0f6a010383d88040e00c6010380328040e00ce010380348040e0f160103820d8040e10660103836e8040e01120103869f8040e0aa20103865b8040e15b20103824d8040e06060556806ec003c01bb042b006ec10a401bb0425006ec108401bb041d006ec1e4401bb0db1006ec1d0401bb0437006ec264c01bb0619006ec20d401bb0285006ec1d4c01bb0a0b006ec0cac01bb027b006ec321c01bb078f006ec0cc401bb00dd0081c058c020701030094c11f4025302330094c04a4026709330099c3454026701830099c054c0267008d0099c17fc026705010099c0724026700130099c0924026705430099c366402670281002c404a6001e0129830c804a6086e0129841a804a6190e01298142804a60e82012986d8804a60ea601298505804a601ba012980b1804a602060129823e804a6046601298215804a6085201298212804a608420129820e804a60f1e01298198804a6132601298195804a60bfa0129808d804a6025201338303804ce0266014983b8805260c0a0149802d80526062a014980328052600ce014982ad805260aaa014981248052604e20149828080526188a014981228052604da055e8099c321c02670db10099c003c026700dd0099c040c026702850099c1d04026707530099c18640267042b0099c10a4026704250099c1084026704370099c17f40267011b0099c04a4026708350099c282c026701630099c11f40267041d0099c1e3c026703310099c1e44026709930099c0cac0267027b0099c3494026709c50099c0a04026700590099c04cc02930b6900a4c0234029304d900a4c26340293021b00a4c085c0293037100a4c0dcc0293099d00a4c141c0293051700a4c068c130d01338033804ce085601338214804ce084a01338210804ce0c0e01338119804ce1b62013383a0804ce13260133830c804ce106a01338142804ce0ea601338505804ce020e013386cb804ce1b3a082e8094c0a14025307410094c1864025307530094c282c02530c670094c0404025304370094c20d4025301630094c11f4025309930094c36540253083d0094c2da402530d8f06164046e1b62011b80b18046e083a011b83c78046e106a011b85058046e0a42011b83cb8046e1296011b827a8046e1ada011b862d8046e045e011b83b881b5202070db10081c0374020701630081c003c0207042b0081c10a4020704250081c10840207041d0081c1e3c020703310081c1e44020707410081c10dc020709930081c1864020708350081c0a14020707530081c282c02070c870081c266402070b510081c046c020707970081c040c025301830094c054c025305ff0094c1404025300130094c0924025301290099c181c02670a6b0099c04cc0293025500a4c389c0293065100a4c1dc4029300070475404ce085601338214804ce084a01338210804ce0c0e013383a0804ce086e013384c9804ce0c32013383a9804ce065601338142804ce16d2013382fc804ce0266014983b8805260c0a0149818a81c62026703310099c321c026704a10099c271402670b830099c0a0402670061002c404a61b62012980b1804a6086e01298007804a6085601298214804a6084a01298210804a60e8201298142804a6198e01298302804a6024e012981fe80562024f0db10093c003c024f07410093c10dc024f09930093c10ac024f0c870093c2da4024f05f90093c16dc024f009b0093c0314024f00010093c0a040dc5) (ReplayFast.packedGroup 3 0xdd0099c0a140267000f0099c1d4c02670c570099c043c026708830099c08bc0267042b0099c10a4026704250099c10840267041d0099c186402670c790099c1e5c026707910099c1d04026709930099c10d402670a0b0099c1c3c0267032b0099c321c026705fd0099c252c0267013300a5c18140297014b00a6c181c029b077100a6c0cbc029b031500a6c2334029b005b00a6c1ed4029b078b00a6c018c029b006500a6c019c029b041b00a6c173c029b06cf00a6c20cc029b0cb7024d4052e001e014b82158052e0852014b82128052e0842014b81428052e0ea6014b830c8052e0e82014b86d88052e1416014b821b8052e1326014b820e8052e0f22014b806e8052e0252014b862b8052e021e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdd83a980376141600dd813d80376190e00dd806e804a60252013380b1804ce18ae0133863c804ce028201338087804ce0f2e01338441804ce045e013380998052e1266014b868a8052e02a6014b80c18052e00fa014b82808052e04da014b80da8052e14ca014b82fc8052e01aa014b804d8052e050206e28099c36c4026704370099c04a40267) (ReplayFast.packedGroup 1 0x3761b6200dd8007803760e8200dd821b80376132600dd830c80376106a00dd821580376085200dd821280376084200dd820e80376050a))))
def a7 : List (Nat × Nat) := [(110,0x71418009e04881e408203e), (129,0x5f80678300162091027811408203e01c00bc03e004), (141,0x2fc03901c00d406783141800af04f0270130091042010407c037), (147,0x7141900c005682440f204101f00f0052019), (164,0x35707141e20ee06402b415009103c80c0040019)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdd805980376006a00dd801c8322201b70af3006dc321c01b70281006dc088401b7022b006dc35dc00b90055800580156001e0055821580156050a0055814180156050e0055871980156175a05f88005c003c0017042b0005c10a4001704250005c10840017041d0005c0a14001707410005c36c4001706190005c1d4c00170a0b0005c09ec00170c870005c10dc001708350005c264c001700dd0005c26240017000b002ac094c00ab09dd002ac2d4400ab013b002ac04dc00ab0135002ac348400ab05fb002ac1bec00ab0797002ac1e3c00ab04bd002ac015c00ab037d002ac3b0400ab0055006dc181401b700db0074c052401d303a10074c04cc01d3012f0074c04b401d307850074c215c01d301a70074c15cc01d301510074c075401d309850074c057401d303ed00b94036e066200db81878036e06fa00db825e8036e085600db82148036e084a00db82fd8036e0ea600db821b8036e131200db82108036e0e8200db81958036e050600db86438036e0c0e00db818a8036e0e3200db83288036e0bf200db812b8036e118a00db801f8036e080200db81408036e01ee00db841b8036e05d600db840f8036e074a00db84c38036e034600db80908036e03aa00db82828036e0bc200db85c08036e07da0172801fc001c007f0c87001fc0184007f0067001fc1f2c007f0083045e4002e001e000b83a98002e086e000b806e8002e1312000b86d88002e0e82000b84c98002e0c32000b841a8002e0856000b82148002e084a000b82108002e083a000b81428002e1416000b83878002e0656000b813d8002e190e000b8005800fe049a003f80b1800fe002a003f868c800fe16a2003f82fe800fe0316003f83e1800fe00fa003f8196800fe0176003f85b4800fe0bf2003f8491800fe121e003f8490800fe0ea2003f83c7800fe026e003f8030800fe00be003f8033800fe0f2e003f8187800fe0136003f8657800fe0b0a003f8390800fe045e003f8441800fe0b66003f8119800fe0c0e003f82f4800fe0bba003f8520800fe10b2003f81898156a001700dd0005c003c001706190005c10dc001708350005c10d40017042b0005c10a4001704250005c10840017041d0005c0a14001707410005c36c4001707530005c282c0017032b0005c321c001705fb0005c00fc001701350005c243c00170d790005c2ec400170c5b0005c1824001701650005c1814001706070005c0cbc0017005b0005c019c001705e30005c1c74001709010005c31d40017000b04b5400fe001e003f8215800fe0852003f8212800fe0bf6003f806e800fe086e003f8210800fe083a003f8142800fe0e82003f86d8800fe0c32003f83a9800fe1416003f801f8036e01b600e9807480416020a012783cb8049e026e0a128082c003c020b042b0082c10a4020b04250082c1084020b041d0082c10d4020b032b0082c321c020b078f0082c0cc4020b005b0082c01a4020b0df90082c1e2c020b041b0082c017c020b00610082c1d4c020b04370082c0374020b09890082c1864020b08350082c0a14020b07410082c36c4020b0a0b0082c1c3c020b06150082c09ec020b030f0082c337c020b08330082c1c14020b01290082c1814020b00cd0082c203c020b06070082c371c020b01270082c0954020b06510082c38dc020b05d30082c08fc020b01330082c17fc020b06c90082c33dc020b066d0082c10fc020b00cf0082c0324020b06d50082c0414029706cd00a5c08ec02970e8f0281404ce030a013381d0804ce1b42013380ad8257a0253030f0094c10dc025304250094c1084025302850094c316c02530e090094c04ec025306070094c2e4c025305ff0094c06141d8100db801f8036e001e00db82158036e085200db82128036e084200db820e8036e0f1e00db81988036e0bf600db83a98036e086e00db806e8036e131200db830c8036e106a00db821a8036e050a00db83a08036e1b6200db85058036e0e1e00db81958036e190e00db81278036e02ca00db80b38036e00b600db83038036e0c0a00db80338036e00d200db80368036e1bf200db83c58036e083600db80668036e0f2e00db809b8036e1bca00db84b48036e115e00db86328036e179200db82ff8036e0e9e00db80448036e0afe00db85d381942019b03150066c321c019b03310066c016c019b00670066c0194019b005f0066c0184019b070f0066c0c3c019b0cdf0066c32f4019b083306ed400fe001e003f8215800fe0852003f8212800fe0842003f820e800fe0f1e003f806e800fe086e003f821a800fe050a003f83a0800fe1b62003f830c800fe0ea6003f8505800fe0656003f8141800fe0082003f801f80336026e0a12801fc003c007f042b001fc10a4007f0425001fc1084007f041d001fc17ec007f0283001fc0cac007f0435001fc1e3c007f0041001fc03a4007f0c87001fc0cc4007f005b001fc01a4007f0df9001fc1e2c007f041b001fc036c007f006b001fc0194007f005f001fc0184007f05fd001fc36c4007f0741001fc10dc007f0993001fc1864007f0835001fc0a14007f0753001fc282c007f0747001fc1c3c007f0615001fc1e5c007f030f001fc337c007f0833001fc385c007f09c5001fc384c007f0281001fc140c007f08ef001fc33b4007f0233001fc0334007f00c9001fc17a4007f07cb001fc0d14007f0471001fc0d64007f035b001fc16ec007f003f0094c09b402530245048e4010608560041821480106084a004182fe801060662004182fd8010608420041820e801061b620041864380106049e004180b28010602ce0041802d801060c0e00418302801060dee004180308010600ca004180338010600d20041803580106062a004182ed801060d5e00418463801061bf20041831a80106004a0041800380106117a004183c58010601060041820d801060f960041841980106063a0041856c8010201bb0437006ec003c01bb042b006ec10a401bb0425006ec186401bb0741006ec36c401bb00dd0094c094c0253079d0094c27040f3d) (ReplayFast.packedGroup 3 0x41d0074c1d4c01d3080b0074c1c3c01d306150074c0a0c01d30c870074c2da401d305f90074c1f5c01d30dad0074c205c01d308d50074c1b6401d305ff0074c00d401d30d890074c02d401d3030b0074c285c01d30c05017640376001e00dd821580376085200dd8212803760bfa00dd802a803760c0600dd82fd80376084200dd820e803760f2200dd8004803760f1e00dd8005803761afa00dd8579803761b6200dd80b480376050a00dd83a0803760c3200dd83a980376141600dd83a38037604f600dd864380376049600dd84ab8037614a600dd856f8037616d200dd830480376117e00dd818580376153e00dd800880376152a00dd813980376131e00dd8472803760d0600dd857c803761506))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe98005803a61afa00e9802a803a60c0600e986d8803a602d200e98142803a60e8200e9830c803a60ea600e98505803a6101600e98643803a613a600e98139803a6131e00e98074803de07fa00f78713803de1cce00f78122803de1b120da68074c1d0401d3098f0074c09cc01d3030f0074c002401d3042b0074c10a401d304250074c108401d3) (ReplayFast.packedGroup 1 0x3a6001e00e98215803a6085200e98212803a6084200e98303803a6083a00e983c7803a60bf6))))
def a8 : List (Nat × Nat) := [(5,0x1c506002440f2041), (31,0x141026811408203001680a403a014), (32,0x357030016c0b1057024409e04502080f807001d), (42,0x1c506782440f2041), (102,0x35715f838a0c002080f807003001680a403a019), (109,0x18d038a10107883381820b604f026010804f02080f8070030), (110,0x7142000b605702b413c09c04881e4082019), (116,0x38a10005702b015209c04881e408203e01b807c032016), (153,0x1c506f033c1760b7056827c134084)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10581958041604f60105807e80416020a012182728048615a20121826f8048604e2012180e48048607ba012181ec8048609de0121861f80486045e012183fb80486005e05588082c1d4c020b080b0082c1c3c020b032b0082c0a0c020b0c870082c0a04020b02270082c0884020b005d0082c2384020b0b110082c3624020b0dd10082c2e9c109d00fd8212803f6084200fd8303803f60c0a00fd818a803f6028600fd81c7803f61b6200fd80b4803f6141600fd8115803f609ca00fd8568803f609be00fd8138803f6039200fd82bb803f607ba00fd81ec803f609de00fd8091803f602da00fd861f803f604a200fd838e803f60fee00fd8026829ca0033000b000cc00e40033038f000cc003c00330055000cc180c0033042b000cc10a400330425000cc17ec00330421000cc107400330791000cc00240033078f000cc35f400330af3000cc36c400330169000cc1d4c0033080b000cc1d040033032b000cc09ec00330c87000cc1e5c003300e9000cc006401fb0607007ec03f4020b02550082c1944020b00070082c2c64020b039f0082c05d4020b01990082c3544020b01470082c3934020b0d890082c38c4020b005d0082c1e94020b0bf50082c318c020b003706a4403f6001e00fd8215803f6085200fd8212803f6084200fd800c803f60c0e00fd86d8803f6065600fd83a9803f6101600fd8005803f600aa00fd8579803f60c0600fd820e803f60f1e00fd83c8803f60f2e00fd8074803f6007200fd82fd803f6001200fd86be803f6050a00fd83a0803f60c3200fd8505803f604f600fd8643803f616d200fd82fc803f6013600fd8040803f60c0a00fd84e9803f6081e00fd8139803f6006a00fd86c4803f61c6200fd85d9803f600ba00fd85fa803f618c600fd801b83522006b0425001ac35f4006b0db1001ac05a4006b0421001ac1074006b0a0b001ac051c006b04a3001ac071c006b01c5001ac13bc006b09d1001ac2b4c006b022f001ac2254006b0d69001ac00d40ef50081818a81c6200330db1000cc0cac0033000f000cc10ac00330429000cc1d4c0033080b000cc002c00330055000cc2bcc00330603000cc109400330421000cc10740033078f000cc1e4400330797000cc03a4003305fb000cc002400330d7d000cc05a400330285000cc1d0400330619000cc282c0033027b000cc0a0c00330c87000cc294c00330b69000cc182400330a95000cc09cc0033098f000cc03f400330d89000cc38c40033005d000cc1e9400330bf5000cc2a1400330d49000cc353c003300190040c0204020b007f02ea403f6001e00fd83a0803f61b6200fd8142803f60c3200fd83a9803f6141600fd8005803f602d200fd8529803f616d200fd8195803f6085600fd8214803f6101600fd802a803f615e600fd8301803f6084a00fd8210803f6083a00fd83c7803f60f2200fd8074803f6152a00fd84c7803f604e600fd84ab803f60bf600fd8004803f61afa00fd813d803f6190e00fd80a3803f617c200fd86df803f61b4a00fd812f803f6180e00fd80d8803f600ba00fd846b803f604c200fd861e803f60c86076c8074c109401d305fb0074c002401d30d7d0074c321c01d302810074c088401d3022b0074c017401d30d890718400e6001e0039802a800e60c0600398215800e6085200398212800e60bf600398210800e6083a003983c8800e6001200398005800e61afa00398142800e60e82003986d8800e60c32003983a9800e614160039801c803a6028600e981cb803a6143600e98059803a60c0e00e9806e803a60c0a00e9818a803a601ee00e985b4803a601d200fd812b803f604e608f8807bc050c01ef03fd007bc03f401ef049103ae403a6001e00e98215803a6085200e98212803a6084200e98303803a60c0a00e9818a803a60bfa00e982fd803a6001600e986be803a600aa00e98301803a615e600e986d8803a602d200e98142803a60e8200e9830c803a60ea600e98505803a60c2a00e98306803a6065600e98141803a604ea00e98643803a616d200e982fc803a604ae00e98365803a611e200e9847c803a600ca00e982ff803a60cfe00e98067803a600ba00e98560825da01bb00b3006ec0a1401bb000f006ec186401bb0753006ec1d0401bb000b006ec050c01bb0db1006ec286c01bb042b006ec10a401bb0425006ec35f401bb0055006ec05a401bb0a0b006ec09ec01bb0da9006ec37bc01bb03fd0721402ce001600b381cb802ce028600b38007802ce085600b38214802ce084a00b38210802ce083a00b383c7802ce00aa00b38301802ce15e600b386d8802ce02d200b38142802ce0e8200b3830c802ce0ea600b38505802ce065600b3813d802ce14a600b386da802ce16d200b3807e802ce10f200b38286802ce09ee00b3811c802ce036200b3805980376152a00dd85ef80376186a00dd8139803760b7a0da28059c002c016701430059c0a140167000f0059c1d0401670db10059c1864016707530059c282c01670b690059c03f40167075d0059c08cc016706090059c10ac016704290059c1094016704210059c1074016707910059c17ec01670d7d0059c0154016706030059c2bcc0167080b0059c1c3c0167032b0059c321c016702810059c088401670da30059c2a6c01670d890059c033c016700a505d4400e6001e00398215800e6085200398212800e60bfa0039802a800e60c06003982fd800e608420039820e800e60f2200398004800e60f1e00398005800e61afa00398579800e61b62003980b4800e60c32003983a9800e60e8e003983a0800e606560039813d800e6050a00398141800e6190e003983cb800e6129600398187800e601b60039806e800e60c0e00398074800e60c0a0039818a800e60e3200398328800e6117e0039801f800e606160039854f800e600220039802e800e601ee00398139800e6131e00398472800e60d0600398541800e601660039801a800e600720c88807bc282c01ef0ad1007bc139401ef0271007bc09b401ef08bd007bc00bc0d61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc585b480316018a0121813980486131e01218589804860e36012182c880486020a012182de8048600ba012186a0833a2020b02730082c050c020b01690082c0a14020b022b0082c1234020b03e50082c0724020b05770082c2614020b04ef0082c048c020b01250082c0f84020b03df0082c3104020b03fb0082c0944162900c5800780316085600c586d8803160c3200c58142803160e8200c583a980316141600c5800580316003200c5805980316028600c5850d8031601ee00c582fc80316085200c5821280316084200c5806e803160c0a00c58062804160c0e0105818a8041616d20105801c8041609860105820e804160f22010583c7804161afa0105802a804160c06010585798041602d2) (ReplayFast.packedGroup 2 0x1980078006608560019821480066084a001982fd800660016001986be8006600aa001983018006615e60019821080066083a00198142800660e82001986d8800660c32001983a9800661416001981958006604f60019814180066190e001983c88006600120019801c80066003200b380a1802ce143600b380598031601ba00c5807b803160b32))))
def a9 : List (Nat × Nat) := [(12,0xe282b813c09c04881e408203e), (26,0xcb810007c03901c20d4066832018a0c105b82b815809c04c024410806e02c010407c00e), (64,0x3c812408203001680a403a019), (116,0xd8665c08083c41820ae027810407c03c01c007c03a019), (126,0x19701f00ee07203841a80cd06403141820b705702b015009e04e026412208402080f8078036), (130,0x197038a0f407883bc1d00e4070834019a0c105b82b81580a404f027013209101f00f006000e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf83c88003e0662000f800780066028a001981cc8006608ae001985568006610fe0019837480066048a001984ca800660032002184ae8008617ca002184738008606320021814080086150a0021864782c5200330167000cc327c003301f7000cc17fc00330919000cc1a1400330249000cc00dc0a99000f82128003e0842000f820e8003e0f1e000f81988003e086e000f81428003e1b62000f80eb8003e02ce000f837e8003e0226000f83c88003e0016000f81b48003e06c6000f835f8003e0872000f851d8003e1212000f82fd8003e086a000f81418003e0342000f82428003e0c4e000f82578003e0e22000f82248003e0902000f811a8003e1326000f81168003e190e000f82908003e0f2e000f81948003e061e000f85f28003e001e001985eb80066193e001980fb800660bfe001982738006600260019814080066043e001986f381002001f04210007c1074001f07970007c0ca4001f03310007c10dc001f02850007c36c4001f01d70007c059c001f06fd0007c044c001f07910007c17ec001f000b0007c0da4001f03630007c1afc001f04390007c189c001f02470007c0a0c001f01a10007c264c001f03650007c0d7c001f04350007c08dc001f0c870007c1ba4001f05fd0007c0e0c001f094b0007c1ffc001f0cc30007c2614001f00590007c07ac001f028102724002e1b62000b813d8002e001e000b82158002e0ea6000b82148002e084a000b80058006600420019800c800b604a6002d83ce800b61a42002d872881bea00430db10010c002c004301690010c0a140043000f0010c1d04004306190010c1d4c00430a0b0010c2684004308310010c38fc00430a490010c2da4004300d70010c15140043086b0010c063c17d9001980078006600aa001983018006615e6001986d8800660016001980b48006608560019821480066084a0019821080066050a001983a0800660c32001983a9800661416001981958006604f600198643800661afa001982fd8006600320021809f800861412002185c7800860166002183038008601360021812a8008607fa0021832880086018a00218302800860042002d81c7800b6005a003b8026800ee02f6003b833d800ee02ea003b838e800ee0bc6003b8033800ee0076005d802e8036e0f4a0c628026c321c009b0db10026c0cac009b000f0026c002c009b00550026c10ac009b04290026c1094009b0d7d0026c0064009b02850026c1d04009b06190026c1d4c009b0a0b0026c05a4009b013f0026c2824009b0b8f0026c02cc009b009b0026c0ff4009b02550026c1944009b04210026c0314009b06050026c0084009b002d0026c181c009b041d0026c20e4009b07910026c17ec009b06030026c2bcc009b080b0026c1c3c009b02830026c0a04009b02210026c0174009b0d890026c019c009b00bf0026c3694009b076f0026c033c1751002d8215800b60852002d8212800b60842002d8303800b6083a002d830c800b6050a002d83a0800b60ea6002d8505800b602d2002d809f800b61412002d841c800b60f22002d85c7800b60f2e002d811a800b6074e002d82fd800b60c06002d8579800b60e8e002d8387800b61c02002d8115800b615ca002d85fb800b6168e002d82ff800b60e3a002d8132800b60cde002d82f1800b604da002d8016801360076004d80268036e11a600db83aa8036e0d0e00db84598036e0c3a00db86fc8036e0fb200db800e811aa0043000f0010c10ac004304290010c1094004304210010c36c4004302850010c1d04004306190010c1d4c00430a0b0010c002c004300190010c05a40043013f0010c28240043009b0010c0314004306050010c0ff400430b8f0010c02cc004306070010c1074004308390010c1e44004307970010c08d4004305fb0010c35f4004300550010c180c00430af30010c202c0043032b0010c321c004305fd0010c036c00430021006ec00bc01bb0273006ec263c01bb0d890472400be02d2002f8272800be0eb2002f8136800be036a002f8138800be0d62002f83ae800be005e00dd811981c020043000f0010c10ac004304290010c1094004304210010c0a14004307410010c36c4004306190010c1d4c00430a0b0010c002c004301690010c04fc00430a090010c2e3c004300b30010c181c0043041d0010c20e4004307910010c1e5c004302350010c0e9c004305fb0010c015400430e010010c2fdc00430b470010c09940043066f0010c1b140043026d0010c00840d6100c5809f803161c4e00c5807f8031606de00c5851381d720137000f004dc10ac01370429004dc109401370421004dc107401370619004dc002c01370019004dc0a1401370741004dc36c401370753004dc282c01370169004dc04fc01370a09004dc2e3c01370797004dc0e9c01370d7d004dc015401370af3004dc0cac0137027b004dc321c01370b69004dc17e40137075b004dc026c018b022f0062c16e4018b040f0062c20ec018b09810062c20ac018b03750062c08e4018b06c10062c1524018b05bd0062c017c00b900b3809f802ce12ae00b386aa82baa0033000f000cc10ac00330429000cc1094003305fb000cc002c00330d7d000cc015400330603000cc2bcc00330db1000cc05a400330421000cc107400330285000cc1d0400330619000cc1d4c00330a0b000cc0cac0033027b000cc0a0c00330c87000cc1e3c003300190059c20e4016701390059c02b4016700c10059c295401670a1b0059c08bc016707970059c28c40167030f0059c00e4016706070059c02cc018b02550062c15d4018b01b50062c1944018b06050062c00fc018b005d0062c0a04018b0c630062c13a4018b003b0062c09c4117900b38007802ce085600b38214802ce084a00b38210802ce050a00b383a0802ce1b6200b3830c802ce0ea600b38505802ce001600b380b4802ce107200b3809c802ce007200b38303802ce083a00b3850d802ce0f2e00b385b4802ce0bf200b38423802ce01020604801cc13cc00730849001cc043416d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6fd0026c08d4009b0b8b0026c1484009b08710026c109c009b04230026c2dcc009b02830026c0684009b05e50026c08b4009b04850026c10d4009b000b0026c321c009b09ad0026c372c009b04390026c12a4009b07830026c189c009b09090026c12bc009b074d0026c1c44009b04250026c1124009b04210026c17ec009b075f0026c1204009b041d0026c1814009b005b0026c1e3c009b07910026c322c009b00610026c01a4009b0cdb040c400ee10e2003b8213800ee0846003b85b9800ee045a003b821b800ee086a003b86d8800ee190e003b8127800ee02ca003b858b800ee00b6003b8030800ee00c6003b8034800ee005a003b8212800ee0842003b8731800ee083a078e8016c08b4005b04230016c1cd4005b0a030016c0084005b045f0016c1074005b0dbb03c8400860cd600218334800860cce0021825780086083e0021875b800860f760021851f8008610660021822d8008608ba0021820d8008610de0786800cc01a400330437000cc10d400330283000cc109400330c4b000cc12f41a75000f81428003e06d2000f81b18003e0506000f80d08003e06ca000f82f28003e045a000f82428003e1016000f86d88003e086e000f80eb8003e086a000f80058003e190e000f80b38003e0d7e000f86a18003e0dfa000f821c8003e046a000f80898003e0c4e000f84848003e095e000f83a68003e0e22000f82128003e0892000f82108003e0bf6000f82408003e083a000f83c78003e1476) (ReplayFast.packedGroup 0 0x1dc0a1400770db1001dc10dc007701d7001dc00ec009b))))
def a10 : List (Nat × Nat) := [(5,0xe282440f2041), (7,0x35787141a80c806002b815209c048821408203e), (12,0x65c0e285041800b605702b015009e04c010407c030), (16,0x35897e825c0ac05402780c804f01f00c005e004), (22,0x1974c6c1c5097047815c0ac054027813808502780f8060020), (23,0x4001e20ee068032418a0c1050024407803701800bc05a029), (28,0x35707141a00b0056828012208e), (29,0xd5e1c5064030015c0ad0540278138098048821408203e), (89,0x6803141820ad04e8260122041), (98,0xf1068032418a0c1054827412208f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x439003fc0e7400ff0697003fc27c400ff0a29003fc14ec00ff0661003fc097c00ff03af003fc08ec00ff0679003fc10c400ff00f5003fc100c00ff0063003fc01a400ff00bf003fc154400ff0021003fc158400ff0563003fc01fc0561004d8210801360bf6004d820e801360c0a004d83c880136064e0102801bc003c006f003b001bc36c4006f0437001bc0a0c006f0285001bc0684006f0993001bc1794006f022d001bc0d74006f01d7001bc002c006f0871001bc00dc009b004d004dc109401370735004dc280c01370b5f004dc12bc0137066b004dc189c0137044b004dc10e40137005d004dc243401370c17004dc088c013703f3004dc17bc01370a87004dc14f401370987004dc13f401370985004dc083c0137097b004dc06a4013705a104cf4017610e2005d82138017614ae005d82118017616e6005d821a80176190e005d802d8017600c6005d80338017600d2005d80108017608be005d825a80176083a005d8303801760f22005d83cb80176147e005d818a801760e16005d85f1801760aa2005d82a780176001a005d865b8126a009b08710026c109c009b0a570026c108c009b0b730026c08b4009b04370026c10d4009b02850026c0a0c009b0c870026c1084009b05fb0026c1074009b06050026c181c009b07910026c1e5c009b032f0026c0c54009b00090026c040c009b07b10026c1ed4009b005b0026c2e2c009b078b0026c017c009b00630026c019c009b00690026c0504009b041b0026c20cc009b06e70026c332c009b00890026c32dc1a7d00378007800de007600378438800de084e00378211800de16e6003786d8800de086e00378141800de050a003780d0800de1326003781b4800de06ca003782f2800de06be003780eb800de086a00378005800de190e003780b2800de075600378617800de0dfa00378408800de0a7e0037826d800de02820037811a800de0492003780fe800de006e004d8212801360e6a004d85018013616be004d8257801360cc2004d8313801360872004d8218801361362004d81998013601ea004d810e8013600b2004d82198013601de004d85aa820a2006f0871001bc109c006f0423001bc2dcc006f05e5001bc08b4006f0435001bc0a14006f0283001bc1084006f05fb001bc1d7c006f041d001bc1e44006f0797001bc0134006f0333001bc1dfc006f0bd9001bc129c006f0431001bc189c006f0a3b001bc1f14006f0d07001bc00dc0a95004d821080136083a004d83c8801360bf6004d825e801360bca004d824280136086e004d821a80136050a004d814180136190e004d802d801361ae2004d80318013600d2004d805f8013606fa004d82a5801361112004d804480136010e004d869f80136047e004d82a08013604c6004d828480136078e004d856a801361a66004d86a48013615120c0e801dc0a1400770369001dc0d8c00770283001dc068400770365001dc17940077022d001dc0d7c00770485001dc190c00770983001dc36c400770437001dc075c00770435001dc002c00770c87001dc059c007706bf001dc3124007706fd001dc10e400770141001dc04f400770135001dc08d400770627001dc2424007704a9001dc12bc00770629001dc0ca40077074d001dc1c4400770425001dc112400770421001dc17ec00770481001dc107400770791001dc28ec00770be5001dc0eac00770811001dc136c00770cbb001dc07f400770d05001dc17f40077043b001dc2a2c00770333023b4003e045a000f86d88003e086e000f80eb8003e086a000f84388003e084e000f82118003e083e000f81428003e190e000f8007800ee0076004d8089801361ce6004d837e8013618e2004d81278013602ca004d809b80136162e004d85b98013600b6004d80308013600be004d803480136009a005d82108017608be005d8212801761bf2005d839a801761406005d83c480176095e005d8333801760cd6005d8330801761d6e005d85ca80176147e005d84198017608b6005d822e80176089e005d845a8017611320d268026c321c009b08710026c109c009b04230026c2c5c009b0b730026c016c009b00670026c0194009b005f0026c0184009b022d0026c0a0c009b041d0026c1814009b06070026c1e3c009b07970026c0c54009b030f0026c00fc009b0cbd0026c376c009b0bcb0026c22641a4d003b8007800ee0bca003b8116800ee086e003b821a800ee10e2003b8213800ee0846003b8141800ee190e003b801d80136009a005d858b8017614ae005d802a80176084a005d839a801761406005d80168017600b6005d81938017608b6005d825a801760f22005d801080176006e0dba8016c018c005b0069001640156190e00558210801560bf60055820e801560c0a00558303801560f1e005583c880156064e005583da8015600120055802d801560f620055870e801560f160055820d820ca009b0db10026c10dc009b02830026c0a14009b01a10026c264c009b05e50026c075c009b04350026c002c009b0c870026c0594009b0c850026c1bf4009b02350026c013400ab0735002ac280c00ab0b5f002ac12bc00ab066b002ac189c00ab044b002ac10e400ab09b1002ac11ec00ab0281002ac087400ab0223002ac09c400ab01f7002ac10cc00ab0783002ac10c400ab0441002ac2d5400ab0829002ac037c00ab00ef002ac03cc00ab056d002ac0c8400b1004d81428013606d2004d81b280136086e004d821a80136190e004d8212801360842004d82fd801360ebe004d820e801360c0a004d83c7801360f22004d8193801360662004d83da801361b06004d83d88013600b6004d8044801360f16004d8031801361cc2004d869f801360aa2004d820d801360e12004d8008801361066004d812480136092e004d8181812ea0077022d001dc10dc00770435001dc21c400770427001dc108c00770c87001dc2dcc0077003b0026c2c5c009b0a570026c016c009b00610026c018c009b00690026c00b4009b04250026c1084009b0e630026c10740f1d) (ReplayFast.packedGroup 3 0x167001bc1214006f0643001bc10dc006f01d7001bc002c006f0285001bc0a0c006f0c87001bc3894006f0521001bc3a14006f09ad001bc372c006f0a8f001bc10e4006f0893001bc1004006f0a3b001bc02d4006f0063001bc340c006f0685001bc17f4006f0c9f02ff4003e086e000f81428003e1b62000f8007800de006e003b8089800ee026a0c70801bc003c006f003b001bc0a14006f0363001bc0a0c006f01a1001bc1794006f022d001bc36c4006f0437001bc075c006f0435001bc002c006f0871001bc109c006f0423001bc321c006f0037003fc04f400ff0d79003fc2ec400ff0c71003fc302400ff0235003fc013400ff0425003fc1cd400ff0a03003fc2d7c00ff04af003fc189c00ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b801b800ee12ba003b8303800ee1936003b802d800ee00c2003b8031800ee00ce003b8731800ee0d0e003b803c800ee082a003b855e800ee0cfa003b854f800ee080e003b8138800ee0bda003b83f4800ee08720626801bc1094006f0421001bc1074006f0797001bc0ca4006f0435001bc1e44006f0009001bc1e3c006f0331001bc36c4006f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b80eb800ee086a003b8005800ee050a003b8141800ee190e003b8212800ee0842003b82fd800ee083a003b83c7800ee0f22003b83cb800ee0662003b8004800ee0652) (ReplayFast.packedGroup 0 0xee1b62003b80b3800ee086e))))))
def a11 : List (Nat × Nat) := [(7,0xd5e1c506a03201800ae048821408203e), (22,0xcba6360e2850415c0ac054027813808502780f8060020), (27,0xd5e65c0e2830015a0a904f0270130091042010407c02f), (29,0xd5e65c0e283201800ae0548278138098048821008203e), (38,0x63406783001620ae054027812204f022810407c004), (42,0x18d019e0c005702b015009e04e013c08a04101f00f0060004), (46,0x35887141980c806002b81580a804f02600c805402080f8078004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x585005ac3284016b0c8d005ac17a4016b0cdb005ac000c016b054b005ac117c0c0d004f84388013e084e004f82118013e16e6004f821b8013e106a004f86d88013e03ae004f821a8013e0016004f81428013e0506004f86438013e02ca004f8027802d608fa00b58290802d6021a00b586ae802d61d1600b585af802d60e9a00b5855b802d60fce00b58140802d6095e00b58330802d604e600b58100802d60c4e00b5833c802d6087200b58219802d6138e00b58218802d60f0600b58412802d601de00588027c0594009f08350027c099c009f09990027c26b4009f00db0027c10e4009f04070027c214c009f05b30027c07fc009f010d0027c189c009f09930027c28d4009f04b90027c171c009f064f0027c16dc009f036d0027c137c009f03d90027c079c0a61001784388005e084e001782118005e16e6001786d88005e086e001780eb8005e086a001780058005e050a001781418005e190e001782128005e0842001782fd8005e0ebe0017820e8005e0c0a001783c78005e0f22001783cb8005e0662001783da8005e00120017802d8005e0f62001780308005e00be001780318005e00ce001780348005e1b02001786e18005e0f16001783c68005e101e0017869d8005e0836001782618005e06fa001784198005e1922001780278005e016a0017823e8005e1c2a001781198005e0c0e001787318005e0e02001782f48005e0baa0017818a8005e00f20017803d8005e0d5a001781aa8005e153e0017800b8031e192600c780538031e1b1a05ec805ac0df4016b04c3005ac321c016b075f005ac0cc4016b05fb005ac10d4016b0437005ac370c016b030f005ac1084016b041d005ac0a0c016b0267005ac36cc016b0c9306f34013e0842004f83028013e086a004f83af8013e0bf6004f80048013e190e004f81988013e00b6004f80348013e101e004f821b8013e1b86004f80338013e00ca004f80308013e083a004f80058013e050a004f81418013e1b62004f813a8013e02ca004f8027802d60c0e00b583ef802d605f600b5803d802d6082a00b58356802d60cfa00b5859f802d60baa00b58649802d6004e00b58063802d6014e05688058c10dc0163000f0058c20d4016304850058c36c4016301d70058c10d40163000b0058c21c4016304270058c108c016302850058c321c016301670058c0374016302810058c02c4016b0c7f005ac308c016b0101005ac374c016b03b1005ac140c016b0257005ac16cc016b0107005ac0724016b0233005ac2c5c016b082f005ac1fa4016b0439005ac189c016b062b005ac12bc016b0457005ac02d401ef0725007bc1cf401ef0653007bc186c01ef00f3007bc100c01ef0915007bc367c0f2100f3821c803ce0c4e00f38257803ce0e4a00f3830d803ce0e8600f38140803ce090a00f38321803ce130600f38141803ce017e00f38077803ce0f5a00f3847b803ce091600f3804b803ce087600f38410803ce129200f3810d803ce0f8a00f381a1803ce0aa60892805ac1214016b0457005ac18a4016b0437005ac10d4016b0283005ac321c016b0425005ac2574016b0b19005ac1084016b05fb005ac3434016b041d005ac181c016b078f005ac1e44016b0009005ac362c016b008706c2402c61b6200b18142802c6086e00b180eb802c6001e00b180b3802c601ba00b18140802c6106a00b1821a802c6001600b18438802c6084e00b18211802c6083e00b18643802c6007600b1803f802c6016a00b18194802c60f2e00b18353802c60d3a00b1820e802c6122a00b1822f802c6080600b18004802c600c600b18034802c6017e00b18077802c60eaa00b186fc802c6016200f383c4803ce0a4200f38668803ce089e00f3862d803ce12b600f383d5803ce106600f383e7803ce183a0692805ac21c4016b0427005ac108c016b0db1005ac002c016b0437005ac003c016b0835005ac00ec016b007f005ac2c5c016b0285005ac075c016b0167005ac0374016b0281005ac321c016b00b5002c403760b9a00dd84c982712016b0871005ac109c016b0423005ac36c4016b000b005ac10dc016b000f005ac20d4016b003b005ac01fc016b0b17005ac059c016b01d7005ac10d4016b0285005ac321c016b00b5006ec245401bb0791006ec37b401bb0521006ec036c01bb0de9006ec101c01bb0a3b006ec264c01bb0439006ec08a4138900b58077802d600d200b58438802d6084e00b58211802d61b6200b58005802d6086e00b58007802d6106a00b5801d802d600fe00b5858b802d602ce00b580eb802d6086a00b5820f802d6050a00b58643802d6016a00dd820e8037608ba00dd822f803761bf200dd83c480376016200dd823e803760a4200dd862d8037612b600dd82e6803760fce00dd83e780376183a00dd81408037604e600dd8333803761c4600dd85ca80376106600dd87148113a016301670058c1214016306430058c260c016304370058c075c016304350058c0a1401630e850058c036c016304070058c264c016309c50058c0a04016302290058c0894016304390058c10ec016308930058c189c016309090058c033c016306450058c12bc016309490058c1c94016307430058c02c40de100db81428036e076200db83a68036e0b9a00db82578036e045200db821c8189a016b0063005ac36c4016b0167005ac10dc016b0835005ac075c016b0435005ac002c016b0871005ac109c016b0285005ac321c016b078f005ac1e5c016b0ded005ac326c016b0521005ac1f3c016b0725005ac1cf4016b0e85005ac264c016b0e7b005ac2714016b0229021c4026e10e2009b82138026e0846009b858b8026e086e009b821a8026e190e009b82108026e0e5a009b820e8026e0f1e009b83c88026e0f2e009b81948026e1936009b802d8026e0e7a009b80308375200ff0167003fc10dc00ff01d7003fc0a1400ff0e25003fc0dec00ff0521003fc26b400ff0439003fc189c00ff04af003fc1d3400ff07cf003fc16cc00ff01ff003fc20ec00ff0479003fc1aec1309) (ReplayFast.packedGroup 4 0x19c321c0067005b0019c01a4006700670019c0194006700630019c10dc006708350019c36c4006701d70019c10d40067000b0019c21c4006704270019c108c0067041f0019c0a14006702830019c08dc006707b50019c00240067080f0019c02d4006704390019c08a400670bd10019c10c4006707650019c031c006706710019c0d34006700710019c01dc0067007b0019c2de4006705d90019c1acc0067070b0019c0c04006700250019c00cc02030d3f0080c304c02030ca90080c1a1c0f5d00c780348031e001200c784078031e04ae00c782138031e084600c7820f8031e0f1200c780338031e00ca00c780318031e0e4a00c783a18031e0e7a00c783298031e0ba200c784508031e048a00c7800e8031e08c200c781c98031e018e0101869f804060aa20101865b80406093601018233804061066010182288040608de00f7819c803de06ae00f781ad803de08c600f78187816b2018f00090063c2b6c018f00890063c361c018f054b0063c008c08b100b58179802d60c4e00b5859e802d6095e00b583a1802d60e7a00b583e282f3a015f08710057c109c015f0a570057c321c015f04230057c2dcc015f0b170057c016c015f00690057c017c015f00610057c10dc015f04350057c0a0c015f078f0057c1e44015f07970057c2f34015f0c970057c1ed4015f030f0057c37ac015f0df50057c10b4015f073d0057c02bc016b0089005ac10f4016b))
def a12 : List (Nat × Nat) := [(11,0x6af32e07141800ae0540278138098048823808203e), (25,0x1abccba6352fc87141c80e10668300138091042010407c03c01c00c005e02d014809004401f), (39,0x1abccba1c506a03201800ad0540278138098048821008203e), (63,0x65d0e283c41900c005682a413c09c04c024411c078), (77,0x1974c681c506002b815809e04e026008203e), (87,0x65d2e807141c20c806002b81580a80508278138098048821008203e), (88,0x35787141a80c806002b815209e04e024408203e), (90,0x76a357997438a12e02780f806002f01680a404401f), (99,0xd606af32f1974c6a5f90e285041f20e4068033c19a09c04702100d404f01f00f007003001780b4052024011008003e012), (109,0x197438a0f1070835019e0cc06402c0108078), (110,0x10007883501a00cf06282c0152084), (121,0x357997438a14108083e01e20d405702700f0061027812407c020), (123,0x28211603980f0070036012007402e006)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x139837a804e6006201208097c0084025f049b0097c0d34025f0b790097c0c040bb1012d8216804b60e9a012d83e7804b60e7a012d821e804b61326012d82e8804b6003e012d800e804b60936012d83cc804b61066012d8183804b60616012d819d804b6067a012d819f804b61176012d85a1804b61096012d81378275a000700250001c000c0ab500c782108031e190e00c7802d8031e00d200c780338031e00ca00c780318031e086e00c7821a8031e10e200c781428031e050600c783da8031e001200c786688031e018e012d82a7804b60242012d865b804b6069a012d8038804b600f6012d85bc804b60bb2012d81808304a025301d70094c26640253014504334049e0c4e012784848049e016a012782578049e0c52012783c38049e0f9e012784818049e0e7a0127820d8049e10660e808039c21c400e704270039c108c00e7000f0039c02c400e700330039c026c00e70b170039c321c00e70a570039c016c00e700610039c013c00e704370039c20d400e704350039c002c00e702850039c0a0c00e70db10039c1e3c00e707910039c1ed400e700af0039c334400e700eb0039c117c00e705fb0039c181400e706070039c049400e704af0039c198400e70a3f0039c189c00e70d110039c374400e704390039c004c00e700730093c3074024f05830093c1164024f04070093c27a405b1012580348049600ca0125814180496085a0125839e80496087a012586e880496192a01258419804960f16041a8075c10d401d707910075c334401d7078f0075c02fc01d700690075c018c01d700610075c21c401d704270075c295c01d704230075c2c5c01d704370075c002c01d702830075c36c401d70c870075c34fc01d70df90075c370c01d700090075c08fc01d700110075c1e2c01d705510075c106c01d708330075c03ac024b04af0092c1984024b06270092c10e4024b01130092c101c024b01230092c1164024b09e90092c10c4024b00f50092c160c024b07ab030b4048e10e2012382138048e14ae012382118048e162e0123821b8048e086a012381428048e0506012382108048e00aa012383028048e0c0e0123803d80482022702850089c0a0c02270b5f0089c30740d2500eb8034803ae00c600eb821b803ae086a00eb83a6803ae0e7a00eb8659803ae093600eb8083803ae037600eb8181803ae0a3e00eb81248176a015f0db10057c10dc015f01d70057c10d4015f000b0057c2664015f01450057c320c015f08670057c10e4015f06270057c18ac015f04af0057c1c94015f073d06cd4026e009e009b821b8026e106a009b86d88026e03ae009b821a8026e0016009b84388026e084e009b81428026e190e009b80b28026e190a009b823e8026e0466009b80868026e0762009b83a68026e0b9a009b83f38026e095e009b83308026e0502009b81398026e0402009b83138026e0866009b821c8026e138e009b82188026e0f06009b86408026e01d6009b80778026e0806009b802c8026e1002009b818f8026e0ae2078e8027c10dc009f04350027c002c009f02850027c0a0c009f0db10027c09d4009f0c870027c1094009f04210027c17ec009f075f0027c1074009f06050027c1e3c009f07910027c0c9c009f03310027c0024009f005b0027c1ec4009f00630027c0194009f00670027c01a4009f006b0027c3604009f0dc30027c203c009f004f004dc015401370607004dc0c44013702f9004dc0bfc0137007b004dc1ab401370b3f004dc373c013706af004dc009c0137037d004dc11b4013708ab004dc0d5c08c5004f821b8013e106a004f86d88013e03ae004f81428013e190e004f80b28013e190a004f81d08013e08fa004f80868013e0762004f82e68013e0fce004f82d78013e0502004f81398013e049206908019c02c4006704370019c003c006708350019c36c4006701d70019c10d40067000b0019c21c4006704270019c108c006702830019c321c00670b730019c005c0067004f0019c2c5c00670a570019c026c0067005b0019c0194006700670019c01a4006700330057c1484015f00af0089c10740227045b0089c1174022708090089c32d40227045f0089c0404022700090089c02d4022707b50089c10e4022700c70089c048402270113055b4048615c20a1c8089c0d3c02270b790089c1c040227022f0089c08cc10c500c780048031e00d200c783a68031e0f9e00c783a18031e0e7a00c780638044e06960113806482842015f0c870057c21c4015f04270057c108c015f0b730057c016c015f00630057c017c015f04350057c1e3c015f07910057c1e5c015f0e350057c3344015f0c9b0057c2f2c015f0cd30057c10b4015f00090057c10f4015f08990426400ce016200338438800ce084e00338007800ce086e0033841a800ce002e00338027800ce14ae00338643800ce0846003385b9800ce162e0033802d800ce00d200338032800ce00be00338030800ce086a00338141800ce1b62003384cc800ce006600af83c7802be0f2200af83cb802be015e011383da8044e061e0113864d8044e085a011383a68044e087a0113864a8044e0b0a011383c58044e19420113820d8044e0a8e011384198044e04c60113825b8379a006700b10019c21c4006704270019c003c006704370019c20d4006700170019c013c00670a570019c321c006704230019c2dcc00670b170019c016c006700690019c019c006700650019c026c006704350019c002c0067041d0019c116c0067045d0019c202400670cb50019c117c006701010019c02d4006704390019c00cc022702690089c1f3c02270ae10437400ce050a0033801980ec2020308710080c109c0203041d0080c117c020304230080c116c02030c870080c2dcc0203005b0080c01a4020300670080c0194020300610080c10d40203041f0080c0a0c0203069f0080c1e1c020306a70080c201c02030cbd0080c106c02030df70080c20cc02030b930080c19b402030ddb0080c2de4020305590080c1cf4020304150080c1c5c194d) (ReplayFast.packedGroup 3 0xeb84c1803ae190e00eb821c803ae112600eb8162803ae0c4e00eb8647803ae110e00eb85ff82aaa018f04350063c1e44018f00090063c321c018f00630063c1d5401d500738058801ce10e200738213801ce001e00738019801ce01360073852b801ce08460073858b801ce009e0073811e801ce086e0073841a801ce1b62007380eb801ce086a00738005801ce083e00738142801ce05060073811b801ce190e0073802d801ce00c200738032801ce00ce00738034801ce00e600c7820e8031e08b600c7822e8031e101200c7865a8031e08be00c780938031e087200c780948031e018e012d834f804b60f0e012d820d804b60006012d8096804e60cce01398419804e6025e0139803d804e60d5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49821080126085200498242801260c860049821b80126190e004983a6801260f9e00498392801260e860049839e801261326004982228012601d60049800980126059200498544801260e4e004984f48012617fa02c08009c263400270c8f0009c1f44002704590009c09f4002700130024c1a140093004b0024403ae17ea00eb8140803ae0c0a) (ReplayFast.packedGroup 1 0x12617ea0049814080126086a004986688012610e200498213801260c0a0049822f801260012))))
def a13 : List (Nat × Nat) := [(1,0x9600f006002f016809003a00b), (9,0x65e31a84001fe0ee072035019e0b702f00f8078032010007c03a00e), (25,0x35787141a80c806002b813c09c04c024408203e), (36,0x1ac0d5e65d0e283c41c00d4064030016e0ae054021010207802080f8078032014007c03a014), (39,0xcb81c506a03201800ae0540278138099048821008203e), (57,0x35787141a80c806002b813c09c048810407c038), (77,0x38a0d4064030015c0ad0540278138099048821008203e), (87,0x1abccba5d00e283841a80c004f027013209102080f8078030), (99,0xcba5d00e285041c00d4064030015c0ac0540278138091047010407c02f), (128,0x65d2e887141800ae054027813809802080f8078030016809004401e), (137,0xd6265d2aa071423c0d406603200bc03e010007c03a00e), (144,0x1ac438a12e07c819007c03001780b405200e), (145,0x1ac4c681c509703e41800ae05602a013c09c02080f805e00e), (146,0x3581974ba01c50a0832015c0a802f013c07c03c01c00c005a029010007c03a012), (147,0xed46af32e974838a12e04f013c07c03001780b4052022), (148,0x3e41e20e106a033c132091), (151,0x6b12fd155025c12805602a013c04f02280f807003001780a4014004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf383cb803ce1c3e00f38024803ce086200f38219803ce019e00f38676803ce0e7a00f382c18198201d700ef0075c36c401d702850075c10dc01d701d70075c003c01d701670075c037401d702810075c00cc01d709890075c10d401d7000b0075c321c01d70dc70075c389401d7037b0075c02e401d701ef0075c0e6c01d709c70075c087401d706bf0075c215401d701170075c20ec01d700c70075c1fa401d7047b0075c246401d704070075c1f3c01d709350075c09cc01d701cf0075c2e1c01d703790075c141c01d704af0075c111c01d705170075c189c01d706010075c10c401d7064502194031e03f200c780ff80ec201730485005cc10e401730627005cc12bc01730457005cc10b4017300f3021e4022e086e008b80198022e1312008b81218022e001e008b841a8022e1b62008b80eb8022e086a008b80058022e0506008b86438022e084a008b82108022e0bf6008b820e8022e18c2008b83c78022e0f2e008b81988022e061e008b8045802e60ebe00b98302802e600b600b98030802e600be00b98033802e600d200b98036802e61bf200b983c5802e6083600b98058802e60c0e00b9818a802e6007e00b98001802e6018e00b98072802e6087200b98096802e6179600b98419802e6113200b985a2802e60c8e00b9805c803aa025b04250096c1084025b041d0096c1e3c025b03310096c321c025b075f0096c016c025b00670096c17ec025b06050096c0c54025b00030096c01a4025b00650096c017c025b00610096c1e5c025b030f0096c385c025b0b930096c376c025b05ff0096c1054025b0d5b0096c0614025b023f0096c08ec093900eb8187803ae084a00eb8210803ae083a00eb82fd803ae086e00eb821a803ae050a00eb8141803ae190e00eb8419803ae00e600eb860f803ae0c8e00eb8218803ae080e00eb812f803ae13d200eb8111803ae17f200eb86fd8359a01cb078f0072c0cc401cb0c870072c016c01cb00bf0072c019401cb00610072c1e5c01cb04850072c0a0c01cb06270072c28ec01cb00490072c115c01cb0cf906ed4031e050600c782128031e084200c7820e8031e0f1e00c783cb8031e061e00c780458031e0ebe00c783028031e066200c786438031e1b6200c7821b8031e03ae00c780078031e106a00c780198031e18c200c7802d8031e016200c783038031e007e00c782fd8031e086a00c780348031e1bf200c783c58031e083600c7802f8031e131200c7809d8031e1cfa00c786ee8031e050200c784198031e1cca00c784da8031e1732028c8058c10840163041d0058c17ec0163075f0058c10d40163078f0058c0cc401630c870058c36c4016304370058c075c016308350058c31840163005b0058c01a401630df90058c1e2c0163041b0058c03bc016300bf0058c01940163005f0058c0184016306050058c1e5c0163030f0058c090c0163000b0058c0a14016302830058c059401630dc70058c026c016304390058c26bc016309c70058c0874016302810058c10c4016304330058c01cc016306250058c033c01630bdd0058c192c01630e170058c33b4016306450058c130c016302f90058c01e401630d5b0058c392401630341069e4026e090a009b83218026e086e009b80058026e050a009b86d88026e0c4e009b80248026e08ae009b81408026e17ea009b807a83002011704250045c10840117041d0045c1e3c011703310045c1e5c01170db10045c10dc011701d70045c003c011708350045c00cc01170c610045c17ec011709890045c002c011702850045c321c011701670045c0374011702810045c01640117005f0045c02fc0117004b0045c248c0117095d0045c0ec401170dc70045c0dec011703d10045c0f54011703d30045c1f9c011702010045c022c0137039b004dc1a8c013706eb004dc1afc01370865004dc25340137022f004dc246401370d69004dc244401370379004dc097c0137023b004dc14140137016b048d4022e0662008b82428022e0c86008b821a8022e190e008b821c8022e1126008b83138022e095e008b822b8022e165e008b80548022e1af6008b83708022e012a02e88025c1094009704210025c10740097078f0025c0cc400970db10025c10dc009701d70025c20d400970c610025c321c009702850025c059c009700dd0025c0a04009700590025c03bc009700bf0025c01b4009700690025c019c009700610025c1e5c0097030f0025c17ec009702430025c10d40097000b0025c0a0c00970df90025c1e2c0097041b0025c012c011706070045c3764011700490045c10e4011709c70045c0874011704310045c10cc011706250045c033c01170d670045c12f4011700730045c192c01170ced0045c3374011702fb0045c19f40117008b004dc2a74013700e50656401ce179600738419801ce061608ba8025c1094009704210025c10740097078f0025c0cc400970db10025c10dc009701d70025c20d400970c610025c321c009702850025c059c009700dd0025c0a04009700590025c03bc009700bf0025c0184009707970025c090c009704350025c002c00970dc70025c0dec009700490025c10e4009701ef0025c0e6c009709c70025c0874009708550025c10c4009704330025c17fc009700cf0025c22b419e9004983c7801260662004983cb80126090a0049821b80126086a0049814180126190e00498179801260c4e0049851d80126167a004983148012608ae00498686801261a1e0049839180126010e0049866e8012619c20049861b833ba006704370019c003c006708350019c10d40067000b0019c21c4006704270019c108c006702850019c36c400670c870019c02c4006700330024c013c0093009b0024c2c5c00930a570024c01cc009303190024c0c7c009303270024c30340093045b0024c18140093078f0024c1e44009300af0024c10840093045f0024c002400930cd10024c031c009304030024c0a0400930bf50024c0124009704af0025c2a04009706270025c10cc009702010025c34d40025) (ReplayFast.packedGroup 3 0xf18640803c6065200f18078804fe0d3a013f8368804fe0e0e02968075c36c401d702850075c10dc01d701d70075c003c01d701670075c037401d702810075c022c01d700330075c262401d708350075c10d401d7000b0075c321c01d700ef0075c03ac027f0dd9009fc02e4027f09c7009fc0874027f0139009fc09a4027f07cf009fc24d4027f07e7009fc12bc027f0627009fc10c4027f0433009fc09cc1051013981cd804e603de01398142804e61326013981d8804e60fd2013980e0804e603ea013980ea804e6130a013980d4804e607c60139823f804e60a1e013981c48246a022f0269008bc1f3c022f09350414403ce190e00f38201803ce017e00f38030803ce086a00f38141803ce0f1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xeb80eb803ae086a00eb8005803ae10e200eb8213803ae084600eb820f803ae050a00eb8141803ae190e00eb80b3803ae01ba00eb8140803ae01d600f18201803c6124600f181d8803c616be00f183a6803c601b600f183f3803c6095e00f18330803c604e600f18100803c60c4e00f1821c803c6086600f184e3803c60f0600f18218803c600b2) (ReplayFast.packedGroup 0 0x3ae011600eb8019803ae001e00eb86d8803ae086e))))
def a14 : List (Nat × Nat) := [(25,0x1abc38a0d4064030015c09e04e024408203e), (36,0x3b51abcba01c50b004701c00c004e026010004101f00c005e01e), (37,0x1abccb81c506a030015c0a904f8270130091042010407c030), (57,0xd5e5d02bf15542380e003e808003a014), (69,0x357997038a0d4064030015c09c04c024408203e), (77,0x76a357974038a16008e03801800ad04e026012204101f00c005e01e), (88,0x1abcc681c506a030015c0ad054027c138098048821008203e), (92,0x357997438a14108083e01e20e006a032015c09c03c013c07c020), (99,0x3c41da0d4064031415a084), (114,0x76a357974038a0e0060027013004101f00e006002f014809003c00a), (117,0x35787141a80c806002b815209c04c024408203e), (121,0xd5e65d2e807141fc0fc0700300138098040010407c03c01c00c005e01e), (139,0x197438a17e072835010007f03e81b809e03e), (150,0x32e15501c00de06002b815009f04e026009e04502080f807002d), (156,0xe283e41e20e407003781a80d006783201600a904c0238108041)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15384368054e0b0a015383028054e0bea015384198054e15b2015382108054e0bba045880a7c108c029f041d00a7c116c029f080900a7c117c029f06cb02304052e111e014b84c88052e090a014b822b8052e084e014b82118052e0f2e014b85e58052e1d6e0e06804ec01a4013b0067004ec0194013b0871004ec109c013b0423004ec2dcc013b0435004ec107c013b0283004ec053c013b04af004ec19ac013b009d00a5c1e3c02970b9500a5c10740297045b00a5c20240297045d00a5c377c0297045f00a5c3aec029707c900a5c007c0de9009d80a7802760cc2009d805f8027610e2009d8213802760846009d85b980276086a009d814180276190e009d804e8052e080e014b849a8052e1c52014b83838052e0c220296804ec053c013b0661004ec090c013b005f004ec0194013b0067004ec01a4013b00bf004ec039c013b00ef004ec052c013b0871004ec109c013b0423004ec2c5c013b0b73004ec10dc013b0989004ec10d4013b0285004ec321c013b0993004ec0ec4013b0257004ec027402a7043300a9c052402a700a900a9c0fcc02a701fb00a9c27b402a709d700a9c1eac02a7098700a9c06e402a7061300a9c075402a700a300a9c29fc02a7058d00a9c16a402a7008700a9c09f41959009d8142802760762009d812b80276086e009d84c9802760cc2009d84c480276086a009d8672802761182009d80c4802760f9a009d804e8054e0862015385fc8054e13ae015384f58143a013b0c87004ec0a0c013b00bf004ec1c1c013b0679004ec19ac013b04af004ec039c013b006b004ec0184013b0871004ec109c013b0423004ec2dcc013b0583004ec029c013b07f5004ec1d5c013b0c4d004ec0cd4013b0459004ec027402a70a3d00a9c15bc02a7079700a9c1a2418a1014f81218053e00be014f80328053e00ce014f80348053e017e014f80738053e01de014f80a58053e00c2014f821b8053e1312014f84388053e084e014f81428053e085a014f83a68053e0f9e014f839e8053e087a014f812b8053e1326014f80a78054e0292015384f48054e07e6015384f68054e13ae0153847a8054e130e015381e78054e0372015381368054e03aa0153853f8054e07260153829a8054e1546015383c78054e1c96079680a7c21c4029f042700a7c108c029f0b1700a7c2dcc029f043700a7c2624029f08c100a7c053c02a7018900a9c1e3c02a7041d00a9c116c02a7045d00a9c117c02a708e90230405260862014980a4810ca029f006500a7c21c4029f042700a7c108c029f0b7300a7c10dc029f098900a7c321c029f0ce500a7c2304029f018900a7c053c02a7045f00a9c17ec02a7041d00a9c181c02a7060500a9c116402a7079700a9c387c02a7031500a9c33041bb5014f84388053e084e014f82118053e16e6014f86438053e029a014f820e8053e08b6014f822e8053e11d2046080a6c01ac029b006900a6c0194029b005f00a6c0184029b043500a6c109c029b079700a6c387c029b030f00a6c385c029b045900a6c2e4c1b91014b821a8052e050a014b81418052e043a014b81118052e0866014b82188052e0292014b812b8052e0962014b803a8052e0e9a014b85aa820a20293087100a4c109c0293042300a4c2c5c0293043500a4c107c0293028300a4c321c0293014900a5c1e3c0297069d00a5c10740297045b00a5c20240297045d00a5c117c0297014b00a6c1984029b0b9500a6c3aec029b0c4704934052e10e2014b82138052e0846014b858b8052e086a014b83928052e0e86014b839e8052e0ca6014b832e8052e11be0eb880a4c21c40293042700a4c108c02930b1700a4c2dcc0293043700a4c10d40293028300a4c321c0293014900a5c1984029700a900a5c029c029707ab00a5c16340297075700a5c021c18f50149821a805260c4a0149843880526084e014982118052616e601498141805260e4a014983a1805260e7a01498329805260cba0149864a805260d16014980a48052e08be014b820e8052e0c0e014b83028052e0f2e014b81878328a0293087100a4c109c0293042300a4c2c5c02930b7300a4c10d402930c8700a4c03cc02930de100a4c116c0293080900a4c11740293072900a4c2f740293000300a4c311c1355014786d88051e086e014780eb8051e086a014781428051e02ca014780638051e135e014784e38051e0fd20147823d8051e05020147810e8051e0f9e014781398051e095e014783138051e08660147808b810c20287087100a1c109c0287042300a1c03ac02870b7300a1c022c0287003300a1c10dc0287000b00a1c36c402870c8700a1c10e40287062700a1c12bc0287074d00a1c1f3c0287092300a1c264c0287014300a3c100c028f005b00a3c0a04028f05b7058b4050e001e014380198050e0116014380758050e01e2014382428050e00160143821c8050e0c4e0143822b8050e086a014382578050e0e4a0143830d8050e088a014386d88050e086e014383e78050e1326014383a68050e1246014382168050e087a014383938050e0e7a014384818050e10e2014382138050e08460143820f8050e0c56014383c48050e0c52014384848050e0852014384c48050e0c86014384c18050e190e014380328050e00d20143805f8050e0172014382db8050e1d060143809f8050e150a014384438050e1186014384538050e17fe014380c48050e04da014384988050e15460796809fc189c027f061b009fc321c027f058d009fc343c027f0563009fc028c027f04ab009fc025c0f2900f18438803c6084e00f18211803c616e600f1821b803c6131200f186d8803c603ae00f18005803c6190e00f1809d803c61b8e00f1858b803c614ae00f1802d803c601de00f18078804fe0452013f824a804fe152e013f8601804fe136a09a48078c121401e306430078c260c01e304370078c10d401e304390078c399401e306270078c242401e302810078c087c01e302250078c12bc01e308930078c10ec01e307250078c1d0c01e306330078c18840de1) (ReplayFast.packedGroup 3 0x9ed00a5c2fec0297014b00aac261c02ab03f500aac097c17e10153821b8054e1312015386728054e1182015380c48052a013b0437004ec2624013b0285004ec027402a7028100a9c2fd402a7043300a9c080402a70aa100a9c0ec402a7092900a9c339402a7025700a9c062402a7015300aac198402ab00f500aac10c402ab0bf900aac275c02ab09eb02874054e10e2015382138054e08460153858b8054e00ca015383a18054e0e7a015383298054e029e015383c78052e00ca014b80348052e10e2014b82138052e0846014b85b98052e086a014b864a8052e029e014b83c58052e0836014b83cb8052e00da014b802f8052e00c2014b81418052e190e014b80a58054e061e015386fb8054e1132))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc87004ec01a4013b00bf004ec03bc013b0147004ec2c5c013b009d009fc189c027f0909009fc18ac027f04af009fc18a4027f0457009fc1e24027f042d009fc1d34027f07cf009fc1c94027f0743009fc240c027f073d009fc3a0c027f0727009fc10f4027f0993009fc1114027f061b009fc04fc0297028100a5c054c02970a8900a5c27a40297) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x33004ec022c013b00eb004ec03c4013b0429004ec10dc013b0835004ec1214013b0db1004ec075c013b0435004ec002c013b0871004ec109c013b0423004ec107c013b) (ReplayFast.packedGroup 0 0x13b0143004ec003c013b))))))
def a15 : List (Nat × Nat) := [(78,0x6af0e285041a80c806002b8138098048810407c030), (120,0x1abccba1c507083501800ae054027c138098048821008203e), (161,0x35787141f00d4064030015c09c04c024408203e), (164,0xed66af32e87142fc17c0b004b825812808c03f81f80e006002b81580a804e026010004c02080f806001e), (166,0x1abccbc65d2e807142820e006002e816c0ae05602a013008001f00f0070030017808003a004), (167,0x6362e884a016c0ae05602a0092030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc87002bc015c027f0281009fc2fd4027f0893009fc3a84027f0201009fc2a84027f03b1009fc3a1c027f0457009fc221c027f0a7d009fc3a24027f01fb009fc2fa40099005782128015e08420057820e8015e0f22005780058015e0872005780198015e086e005780078015e106a005786d88015e03ae0057802b804fe027a013f85dc804fe1892013f80b2804fe0c0a013f819383a6200af0435002bc109400af05fb002bc108400af041d002bc1e4400af0009002bc002c00af0439002bc189c00af0629002bc28ec00af0033002bc003c00af0485002bc190c00af080b002bc10dc00af0285002bc0a0c00af0db1002bc321c00af0797002bc0ca400af0071002bc101c00af0ebd002bc018c00af0069002bc02fc00af00ef002bc1a1c00af008b002bc115c00af0aad002bc341400af0ceb002bc1bfc00af0e79002bc08fc00af05ed002bc01ec00af061d002bc0d1c00af07c5002bc17fc00af0553002bc0e8c00af0057009fc224c027f054b009fc061c027f024906d04022e050a008b873b83a1a00e304350038c109400e305fb0038c002400e306270038c12bc00e304210038c107400e30a3b0038c00cc00e3000f0038c10dc00e302850038c0a0c00e30c870038c0ec400e30abd0038c09a400e301030038c1f1400e30be50038c042400e303ab04a2400ce086e00338007800ce106a00338242800ce1b62003380eb800ce0066007184c4801c601160071809b801c6027e00718094801c6028e007180388052e17ea014b804b8052e080e014b84398052e0296015584ef805561512015584f68261a012f0285004bc0ec4012f074d004bc0464012f04af004bc10cc0c4d007180a3801c61b620071821b801c601160071809f801c60252007181ce801c6050a00718019801c6026e0071863f801c610e200718213801c61c360071852b801c608460071858b801c6001e007184c4801c6106a007184ff801c603ae0071821a801c6050600718643801c6080600718073801c601de0071804b801c6095e00718330801c60c4e007183e6801c60cf20071808b801c6080e00718439801c6119e007180a5801c613be00718219801c6130e007182fb801c613da0071832f801c6086200718635801c6111a0071803880556069e015581a8805560eae015583328055604c6015580538055604fa0155832a80a92022f04af008bc189c022f0c87008bc100c022f00ef008bc10dc022f0435008bc0a14022f03b1008bc2adc022f080d008bc0464022f0433008bc2d54022f011700aac1fc402ab043100aac09e40b890119810080466043a0aa0804bc321c012f0437004bc022c012f0285004bc36c4012f0033004bc04dc012f0c7f004bc21c4012f0427004bc386c012f0a57004bc100c012f00ef004bc02fc012f0147004bc04fc012f0129004bc003c012f0989004bc20d4012f09ff004bc1214012f01d7004bc10d4012f042d004bc1d34012f07cf004bc21dc012f043d004bc052c012f09df004bc261c012f0261004bc27b4012f0119004bc189c012f0457004bc2524012f0727004bc025c12490119809b80466086e0119843b804660e8601198392804660f9e011984c480466106a011984ff804661b62011980eb80466086a0119814180466190e01198219804660c4a0119832e80466132201198218804660d16011980a9804660e4e011984928046611ee011982458046604be011982258046604c60119846c8046608820119808c818b202a7048500a9c115c02a708dd03174052e1312014b841a8052e1326014b80eb8052e026e014b81428052e119e014b80ea8052e0252014b84ff8052e1c36014b810e8052e19ca014b84d18052e18be014b84c38052e18ba014b82ce8052e11b60c6880a3c36c4028f043700a3c022c028f013f00a3c04a4028f028500a3c00cc028f013700a3c31fc028f087100a3c109c028f0e1b00a3c295c028f042300a3c2c5c028f000f00a3c2624028f083500a3c27fc028f048500a3c075c028f043500a3c321c028f042500a3c1084028f05fb00a3c1074028f0c6100a3c181c028f060500a3c016c028f006900a3c3ac4028f014300a3c2fd4028f0a8900a3c10cc028f0a3b00a3c051c0297040700a5c277c029709ed04c34051e0c4e014782578051e050a014781d88051e157a014781348051e0f8a0de280a1c10940287042100a1c18140287060700a1c17ec0287087100a1c109c02870a5700a1c10d40287028300a1c3acc02870dfb00a1c377c1bc1013f8438804fe084e013f8211804fe1b62013f821b804fe0066013f8045804fe1c36013f858b804fe050a013f809b804fe18fe013f8007804fe1312013f841a804fe13fe013f8242804fe0c86013f84c1804fe03ae013f821a804fe0016013f820f804fe0872013f8313804fe1212013f8315804fe095e013f8314804fe0f12013f8216804fe013a013f83a6804fe0f9e013f8392804fe10ee013f821e804fe119e013f84c9804fe03aa013f8075804fe08ae013f830d804fe01e2013f809f8050e0502014382bd8221a027f04af009fc1cf4027f07cf009fc240c027f0871009fc109c027f0a57009fc10d4027f0c87009fc100c027f0069009fc02fc027f00a30741403c607b604de8051c12bc014704350051c1c9c01470c870051c20540147058d0051c025c014700a304a4403ae1bca0daa804ec21c4013b0427004ec295c013b0437004ec2624013b0835004ec36c4013b01d7004ec10d4013b000b004ec0a0c013b0c87004ec1094013b0421004ec17ec013b0c61004ec016c013b0069004ec3ac4013b0893004ec2fd4013b00cf07594022e0066008b80078022e086e008b84388022e084e008b82118022e1b62008b80458027601d6009d85b98027601e2009d80a180276013a013f8491804fe1002013f852b804fe0f1e013f83cb804fe135e013f8140838a2013b0143004ec21c4013b0427004ec108c013b00eb004ec2dcc013b0437004ec36c4013b0c87004ec0274027f0403009fc016c027f0281009fc26bc162d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x147802c8051e0e52014783db8051e00c60147805f8051e01de0147868b8051e06b2014783438051e0b12014782be8051e0c8a065a809fc075c027f0999009fc0504027f09c9009fc08a4027f01dd02754015e084a005782108015e083a005782fd8015e00660057821b8015e001e0057841a8015e1b62005780eb8015e086a005780058015e050a005786438015e0872005783138015e1476005782578015e00ae013f8487804fe18c2013f81d8804fe157a013f8134804fe0e0a013f83e2804fe17ca013f80b283aba00af000b002bc10e400af0627002bc12bc00af0425002bc00cc00af000f002bc121400af0643002bc260c00af0db1002bc10dc00af01d7002bc10d400af0285002bc0a0c00af) (ReplayFast.packedGroup 2 0x297016500a5c0424029703ab026d4051e1b62014781428051e086e014780eb8051e07620147808c8051e0866014785fa8051e06520147821a8051e1016014786c48051e04d2014786f08051e0012014781418051e190e0147855e8051e165e014780818051e138e014782188051e0666))))
def a16 : List (Nat × Nat) := [(25,0xd5e1c506a03201800ae04e024408203e), (43,0x1abccb81c507c03501900c0057024408203e), (56,0xed46af32e07141a80cc064030015c09102080f807001f), (69,0xe283e01e20e4070835019e0c804e8260122084), (75,0x197438a0f907883501a00cf066032010807e), (78,0x73f32e07141f00d406002fc15c0ac054028013e091042010407c03c), (81,0x70232e87142c00c004001840bc04902080f806001d), (117,0x1c5070834019a0c005882b815809f04e0264122084), (120,0x1f00e9072032018e0a8), (139,0x6b132e87141f20f106a03401980c806002e010808002f010407c030), (140,0x3fc1f20f1072834019e0c5), (159,0x3e41e20e106a033c13a091), (161,0x1abccb81c50a083f81bc0c806002b81580a8050027c11c084040010407c038), (163,0xed66b035797e038a0f907003501980c8060024410804101f00bc03e019), (165,0x1e20ec056829013a091), (169,0x6af0bf03901c008003f81f40c806002d015009e03e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1698211805a61d6e01698684805a60c1e016983e080b4a00470db10011c273c0047024f0011c095c004707250011c1d0c0047073d0011c008c0ca5016381118058e07e6077880b0c03bc02c3062500b0c264402c300bf00b0c1a2c02c3015d00b0c122c02c308f700b0c098c02c3044b00b0c18b40881015d8312805761322015d82428057608ae015d80a980576090606448011c01a4004700650011c36c4004704370011c101c004709930011c243c004702570011c04fc004702410011c075c004704350011c21c4004704270011c108c004702830011c08dc0047021d0011c273c004709790011c013400470b730011c3254004701610011c10c4004703330011c008c02b9016181f981de20047098d0011c01b4004700670011c0194004704270011c108c0047041d0011c11740047045b0011c20240047014f0011c117c004705d10011c1f4400470c8f0011c00740047027d0011c116400470c550011c1a340047002300b0c159402c3077502324057610e2015d8213805760846015d85b980576017e015d802f80576086a015d8643805760f16015d83cb805760f22015d820d805761732015d84a38057610660ea480adc36c402b7043700adc00cc02b7015700adc04fc02b7005700adc003c02b7083500adc075c02b7043500adc21c402b7042700adc0a1402b7028300adc321c02b703b100adc2d7c02b7074d00adc2adc02b7009700adc0f5402b703d700adc0f4c02b70bf500adc197402b7014b00adc056402b700ef00adc100c02b7024f00adc245402b709c700adc305c02b7005900adc2ee402b7032903cb40566095e015983138056616aa01598414805660aa6015982188056604fa0159811180566075e051080abc015c02af003300abc121402af064300abc260c02af043700abc10d402af000b00abc21c402af042700abc0a0c02af0db100abc321c02af043900abc189c02af04af00abc10b402af074d00abc1f3c02af072500abc10f402af010b00abc055c02b3013d00acc224402b30e9d00acc30c402b30c4900acc35e402b3043b00acc303402b3036100acc0ccc02b30c7d00acc016c02b3045700acc02fc02b30887047b4055e00660157802b8055e00160157821c8055e0c4e015782578055e0e9a015780858055e121e015783e78055e001e015782428055e0c86015784c18055e1b620157821b8055e03ae0157821a8055e050a015780458055e08ae015780388055e02ae0159814080566110e0159844e8056603c2015981d7805661696015980fd805660eee015981c5805660a6e01598239805660fc60afa80abc10e402af062700abc12bc02af043500abc121402af045700abc1c9c02af087100abc109c02af042300abc107c02af0c8700abc033c02af040300abc245402af0e9703c84033e087200cf83138033e095e00cf822b8033e0e4e00cf805f8033e19e200cf83538033e052200cf800481b9200e3071f0038c264c00e3010b0038c20d400e301d70038c059400e303ab0038c169c00e300c70038c16cc00e309190038c16dc00e304db0038c1efc00e30a350038c12e400e303870038c137c00e303d90038c03c400e303610038c0f3c00e3059b0038c196400e309870038c14c400e301cd0038c263400e308ff02934015e00660057821b8015e001e0057841a8015e090a005786d88015e03ae0057821a8015e050a005781418015e190e005782128015e0842005782fd8015e00ae0071809f801c600e200cf84c48033e121e00cf809a8033e18c200cf81d88033e189200cf81348033e07aa00cf81eb8033e07a600cf808c8033e0ebe00cf86f08033e029600cf83038033e065e00cf802d8033e1d6600cf84b58033e050200cf85448033e072600cf83f98033e0f4e00cf81d78033e177a05248038c015c00e300330038c003c00e30db10038c10dc00e301d70038c0a1400e300710067c101c019f09930067c051c019f00cf00abc04f418ed00cf82128033e084200cf83038033e065e00cf84ae8033e080e00cf821a8033e0bf600cf820e8033e0f2200cf80048033e1b6200cf821b8033e027e00cf82428033e101600cf81418033e190e00cf83cb8033e065200cf83da8033e00b600cf83d88033e1a0a00cf80318033e00d200cf805f8033e1d1a00cf83c58033e047600cf820d8033e106600cf80aa8033e1b1200cf82a78033e008e00cf86a48033e086600cf83138033e15f600cf82178033e086a00cf86438033e084a00cf82108033e083a00cf83c88033e001200cf83438033e072600cf81428033e050600cf837f8033e1cf200cf86738033e08aa00cf803d8033e06fa00cf81088033e1bc200cf83f58033e048a05668023c08fc008f04250023c1084008f06070023c0cbc008f05fb0023c321c008f00cf0023c32b4008f08890023c1dec008f027d0023c011c02af024900abc0e8c02af037d00b84055612ba0155864380556084a01558210805560c0e015581978055600b601558033805561b62015584c9805560bf6015580eb80556131a0155810e80556139e0155846080556030e015584bc8055602060155817d8314a028f016500a3c031c08f50071821a801c6084a007182fd801c608420071820e801c60f2200718004801c600ae00718019801c6086e00718007801c6106a007186d8801c603ae00718142801c6050600718643801c6076200718134801c607ae007181e9801c60232007186f0801c60296007184ae801c60c0e00718197801c600e2014783cb8051e027a014785dc8051e1892014783028051e009a014781938051e157a0147802d8051e00d20a1c8038c109400e304210038c36c400e300330038c0a1400e3000f0038c0ec400e303d70038c0f4c00e3014b0038c181c00e3032f0038c257400e304350038c10dc00e300570038c04fc00e3080b0038c075c00e301190038c362400e302690038c17ec00e30de10038c002400e30c870038c0ca400e3007100a3c10cc028f0bf500a3c051c02ab07f100aac100c02ab006900aac1c541959) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x24f0050c2dcc014300230050c1984014307cd0050c028402d3034f00b4c0d4402d3075700b4c15b402d3026300b4c09f402d3062d00b4c145402d3020b04c24028600d200a180338028600ca00a1821a80286084600a181418028601420169820e805a608ba0169822d805a608be016983b2805a6004201698338805a6003e06f48050c10d4014306790050c19ac014304af0050c10dc0143098d0050c09fc014300e70050c02fc014300630050c017c014302830050c1e5c01430a3f0050c1e4401430d2f0050c1624014301690050c0be4014302fd0050c2e6c014305490050c028402d7025f00b5c247c02d7020d00b5c145402d70e5f00b5c09f402d707a300b5c09dc0ad501698034805a600c6) (ReplayFast.packedGroup 2 0x1430db10050c00cc014301570050c056c014301630050c10c4014303330050c039c014302850050c10dc014301d70050c003c014304070050c264c014301470050c042c0143090f0050c095c0143013f0050c015c014308710050c109c014304230050c0a0c01430c870050c26340143021d0050c273c014308c10050c25e40143))))
def a17 : List (Nat × Nat) := [(17,0xed66b0357997438a14107f83e41a80cd06002b815809d04c024408203e), (35,0x197025c0b705702b013a07f02f013c08203e01c00c003600e), (43,0xd5e65c0e283501900c0057024408203e), (56,0xf807883901c00d406783341900c506002b815a09d04c024410804f), (80,0xed66af0e285041fe0d4064030015c098048820008203e), (103,0x1bb4cba5d20e285041f00e0057027813008003c013c07c020), (163,0x1f20f107703501a00c806282b4122084), (170,0xcb80ff07c83901a80cf066830016e0ae056024409e04502080f807001f), (171,0xd5e1c507c03501900c0057024408203e), (172,0x1ac42fc0f907a03c41d80d404e82000fe06402f015009e03e), (173,0xd5e1c506a03301900c0057024408203e), (174,0x35785f81c80e004001fc0fa064030015009e03e), (176,0x35785041e20e4070035019e0cd04602000fe07d03201780a804f024811407c020), (177,0xfd07c83c419a09d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3980b3800e6155a003983b5800e608fa0039869f800e6106600398083800e60022043e8019c075c006701650019c386c0067010d023e4008e086e002380078008e0c320023841a8008e1b62002383a08008e1326002382158008e0852002385b48008e03ae002381428008e1332002386428008e1ba6002380a28008e009e00238075824820003000b0000c10e4000306270000c003c0003042b0000c10a4000304250000c10840003041d0000c17ec000304370000c1864000308350000c2da4000307410000c1c3c0003080b0000c36c4000301d70000c10d4000302850000c0a0c00030c870000c1e5c000303290000c00040047090f0011c042c0047008b0011c1e44004700710011c2ab4004700090011c040c0047095d0011c181c004705030011c0cbc004707b50011c016c004707b10011c018c004700670011c1e2c00470d3f0011c15440047041b0011c0034004708330011c105c0047049b0011c03e400470cb70011c0c540c09000180078000608560001821480006084a0001821080006083a000183cb800060652000186d880006086e000183a0800061326000185b4800060c320001814280006190e000183c7800060662000180008008e1d7a0023802d8008e0502002382db825720003000f0000c10ac000304290000c1094000304210000c1074000307970000c1e3c0003030f0000c0cc4000303290000c002c000304390000c189c000305fb0000c17e400030b690000c1864000307410000c1c3c000306150000c36c4000304370000c075c000304350000c0a1400030c870000c01840003005f0000c01a400030cdf0000c0004004700230019c2574006706070019c375400670df90019c1e2c0067041b0019c0334006708330019c1814006707050019c2e4c006701670019c0374006702810019c338c00670c15066a4008e0856002382148008e084a002382108008e083a002383c78008e0f2e002380058008e08720023821b8008e0c320023841a8008e1b62002383a08008e1326002383878008e0c2a002380eb8008e086a002380b28008e0072002382d98008e0b6e002382908008e045e002381408008e1246002384368008e178e0023860a8008e0be600238240833b20003000f0000c10ac000304290000c1094000304210000c1074000307970000c0ca400030c870000c1e3c0003030f0000c17e40003005f0000c1614000302830000c161c000300610000c1c3c000304370000c10d4000302850000c36c4000300230000c2574000306070000c398c00030e650000c3764000306050000c0a040003000104654008e086e002384cc8008e0476002382158008e0852002382128008e08420023820e8008e0c320023841a8008e0e82002384c98008e16d2002380eb8008e086a002381428008e02ca002386e38008e0072002380638008e021a002382db8008e1296002380f28008e03ce0023828d8008e0bfa002383168008e0396002380db8008e130a002384c38008e042605308007c36c4001f04370007c075c001f02850007c003c004700330011c055c0047015b0011c101c004709930011c008c00af013d063b4008e1b62002380198008e02ae002380ad8008e02c6002381428008e086e002380eb8008e001e002382038008e1326002380a38008e121e0023809f8008e00ae002382428008e086a002384388008e084e002382118008e190e00238011802a601ea00a98218802a60c4e00a98257802a608ae00a98392802a60c3600a980b4802a6050200a9857d802a612f200a98054805be131a016f8460805be16e6016f818d805be065e016f8486805be08ba016f82fa805be0596016f8157805be030e016f8004805be15e202cc80b4c189c02d3043500b4c12bc02d3072500b4c186c02d3025700b4c194c02d3073d00b4c101c02d3087100b4c109c02d30c8700b4c100c02d3024f00b4c245402d309cd00b4c1e5c02d30e7b00b4c02f40b1100f58438803d6084e00f58199803d6025600f58140803d601ea01698330802a202570c870095c100c025700590095c24540257032903cb402a61b6200a9821b802a603ae00a98438802a6084e00a98211802a6190e00a984bc802a617b600a985b98016a00470db10011c00cc004701570011c056c004701630011c0a14004704370011c075c0047000f0011c101c004709930011c051c0047090f0011c095c0047013f0011c015c004704850011c190c004709830011c10d4004708710011c109c004704230011c107c004702830011c321c004700630011c01a4004700bf0011c008c015306270054c18ac015304af0054c115c015307250054c1d0c0153073d0054c194c015307270054c186c015300a10054c10740153045d0054c117c015309150054c1f14015301270054c116c015301670054c25e4015309cd0054c0a04015308f70054c3044083100a1831380286147600a183cb802861a0e07908011c36c4004700330011c055c0047015b0011c058c004702850011c10dc004701d70011c003c004704070011c264c004701470011c04fc004700570011c1214004704310011c028400470afb0011c03d4004706610011402861b6200a180198028602ae00a180ad8028602c600a1821880286066600a180778028601ce00a1805f8028600ce00a1803180286050a00a1821b8028603ae00a1800780286080e00a184c980286028e00a1808580286121e00a1809f8028600ae00a1821a8028610e200a1821380286084600a1814180286190e00a18050802a6086600a980b4802a60cc200a98054804ae0f56012b8635804ae088e012b80b5804ae069e012b803d804ae06a2012b83ab804ae0ada012b85a0804ae04fa012b841f804ae02da012b820e804ae08ba012b8210804ae08b2012b81d1804ae0cb2012b8095805be06fe016f848a805be0d66016f8124805c202db066900b6c209c17cd016b85aa8209202d3006300b4c101c02d3025700b4c10dc02d3043500b4c0a0c02d3072500b4c1d0c02d3065300b4c1ee402c1) (ReplayFast.packedGroup 3 0x425001cc10840073041d001cc1e3c00730331001cc17ec00730741001cc264c00730615001cc18340073070f001cc075c00730435001cc0a1400730283001cc01a40073006d001cc37e40073078b001cc106c00730039002bc262400af0c61002bc04dc00af09ff002bc31fc00af0921002bc027400af0605002bc010400af067f002bc0614179100398007800e6085600398214800e6084a00398210800e6083a003982fd800e600d20039821a800e6190e003986d8800e6086e003985b4800e60c320039841a800e6000200398011800e60066003984ae800e61bf2003983c5800e6083600398031800e60f1e00398005800e6087200398313800e60e1e00398405800e603ae00398027800e60f22))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23841a8008e16d2002386d88008e03ae002381428008e190e002383c78008e066200238011800e60066003984ae800e600720057802d8015e0806005781938015e0502005783028015e02ce00dc801cc003c0073042b001cc10a400730c87001cc36c400730437001cc2da400730619001cc20d400730001001cc008c00730033001cc25740073) (ReplayFast.packedGroup 1 0x8e0002002380078008e0856002382148008e084a002382108008e083a0023821b8008e0c32))))
def a18 : List (Nat × Nat) := [(0,0x38a0f806a03201800ae04c024408203e), (7,0x6af0e283501900c0057024408203e), (17,0x38a0f806a03201800ae04e024408203e), (25,0x3c41c00cf066830015a09c04c824411c020), (80,0x3b51abcba011e04f02600c2054027810407c004), (149,0xc6c14006002b8158098040010407c03c), (181,0xd6217e04001fc0fa06402f015009e03e), (182,0x1ac4ba011e04f026010805702780f8040004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f80058013e0872004f83138013e095e004f821a8013e0e4e004f86d88013e086e004f82028013e1326004f80eb8013e10e2004f82138013e190e004f80b38013e03e2004f82e18013e0fca004f81408013e0876004f80958013e017e08e2801cc10dc007304d5001cc20d400730db1001cc101400730993001cc0ff4007301d7001cc002c00730871001cc109c00730423001cc0a1400730c87001cc059400730e2b001cc2dcc00730b57001cc10ec00730581001cc0eb4007307e5001cc07a4007301ad001cc2614007301d5001cc06f4007303f1001cc0fb40073050b001cc225c0073038902f5400de0002003781fe800de086e00378002800de0046003784c4800de00160037821c800de09aa0037841a800de1b62003780eb800de086a00378141800de084a00378210800de00220037820e800de18c2003784ae800de0c0e0037851d800de0096012c8011c04ec1ac90011821b8004600020011826a80046106a001186d88004602ca00118715802c2000b04370002c0004000b04d50002c20d4000b02550002c10d4000b02830002c36c4000b0c870002c008c000b042b0002c1c3c000b06510002c10a4000b04250002c1084000b05fb0002c1074000b07970002c1e3c000b07910002c0ca4000b03310002c0024000b01030002c001400230e270008c38ac002302450008c2574002306070008c12ec00230025064c400160662000581948001608420005820e80016190e000583af8001619160005802d80016002200058002800de00c205e88011c002c004704390011c189c004704af0011c36c4004704370011c0004004704050011c264c004708710011c109c004704230011c321c0047000f0011c1c94004707430011c008c006f0b17001bc00dc0073012b001cc0a04007305c3001cc2dcc00730a57002d400de000200378005800de087200378313800de095e00378007800de0e4a003783a1800de004600378202800de1206003786d8800de086e003784c9800de07fa0037826a800de03ae0037821a800de050a00378077800de00720037862d800de006e0520801cc01a400730871001cc109c00730423001cc2c5c00730627001cc12bc0073073d001cc1c940073041f001cc18ac00730789001cc18a400730909001cc10d400730a57001cc3a0c007300390027c1074009f045d0027c116c009f0127022f400e610e200398213800e60846003985b9800e600c600398313800e6086a00398141800e6190e003983cb800e60f220039851d800e61bd6003983b1800e60aa20039864e83442006f0485001bc190c006f0983001bc10e4006f0909001bc0bc4006f0627001bc059c006f01f1001bc170c006f0bc5001bc2f04006f07e5001bc0a04006f044d001bc224c006f043b001bc032c006f062103784008e090a002383218008e1306002380058008e0872002384848008e0c4e0023821b8008e09aa0023841a8008e080a0023821a8008e10e2002382138008e0846002381428008e1b62002386438008e02ca002387158008e1aba002385b98008e0a42002386db8008e1b96002384498008e151e0023821d8008e0c42002383198008e0666002383788008e01de00588007c10dc001f04d50007c20d4001f0db10007c1014001f09930007c0ff4001f01d70007c10d4001f04250007c005c001f04210007c17ec001f01670007c07c4001f00ff0007c170c001f00370007c1074001f04fb0007c140c001f02810007c2574001f06070007c1e5c001f078f0007c1e44001f02710007c08cc001f04d90007c0ca4001f0bbb0007c08c4001f0317064c400061b620001821b8000603ae0001814280006001e000183a0800060c32000184c980006000200238011800e60072004f809e831da00730023001cc003c0073042b001cc10a400730425001cc108400730db1001cc0a1400730437001cc075c00730619001cc1d0400730993001cc000400730147001cc181c0073032f001cc25740073041d001cc20d4007305f9001cc2da40073070f001cc185400730435001cc0a0c00730c87001cc1e3c007300390027c2624009f0c610027c04dc009f09cb0027c31fc009f09210027c1814009f00410027c0614009f07f30027c08fc009f005b0027c1c74009f05ff0027c1094009f04210027c181c009f03150027c0cbc009f05fb0027c0194009f00670027c01a4009f006d0027c37e4009f05d10027c007c009f00030027c0074009f07f70027c1dd4009f09410205400e61b620039821b800e6000200398011800e6025200398007800e60c320039841a800e60e82003984c9800e6085600398214800e616d2003980eb800e6050a00398643800e6009e003980b3800e608f6003980e4811f20047000f0011c10ac004704290011c1094004704210011c36c4004702850011c10dc004701d70011c1864004707410011c264c004700010011c051c004706070011c0cbc0047095d0011c1074004705fb0011c17e400470b690011c1d1c0047070f0011c202c004704350011c0a0c00470c870011c1e5c004703290011c016c0047005f0011c018c004700690011c02fc00470b990011c37e40047078b0011c106c004708330011c1c1400470023001cc243c0073013f001cc1e4400730d53001cc340400730155001cc2bec00730d89001cc162400730d3f001cc011c1a91002380078008e0856002382148008e084a002382108008e083a002382fd8008e1b62002381428008e086e002380eb8008e0c32002383a08008e1326002380008008e028e002384ae8008e086a002383038008e065e002386438008e0f2e002381948008e00b6002380348008e1bf2002383c58008e0836002380308008e106a002383878008e0f1e002387318008e019a002384c48008e0c0a002380b38008e1bb201388000c003c0003042b0000c10a4000304250000c10dc000306190000c20d400030b690000c1c3c00030db10000c075c000304350000c0a0c000300010011c008c0073090f001cc04f400730bb9001cc31240099) (ReplayFast.packedGroup 4 0x39801b800e6085600398214800e6084a00398210800e6083a003983c7800e60662003983cb800e6061e003986d8800e6086e003980eb800e600020039826a800e6106a00398002800e618c2003982fd800e6080a0039830a800e60c1a0039812a800e60ca200398387800e607fa00398011800e613120039821a800e6001600398643800e602ca00398715800e60ebe00398302800e600b600398030800e600be00398032800e600d20039866f800e60ba6003986fc800e6047e003983c5800e6083600398419800e60e0a0039870b800e6101e00398099800e60bfe0039867b800e60cfe00398044800e60192003984c1800e6007205d6801bc0004006f03fd001bc10dc006f0005001bc008c006f0989001bc002c006f0439001bc189c006f04af001bc0bcc006f0405001bc0954006f0435001bc21c4006f0427001bc108c006f041f001bc0a0c006f0c87001bc1214006f0909001bc18ac006f0b3d001bc18a4006f0643001bc1e24006f0983001bc115c006f00370027c10a4009f07250027c1d0c009f09030027c1cf4009f06530027c1c9c009f061b0027c00e4009f0b170027c013c00af0b73002bc295c00af0b57002bc016c00af043b002bc01a400af00bf002bc3a0c00af0e7f002bc2b1c00af0281002bc2a1400af0ce5002bc22e400af0459002bc062400af0cfd002bc0a4c00af0291002bc2e7c00af028f002bc1f1412c9))
def a19 : List (Nat × Nat) := [(0,0xe283501900c0057024408203e), (2,0x7141f00d406002b813c09c04c024408203e), (7,0x357997038a0c906002b813c09c04c024408203e), (8,0x6af31a07141a80c005702b413e09c04c024408203e), (17,0x38a0e106a033c1980c904f8270130091), (27,0x1abc38a0f806a030015c09c04c024408203e), (28,0x7141f00d406002b815a09c04c024408203e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2b0008c26bc0023047b0008c2dcc002302810008c07dc002309850008c0694002301d50008c004400db042b0036c10a400db04250036c3aa400db04210036c17ec00db075f0036c018400db005f0036c019400db00690036c107400db0df90036c1e5c00db078f0036c1e2c00db03310036c106c00db0cdf0036c20cc00db0e170036c1adc00db06570036c261c00db01510036c06fc105d0011800080046080a001186d880046086e001184c980046000a001180eb8004602ca0011823d8004603ee001184c28004604d60011813880046135e001181408004610e2001182138004608460011826a80046106a001187158004616e60011830f8004610d2001180078004613120011814280046086a0011801b8004607fa0011814180046190e00118008801b6084a006d8038801b61002006d83cb801b60f1e006d8198801b600b2006d805f801b601ce006d8077801b60122006d801e801b600da00a581a480296096200a584838029605ba00a5805381d5a012303fd0048c0a0c012300910052c0d24014b04b10052c241c014b02c30052c029c0ead0091804580246095e00918330802460ce2009183138024608620091821980246014e0091806f81462011704050045c0954011702830045c1c94011706530045c0224011707270045c0294181d008981648022602ba02c68038c121400e306430038c260c00e30db10038c10dc00e304050038c264c00e301d70038c059400e3047b0038c07dc00e303fd0038c135400e308350038c261400e301a50038c075400e30b810038c26bc00e302810038c21c400e304270038c108c00e30e2b0038c2dcc00e3061f0038c21a400e304350038c0a0c00e30c870038c100c00e300650038c01a400e3006b0038c01c4011303330044c0cc4011308030044c10c40113029f0044c10640113078f0044c0a64011302890044c1a84011301330044c24240113008b0044c18cc011308330044c2dfc054500718643801c6086e007186d8801c6135e00718140801c6080600718032801c6080a007184c9801c603ae007180b2801c608f6007180fb801c6130a00718135801c604e200718438801c6084e00718211801c609aa0071841a801c61c56007185b9801c60c3e00718434801c6048600718141801c600e20089820e8022608b60089822f80226011600898044802460dea00918122802460cc60091832b81182011704230045c116c0117034d0045c0d4c011706f90045c1fe401170245032b4022610e20089821380226083a0089822f80226190e008982018022601ce008986d880226086e008980b28022609aa0089841a802261c560089821a8022608460089820f802261bc20089871080226010e00898257802260cc20089833880226172a008983138022608620089821980226014e0089806f81462010f0c870043c100c010f00ef0043c1214010f06430043c260c010f04050043c0954010f04350043c1c94010f06530043c01dc010f07270043c2294010f06df0043c10c4010f04190043c189c182100778427801de02ba07928038c321c00e304030038c039c00e303fd0038c0a0c00e307970038c1e3c00e300f30038c01b400e303490038c12c400e303510038c241c00e302dd0038c029c0911006d8077801b6017e006d821b801b6086a006d8643801b600da00718257801c60cc200718610801c60c4e00718048801c6010e00718218801c60866007183d58209200db00ef0036c02fc00db04850036c101400db02550036c1c9400db06530036c00e400db00570036c025400db00a501fb4015e08ae005781708015e111a02de801cc1974007308a501704003e1b62000f81428003e086a000f821b8003e0002000f82028003e09aa000f80028003e006e000f84388003e084e000f82118003e0506000f80038003e162e000f82908003e18b6000f86bc8003e001e00398215800e60e1e00398214800e6084a00548007c21c4001f04270007c108c001f0db10007c0a14001f04370007c0004001f04050007c1354001f00050007c001c001f0b170007c321c001f04350007c00dc001f05210007c316c001f0b730007c35e4001f005b0007c01a4001f00670007c0194001f00630007c0ff4001f02550007c107c001f02830007c003c00730039002bc107400af0cb5002bc117400af0809002bc116c00af045f002bc1e2400af0101002bc002400af0cd1002bc153c00af0cb7002bc015c00db073d0036c01ec0241005786438015e086a005786688015e10e2005782138015e08460057858b8015e16e60057802d8015e00c6005780048015e0aa2005783da8015e083e0057802b801b608a2006d834e801b61066006d80068126a00af0435002bc321c00af0871002bc109c00af0423002bc2dcc00af07b5002bc016c00af0069002bc017c00af0061002bc10dc00af0285002bc0a0c00af0e1d002bc20cc00af044f002bc0c3c00af003f002bc194c00af0e3b002bc01dc004100398438800e6084e00398211800e6162e00398643800e600b600398031800e600c20039826a800e604aa0039821a800e60f2e003983c7800e60f220039871a800e6193600398668800e6179600398329800e619a60039845a800e600120842801bc07b4006f0835001bc264c006f01d7001bc2664006f0229001bc18e4006f09ef001bc077c006f063d001bc14bc006f011d001bc047c006f0579001bc13e4006f0985001bc2fcc006f01cb001bc069c006f03eb001bc2ef4006f051f04174001e02ca000786ae8001e135a05208002c10dc000b00010002c1354000b08350002c0ff4000b04050002c0954000b0db10002c075c000b04350002c002c000b0c870002c10e4000b00050003c008c000f00370003c10ac000f06150003c1c3c000f06510003c10a4000f04250003c1084000f05fb0003c1074000f0c610003c1e5c000f078f0003c0c3c000f03310003c00e4000f095d0003c181c000f005b0003c001c00af0061002bc01a400af063f002bc2f1c00af0c150027c1c1419a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b80078012e1312004b86d88012e050a004b821a8012e0002004b82028012e09aa004b80028012e006e004b841a8012e04aa004b80eb8012e0016004b81418012e190e004b82128012e12ba004b82108012e0bf6004b8025801b6083a006d8630801b60c0a006d8303801b60f2e006d83c7801b600b6006d818a801b6025a006d8187801b600c2006d8034801b6007e006d86fc801b60f16006d820d801b61066006d8039801b6066e006d817b801b6061a006d836d801b606a2006d835580cd2002304370008c003c002309890008c0014002300010008c1354002308350008c36c4002304050008c264c002301d70008c10d4002308710008c109c002304230008c0a1400230c870008c05940023) (ReplayFast.packedGroup 2 0xdb01ed0036c20d400db09930036c075c00db01670036c03fc00db09c70036c11ec00db0b650036c140c00db05070036c0f9c00db03e90036c136400db01d50036c0dc400db01a30036c145c130d004b84388012e084e004b82118012e0022004b858b8012e086e))))
def a20 : List (Nat × Nat) := [(2,0x38a0f806a030015c09c04c024408203e), (3,0xf907883901a80cf062830015a09e04e0260122084), (7,0x38a0d406002b813c09c04c024408203e), (8,0x38a0d406002b815a09c04c024408203e), (27,0x3e41e20e4070835019e0c9062824410804f), (28,0x35783f81c00ae02f815009e02e), (37,0x1abccb81c506a030015c09c04c024408203e), (39,0x7402aa04b81c80e0032018009e03e01800bc05a004), (43,0x1bb42fc0fe07e03901c00ae04001980c806002f013c07c02e), (54,0x3e41e20e407003781a80cf066032418a0ac0548270122084), (59,0x6af2aa85f81fc0fc0720380100064030015009e03e), (67,0x6b03579974aaa1c507f03f01c00c906002000dc06402080f8070030), (68,0xd5e17e07f03f01c80e005402000c806002a013c07c028), (69,0xd606af32e87142fc16007f03f01c00c905402000c804f01f00a004001d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x627000fc2acc0865001183218004613060011821a8004610e2001182138004608460011820f80046190e0011821d80046019e0011819980162001f00010007c1014001f0db10007c0594001f04370007c075c001f09930007c0a14001f04d50007c20d4001f00050007c0424001f05030007c06d4001f04fb0007c07dc001f09850007c1724001f02810007c215c001f02310007c08bc001f0d5d0007c0504001f08710007c109c001f04230007c38ac001f0b730007c3abc001f03ab0007c10d4001f02830007c321c001f04250007c3aa4001f04210007c17ec001f075f0007c017c001f00650007c01a4001f041d0007c1814001f0df90007c1e5c001f07910007c1e2c001f06410007c0024001f041b0007c3414001f0e8d0007c20cc001f04c30007c08ec001f000d0007c3a44001f06d70007c01f4001f0245032b400160002000581fe8001609aa000582028001604aa0005821b80016086a0005843880016084e0005821180016050a00058141800161b620005864380016000a000f801b8003e001e001184c4800460022001f858b8007e00da001f85b98007e14ae001f802d8007e003e00258215800960ca20025821480096084a0025821080096083a00258302800960c0e002583cb800960f1e00258187800fa003f0871000fc109c003f0423000fc0044003f0b17000fc321c003f0db1000fc0a14003f0437000fc0004003f0405000fc1354003f03fd000fc0014003f0435000fc00dc003f000f000fc2624003f006d000fc295c003f0b73000fc016c003f0067000fc0194003f0061000fc0954003f0283000fc012c003f001f0012c117c004b041d0012c1814004b06070012c1e5c004b078f0012c0c54004b030f0012c32f4004b003f0012c194c004b02db0012c1a64004b0ddb0012c19b4004b02fb0012c33e4004b0d3d0012c1f2c004b00b706104007e0096001f82428007e10e2001f82138007e0846001f80088007e162e001f86438007e1b62001f81428007e086e001f80008007e080a001f826a8007e07fa001f80028007e086a001f801b8007e001e001f84c48007e00da001f852b8007e16e6001f802d8007e00d6001f80348007e00ce001f80328007e0486001f80f68007e1326001f812a8007e03ae001f80058007e0506001f80388007e083a001f822e8007e1012001f822d8007e0842001f803c8007e0036001f85448007a00370423000dc116c0037041d000dc37e400370275000dc088c003704fd000dc09c40037097b000dc07cc0037067d000dc1574003707f9000dc118400370985000dc00940037034d000dc006c0063026b0018c3784006306350018c1324006308fd02344007e10e2001f82138007e0846001f858b8007e190e001f852b8007e16e6001f802d8007e00d2001f80338007e00ca001f81fe8007e0506001f80188007e003e0091825880246184a0dde800fc10d4003f0283000fc3784003f0091000fc378c003f073d000fc1bd4003f001f075d4024610e2009182138024608460091820f80246172a0086803cc264c00f30c87003cc087400f30ce5003cc13f400f30459003cc09c40fa500318438800c6084e00318211800c6162e00318643800c614ae003185b9800c600b600318077800c601ce0031805f800c600d200318033800c600ca0031802f800c6006200798258801e60e86007980a4801e60c4e04ae8018c10d4006302830018c3784006300790018c378c0063073d0018c1ab4006306f50018c00c402410079821a801e61bc200798438801e6084e00798211801e6083e007986fc801e60f1200798043801e60cce00798330801e6024200798419801e60e46007986108113a00e308710038c109c00e304230038c004400e30b170038c321c00e30db10038c0a1400e304370038c000400e304050038c135400e303fd0038c001400e304350038c00dc00e3000f0038c262400e3006d0038c295c00e30b730038c016c00e300690038c37e400e3004b0038c121400e3006b0038c07b400e308350038c264c00e301d70038c002c00e302830038c1e5c00e3078f0038c1e2c00e3030f0038c37dc00e3041b0038c20cc00e30071003cc01e4012302810048c13f4012300910052c25ec014b01f30052c2614014b01a50052c2fbc014b01d50052c261c014b03c50052c0f24014b01bf0052c1034014b08570052c1164014b05790052c2e4c014b0dc90052c097c014b02f90390402461b62009180eb8024603da009184c98024605020091827e802461312009182838024615120091826e802461182009186058024607ce009181f480246130e009180ea802460a2e009180988316200f30071003cc321c00f30871003cc109c00f30423003cc2dcc00f30b17003cc295c00f3005b003cc1e5c00f3078f003cc37dc00f30069003cc10d400f30df9003cc1e2c00f3041b003cc20cc00f3030f003cc10dc00f30989003cc07b400f30405003cc264c00f300790048c088c012304fd0048c25ec012301f30048c2614012301a50048c2fbc012301d50048c261c012303c50048c0f24012302610048c1034012304590048c053401230b930048c0bd401230ca50303401e610e200798213801e608460079858b801e6190e0079852b801e616e60079802d801e6017e00798121801e600c200798024801e60f1e007983cb801e601ce0079821b801e61312007984c9801e6050600798218801e601e60079810e801e611820079827e801e619ca007980c4801e604e20079822c801e6029a00798326801e60b060cf28038c321c00e308710038c109c00e304230038c2dcc00e30b170038c295c00e3005b0038c1e5c00e3078f0038c37dc00e300690038c10d400e30df90038c1e2c00e3041b0038c20cc00e3030f0038c019c00e300650038c017c00e300610038c095400e304370038c0a1400e302830038c108400e30e170038c181400e306070038c1adc00e303150038c000c00e3003f0038c376c00e3066d0038c194c00e300790038c356c00e30d3d0038c0d040bed) (ReplayFast.packedGroup 3 0xc87000fc017c003f00bf000fc007c00630641070540096086a002583c88009619a2002583cb80096090a002581358009604620025843880096084e002582118009616e60025826a80096080a0025821b800960506002586438009608060025802f8009600c6002580328009600d60025805f8009601de00258320800961c160025800f8009608be002582fd80096199e00258302800960d6a0025832b8009616f2002581c480096048a0025802b800960d720025837a800961a120458800fc3344003f0c87000fc02fc003f07ab000fc03bc003f0063000fc017c003f0285000fc0a0c003f0009000fc3a34003f000d000fc126c003f073d000fc0bf4003f007b000fc12bc003f0ae1000fc1524003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xccf001ec346c007b06b5001ec0e4c007b0657001ec0e24007b038b001ec0e04007b0493001ec1ae4007b0951001ec0de4007b0523001ec0754007b0537001ec265c0bbd0031821a800c619a200318643800c6007a00318004800c6003e0031802c800c6064600318199800c60ee600318428800c6058600318006800c60fbe049a800fc10d4003f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x797001ec21c4007b0427001ec108c007b0b73001ec0eac007b0437001ec10d4007b0283001ec321c007b005f001ec018c007b006b001ec02fc007b0641001ec382c007b) (ReplayFast.packedGroup 0 0x1ec1e44007b))))))
def a21 : List (Nat × Nat) := [(2,0x1c506a030015c09c04c024408203e), (7,0x1abccb81c506a030015c0ad04c024408203e), (8,0x1bb4cba1c507e03e01c00c0057027813008003c010407c038), (13,0x1abcc6c5d109b04b825812807f03f41f20f107703a01c80d005401e009e04802280f807803801800bc05a024), (15,0x1abccba5d00e285041fc0f9070035018008002080f807002f00f8064014008), (18,0x1abccba5d00e283f81f80f9077039c1c00d806a03241800b005702b415009e04e826011608002080f8060008), (24,0xd5e65d2e807141fc0fc07c83801a80cc06002a010004101f00e006202f00f8064014008), (30,0x3579974ba01c50a083f81f20ee07383801b00d4068032418c0c005802b815a0a804f027413008e046022c10c08002080f805c008), (60,0x32f18d41fe0f907883a01c80d4068033c18009f02080bc05a029)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0xa6098a00298672800a603120029822c800a60c1e00298015800a60052004b826382aa2007b0485001ec0004007b0405001ec1354007b0005001ec003c007b0871001ec109c007b0db1001ec10dc007b0835001ec0074007b0a57001ec0024007b000d001ec002c007b0439001ec189c007b0457001ec0954007b04af001ec194c007b0435001ec1c94007b061b001ec0094007b0a85001ec0a04007b073d001ec108c007b0b73001ec321c007b003d0025c016c0097031b0025c0cbc0097090d0025c1174009706070025c17d400970bd30025c339400970c8f0025c2f8c009707910025c2bc408c1003d8242800f60002003d8202800f609aa003d8002800f6001e003d8438800f6084e003d86d8800f6086e003d841a800f6003a003d852b800f60012003d8006800f60016003d821c800f60c4e003d822b800f604aa003d8257800f60ca6003d821a800f60e4a003d830d800f6004a003d8542800f60502003d839e800f60e86003d8315800f603ae003d8211800f6083e003d8032800f600ce003d8034800f6007a004b822e8012e08b6004b80938012e026a0dfc801ec01a4007b0063001ec10e4007b07c5001ec2424007b0485001ec28ec007b00a1001ec1c14007b0ba3001ec33ec007b0ce5016740096086a0025821c800960c4e00258257800960e4e0025843880096084e0025852b8009608460025814180096190e00258201800960b1a0025803380096017e0025804280096010600258685800960f2e0025814880096051e0025840481b0a001b04850006c190c001b09830006c10dc001b04350006c002c001b02850006c36c4001b0c870006c3a1c001b013f0006c087c001b02810006c0894001b04390006c224c001b04030006c10ec001b06270006c2424001b00ef0006c12bc001b07250006c1d0c001b06210006c18cc0de100098242800260c86000980078002610e200098213800261b620009821b8002600020009826a80026106a0009800280026003a0009852b800260846000985b980026048200098202800261326000980eb80026086a000981428002605060009864380026084a00098210800260bf60009820e800260c0a0009830380026065e0009802d8002600ce00098034800261bf2000983c58002608360009800480036026a000d85d8800361336000d804e800361d62000d80f680036006e000d875a800360502000d85fa800361512000d827e800360866000d81388003612f6000d851d800360cfa000d85f5831ca001304250004c10840013041d0004c17ec0013000f0004c21c4001304270004c36c4001304370004c0004001304d50004c20d4001300050004c007400130a570004c10d400130c870004c108c00130b730004c181c0013032f0004c016c001300690004c37e40013078b0004c106c001300670004c0194001300630004c1e5c001306050004c1014001309930004c075c0013000b0004c0a14001302830004c1e44001300190004c0024001b07b50006c203c001b08330006c0094001b0e8d0006c0034007b0031001ec10e4007b01ed001ec00f4009702810025c2754009704fd0025c013400970271033e400f6084a003d82fd800f60842003d8303800f6065e003d8643800f600b6003d8033800f600d2003d8004800f6004e003d820e800f61bf2003d83c5800f60836003d83da800f61066003d8407800f61bbe003d801e82012004f03150013c009c00970a6f040c400f6084a003d8210800f6083a003d82fd800f6190e003d8303800f6065e003d802d800f600d2003d86fc800f60f16003d820d800f60f6a003d8419800f60012003d8031800f60156003d83b0800f61d46003d8023800f6043a04328018c0c54006304850018c189c006304570018c1d8400630cb70018c19b40063049b0018c2de4006302fb0018c19f40063063b0018c0d540ab50025818a80096090a002583218009613060025821b80096001600258142800960506002586d8800961d0e0025809f800960502002581128009608720025821d800961bbe00258458818ea003b01d7000ec059c003b0c49000ec03fc003b010f02814003e000a000f821b8003e0002000f826a8003e106a000f86d88003e080a000f84c98003e03ae000f84388003e084e000f82118003e050a000f86438003e02ca000f80848003e1c56000f87578003e0a06000f85b98003e045e000f80da8003e10ae000f82e48003e0462000f81408003e001e001d8215800760e1e001d821480076084a001d8754800760842001d82fd800760ebe001d802f8007600ca001d820e800760c0a001d8324800760f2e001d83c8800760f16001d8320800760836001d8419800760936001d865580076003a002581928155a001f00010007c1014001f0db10007c0594001f04370007c075c001f09930007c0a14001f04d50007c20d4001f00050007c0424001f05030007c06d4001f04fb0007c07dc001f09850007c1724001f02810007c215c001f02310007c1f94001f01b30007c03ec001f01af0007c08bc001f0d5d0007c0504001f08710007c109c001f04230007c38ac001f0b730007c3abc001f03fd0007c10d4001f000b0007c107c001f02830007c321c001f04850007c003c004b00110012c187c004b00250018c1074006308010018c116c0063045f0018c100c0063005f0018c0194006300690018c192400630b790018c3784006308fd0018c00c4007b0787001ec1a9c007b041b001ec1904007b0833001ec126c007b06d7001ec1f7c007b0245001ec198c007b0657015a400c6190e00318201800c600d200318004800c60d1e00318341800c6048a0031832b81182004b04850012c190c004b02310012c21c4004b04270012c108c004b0b730012c0ff4004b04350012c0a14004b02830012c321c004b07970012c1e44004b00250018c00c4007b003d0025c0164009703330025c10c4009702df0025c1a6c009702dd0025c1aa4009706270025c1f7c009700750025c025400970d070025c02f412e1
def a22 : List (Nat × Nat) := [(4,0xd5e65c0e283501800ae04c024408203e), (6,0x6af32e87141c80e106a030013a091042010407c030), (7,0x1c506a030015c0ad04c024408203e), (14,0x3c419e0c9054827412208e), (18,0x197438a0f806002b81580a804c02000f006102f013408203e), (19,0x25c12c03580f807803001780b405200e), (20,0x32f18d8c6a55409604a023010007f83901a80cf05f82b813e072032013407803001700b40520240100064024004), (24,0x76a357955025812808f03800cc04f02280f807803801800b405202000f806401c006), (30,0x1abc38a0f806a030015c098048810407c02f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1901 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1901 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1901 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1901 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1901 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1901 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1901 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1901 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1901 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1901 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1901 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1901 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1901 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1901 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1901 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1901 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1901 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1901 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1901 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1901 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1901 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1901 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1901 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1901 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1901 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1901 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1901 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1901 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1901 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1901 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1901 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1901 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1901 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1901 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1901 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1901 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1901 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1901 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1901 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1901 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1901 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1901 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1901 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1901 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1901 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1901 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1901 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1901 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1901 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1901 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1901 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1901 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1901 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1901 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1901 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1901 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1901 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1901 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1901 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1901 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1901 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1901 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1901 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1901 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1901 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1901 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1901 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1901 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1901 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1901 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1901 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1901 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1901 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1901 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1901 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1901 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1901 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1901 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1901 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1901 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1901 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1901 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1901 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1901 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1901 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1901 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1901 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1901 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1901 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1901 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1901 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1901 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1901 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1901 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1901 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1901 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1901 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1901 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1901 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1901 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1901 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1901 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1901 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1901 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1901 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1901 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1901 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1901 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1901 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1901 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1901 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1901 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1901 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1901 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1901 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1901 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1901 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1901 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1901 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1901 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1901 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1901 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1901 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1901 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1901 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1901 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1901 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1901 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1901 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1901 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1901 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1901 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1901 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1901 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1901 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1901 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1901 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1901 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1901 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1901 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1901 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1901 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1901 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1901 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1901 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1901 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1901 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1901 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1901 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1901 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1901 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1901 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1901 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1901 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1901 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1901 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1901 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1901 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1901 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1901 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1901 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1901 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1901 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1901 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1901 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1901 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1901 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1901 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1901 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1901 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1901 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1901 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1901 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1901 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1901 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 44, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1901 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11244) : outRef i%2≠0 → outRef i/2<1901 ∧ newAt (outRef i/2)=i := by
  by_cases he0_88 : i<5632
  · by_cases he0_44 : i<2816
    · by_cases he0_22 : i<1408
      · by_cases he0_11 : i<704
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
          · by_cases he5_8 : i<512
            · by_cases he5_6 : i<384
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
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · by_cases he9_10 : i<640
                · have h := routePg9 ⟨i-576,by omega⟩
                  rw [show 576+(i-576)=i by omega] at h
                  exact h
                · have h := routePg10 ⟨i-640,by omega⟩
                  rw [show 640+(i-640)=i by omega] at h
                  exact h
        · by_cases he11_16 : i<1024
          · by_cases he11_13 : i<832
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · by_cases he14_15 : i<960
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
          · by_cases he16_19 : i<1216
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
            · by_cases he19_20 : i<1280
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
      · by_cases he22_33 : i<2112
        · by_cases he22_27 : i<1728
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
          · by_cases he27_30 : i<1920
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
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · by_cases he31_32 : i<2048
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
        · by_cases he33_38 : i<2432
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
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
          · by_cases he38_41 : i<2624
            · by_cases he38_39 : i<2496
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
    · by_cases he44_66 : i<4224
      · by_cases he44_55 : i<3520
        · by_cases he44_49 : i<3136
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
        · by_cases he55_60 : i<3840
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
          · by_cases he60_63 : i<4032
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
      · by_cases he66_77 : i<4928
        · by_cases he66_71 : i<4544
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
          · by_cases he71_74 : i<4736
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
              · by_cases he75_76 : i<4864
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
        · by_cases he77_82 : i<5248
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
          · by_cases he82_85 : i<5440
            · by_cases he82_83 : i<5312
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
  · by_cases he88_132 : i<8448
    · by_cases he88_110 : i<7040
      · by_cases he88_99 : i<6336
        · by_cases he88_93 : i<5952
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
              · by_cases he91_92 : i<5888
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
          · by_cases he93_96 : i<6144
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
        · by_cases he99_104 : i<6656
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
              · by_cases he102_103 : i<6592
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
          · by_cases he104_107 : i<6848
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
      · by_cases he110_121 : i<7744
        · by_cases he110_115 : i<7360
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
          · by_cases he115_118 : i<7552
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
          · by_cases he126_129 : i<8256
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
            · by_cases he129_130 : i<8320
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
    · by_cases he132_154 : i<9856
      · by_cases he132_143 : i<9152
        · by_cases he132_137 : i<8768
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
          · by_cases he137_140 : i<8960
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
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
        · by_cases he143_148 : i<9472
          · by_cases he143_145 : i<9280
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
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
          · by_cases he148_151 : i<9664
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
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
      · by_cases he154_165 : i<10560
        · by_cases he154_159 : i<10176
          · by_cases he154_156 : i<9984
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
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
          · by_cases he159_162 : i<10368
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
        · by_cases he165_170 : i<10880
          · by_cases he165_167 : i<10688
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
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
          · by_cases he170_173 : i<11072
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
            · by_cases he173_174 : i<11136
              · have h := routePg173 ⟨i-11072,by omega⟩
                rw [show 11072+(i-11072)=i by omega] at h
                exact h
              · by_cases he174_175 : i<11200
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11244 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11244 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11244 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11244 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11244 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11244 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11244 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11244 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11244 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11244 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11244 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11244 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11244 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11244 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11244 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11244 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11244 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11244 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11244 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11244 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11244 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11244 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11244 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11244 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11244 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11244 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11244 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11244 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<11244 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 45, newAt (1856+i.val)<11244 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1901) : newAt i<11244 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
