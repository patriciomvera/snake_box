import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa4228f652816115c317624e78e733a113894e4e94ca4928f547f122731b694ba48e8f427710aa210a922a4168f31642921a3c8385485e920a3c50a64266902a3c037831a03750dd28ee2674a1b285c1fc0b682d3162457a15c056f07681d90d1c34510a013604d43360b842df04a41c9 else (if page < 2 then 0x56755aea5a93b04ec53b24f31a1c4f1d3c94bc598665fd9856d2db6ba5a6958a4a690ba3e8ebe3a99a053ae197c301cbf62ffd91c3005a9c22a88952250898225c89d2270896a5a294fa4a28f9158c56a1599a08a59c43b628c38ba5982fd061818562b18a6a576957a536943a4da925 else 0x61d987d61f987761fd883910a447913661a9a8a60c9c066148d756ca5b3d6d1895d52754c152a56f95c195965d5982a5a09675fbc93e1e948f0e2b78a763708de63757e923728dc626889d9e7b89b626a80f9db076b5f287945822608d82c609582da65a985a5b5ae2a5b16a86b2298d)) else (if page < 5 then (if page < 4 then 0x695d9875e814e04f5122e47b50b7415cec531ecc0c28f09b4168c4400e40303087818b9e4e79aa37289ba36e891a37a71e9caa71d9ca672ca36a6b19ae66b09ae26bca1ce63097aa5e895ee588928245a8fe64028fda81d901a3409f919c1a009fc47cd67cb9f298b963198c56311e0b else 0x38a4e273884e1b3848e0a3760dd73724db83480d173438d0233eccfa33dccf6338ccbf32c0caf3288b0e2c30b042bd0ad42b28ac02af4abc29f4a5924d891b24609131a44678196d8059e9589370d9c327095c0a7019be86f8dbcf6e7db916e25b7f6dcdb5a6ba1ad46b25ab76a95a86) else (if page < 6 then 0x73813d04e813704bc12c243413304769d6a719bab6ea5afb6be9af96661992664198f656194665118ff54454e94d5d3564d5534c4d2d3474d153434d0532f4cb932c4ca53284c493054c0d2894a1d27f49ed27849d523e48f514d451913c44e513744d112643e50f83f10fbd38b8e2d else 0x9a1632295a26848886244936223e99b5df6932a23a77422337f05e527745db176b1da57681d976a05a846d49bdf48a9b8342c105141518b26d29b496b0dac128e89b069e493824c92d559d0beb46fd55426cd71a536817305c10433eecfb33ec815a23dc8e90de43770d3833c0ce4201))) else (if page < 10 then (if page < 8 then 0xa7169c4a70e9c1a7029bfa6fa9bda6f29bba6e003b0e666c39b14c34826282a9fe158f4ddd37651c89c53d1c1273d0d477103e861a1828d996aa50793567c69f167c4a2f68b1a2b6283a1aa2419f0a243a17a7c1890a7c0a16e85776323e98fa25dd9bda3da97626f58cae6e48caa570 else (if page < 9 then 0x98f178b6cd69c953362403498b1f82840341ae230a4ef595521894833f296fd5d4129e6dd69c73e613b6487dded004cfab3e98fa03e7c8e2237c8e126255494d71293454566a6c7da626a699e43494b1e6d1dabc65a9bc8068990f6fddc039dc19d49bcd66d9a0955070c1c20a74a9cc else 0xa9c4de51e547b145424a0e7027509ba5da9cae7219c8a22e8859fde09ea0ce9dc677298020d0839dedc93b60ea06f1efb9b5a6d86b2a36a9d867419da0327938e6577b0265170e1ec583627629d92070715a0ec8021e129b5409b6ae82905a329d056a41f3567c1e9195e2c799d56d3)) else (if page < 12 then (if page < 11 then 0x6999aec4c29b206d2196c4a551536799abd59b154b4d79911698daef652c2930a48e546971a8f92d533c7852597621d07141896b5054e5788d54fbfa251ee78c58cdd7531cf1a155a3a4e8d5ff2564f3f07d1e4681a0e1444ac2c45c056f733f851f012c0053d10f4f3d08ffe40683f0 else 0x5bba4b03d6169d42b90ad0b212286c742ca1da086769a028f0b267a17f998f763e22be219893a33020741170ba221902a31c1c1a523d8bb03fe29ce09b470c02783b40ed9b331f0002c0271a588fd4ff607bd074050893c6f629d11b20ec91ee9a5d13e19fa08d04f93c8c9d17861b5d) else (if page < 13 then 0x135a56965fa44a7790d13910d53d3abcb787b7a5d97071bba17ac6031744a852a18b0a3250a696ecd3503fe800e14b53e631b95cb09a02884a8035e1348395127c4f3153847f40915ac7fc9b658f6160e091070667ee32526541446b5957f9c44b8a5ba1016a728ff724f50215aa9b67 else 0x6d6e8b9219418e5e05e165e0deef11619f06a2622415a05196d58190a18cea353580a9121040150f8f1c2e9d78441790b93ad4eb169a845b4eee6766ce44911bc881e20912c80a692b31e507f947dc6c71bd07d0412c9e046587fb2025aea0d7022495a89fc2efd5e61b256a45a952c6)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1c21cf2480c08c02200db130c0b2a2dc14781b04644f900824eb88c13b209be3cfa44f9dbd6fe4ebe0db2908dcf1aa0e333890b202b08b196c44e38349c8c21360fb03ec4da2711271f9306450919d4756f6a6db7fb64498f5636b6a4c9093cdcea2137221c22a68656cde7da98e89e1 else (if page < 16 then 0x6c01c006eb22ac6eb643038a8d1a6bfdb03609cf6e085836f4674bb521a5a970598c98a145bbe6c3510238c8a6a325ce0b2c3d34f4d2528572a269a9d31f0b78908e870f1ece622166178ea52408f685641605182a29aeb662250a7f8850b14e13a04ba079a6f18f4607d477f6cc0487 else 0x2045c676168655226c30528d952f565dbc56f0dfea88d455f96e9a87678d9f8960a9c874c007b16980fc11e40f409347040b4853f15184541db24682e904520ea8f4006b01a39d7275b395937c117d809302c7850db87d646a025634542dd0db4356885e4084bade8f1f9119856692aa)) else (if page < 19 then (if page < 18 then 0x9d4a2ad38f63ef6bba5f5896a61fa0e240300a635000be85398b24f7979dbd16f41ba6a2ae8349176841a1da456a1428aa055014e9ac8ed0962470153869d43cae5eb24f87791dd92041cc03231c2484a117571e97923a27479f9d8f225221758ba58b00a6409c848620423425ac01fa else 0x76dd5488d901411f0c567154984d8e7d9d26f6c7123fd46a624ecb866a55fe97e78eae0635b593aac9bc9efde0466798549df586961a985c617d82652d26e93ac29b61ab450ca6d4031478ce9357be27191b266f8f0408d6d553d399a65fc05940a51a95b3ea375fe77596753758e69d) else (if page < 20 then 0x903261c1418492124e56e40b069591968b68cf9b1b6fd9b1c8c782b302f5b0702117705c5cb1c23d4d247299bf077a82bd2809c8670b579b7821fe162be69c9bf27337b563a63b01bd91ab9b712485a8897f40d05801ba45c75bc7703123748cc4563b050cd11788a553d50ce15e021f else 0x3f2d3b53ddd3de024ddf272c644c4180415228405e7ad46c17d58f28648c15f384cafb96f818c16366980d8029e222e45b2121b080c388730d082ce1cd5f2b1eb07af1e9a5773b74ede3b707c78d610ac2de66c98bdc8ab63f5952568c30476e185b56384466efdbb96421bbb60c62ab))) else (if page < 24 then (if page < 22 then 0x5be9c2b67719ef2d90bad03f9d1a3428f4900e4115611c0833f240636f5cbcd264cbd23b65a602fc8e6e30f53a46f0158c3bcce7a4f6585913e93a79a0e46a0428c19504a6a891de6f95e1a4345014ba82ea80e42f8c0e02dd4b6545ece9f2f4c10f3069709154453b14c8ea90c24376 else (if page < 23 then 0x4d90705614145ca6de9b96739bc261100e326493653bc16da310d4075c886508ce20e0744d85e60ed83760e26872c748a438dc51d6f06611906884546562e01b398608c2e0788c206d01b3c7e13bb87f6948c887234139959c508588bc00b5b0054b21fc1b306443b58cfc39261cdec6 else 0x60d45d3030c83419d44a79a6599c131c7a512a8c1b73d04945db081220d62a3033c763740c49512904974fb4f028ae481950887241bf057320fc71e11ce3d4206d2a42160818206878602f80c13631cb6987670d4018ee86108e0061488a3140c53c22edd9502658ec227c88e750d8f4)) else (if page < 26 then (if page < 25 then 0x28b8e784fa53e874886ab891a61e977d76e4ed14c317ccddf051835f5a98fba5dcd5962659415693d78577d54a8224183252b9439a65e4c900000d1201085021547732ded6690628e9862e977e7485787297c481120049c014980879207a27fd88291c7477e054478f8c9070a2215426 else 0x207451b503540a837655561ca3f01f21d2560e87fe52c19c34db668b0311768606e2a68e2ca520819d0a38f0ca51414bc41ca539d41be20903be5754d8901e9849d5b2c6e7069115eae558e62160362df7bd82b722023a754e47279a523ed5d3c359228877b4e9532377be6a57b6d531) else (if page < 27 then 0x43cd4654608eec1eb54291c800bf15a42784d857555d8184855193d8564136b75786f59cb86fb8348bd6553c56d48c1d6c12856d50ec572a093c7f467302361580bb775c8fde75cce597ab53fb8f9031b466a2ca2001b2866bc8212431d5d69b83ae60a46c02f8825050193fc211d3f0 else 0xa75d84a34ace015c8e3eb622806d98d60dc3a496d76225885032879c630480360f1d2b762184103c80eb0fcd17304501121b340740c5879600b470b468654e14f93914e495614a8a56f150c71c1fa51716044111)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa62a98a55107111ddd811a62a98a4d5181c5d213948e5d80720f9767210883a4d4d0cf877238a00003342a097531c2c79e94b475420513895d5cbce1c1c6983b147f45d604c21d6665b20f53fd21208ac21295aa211c7762104805224082f1ba47aa210c4091dc585a1c288400e70891 else (if page < 2 then 0xa62a98aa62a98aa62a98aa62a98aa6296ada62a98aa62a0954341281a62a98a124a369a629f0aa62a98a0c00bcca62a98a212698aa62a3f01d4a98a1d3e98a2f2e98a204c78120fe98a1de15c4234c846433a98a1e0a98a4e4cf01211298a1df4bec11ba1d84bea98aa629e88513298a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa6287a4a62a98aa62a98aa62a98aa62849ba62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a)) else (if page < 5 then (if page < 4 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a150698aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62848fa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a) else (if page < 6 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a))) else (if page < 10 then (if page < 8 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else (if page < 9 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a)) else (if page < 12 then (if page < 11 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a) else (if page < 13 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else (if page < 16 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a)) else (if page < 19 then (if page < 18 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a) else (if page < 20 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a))) else (if page < 24 then (if page < 22 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else (if page < 23 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a)) else (if page < 26 then (if page < 25 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a) else (if page < 27 then 0xa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a else 0x298aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98aa62a98a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x282119a0844704102041018e08204082039c1040810407b8208102080fff810407e02f8203f017807e080fc06e01f8203f01b80be080fc07602f9d84be7611f9d8446740ba03d00f807803b01900aaec0f603b015dd80ec05601b9b84be6e11f9b84466c07601f00e006e032013005adc0ee037013c101880bc0232f08fcbc2332f088ef017809c01f2d08fcb4223d80bc05600bec05e02d015ca423f29088e701b80bc04fb80bc0520278f84663e111b603b00d802ed80ec03e01bb601f00d802fb00f806c01719088d900c805c02b5c06e01900bee01f00c805fe01900b801e8804401e0098803c01a0099e02f00f803e780bc02200f9e01f008803ef00f804401f7804401e007f804401e0079e011007802fe011007802e8813402200d9a0110068016d008803400b6804401a00b920190088026900c80440139008802400b48044012007,0xa2e0a180a0209d309a409750946091808ea08bc088e0860084a0834081e07ba078b075c07460730071a06b6068706590643062d061705e905d305bd05900563054d0537050904dc04c604b004820454042603f903e303b50387035a032e030002d402a60278024a021d01f001c40196016a013c010e00e100b400860059002d0000) else (if page < 2 then (0x7f03b815c06ffc0f207701bdc4283bc0ce04f017ef035813c05fc40de04f017ff03881bc05ffc0e206f027f1037819c05fc40de06b017fd03881b405bf40e206d026f1036819409bf40da06b026f903881a40cbe40e2069033d842836109bd8423f6108cd84223fc0c205f00fe102f813c03ffc0c205f027e102f815c03ff40c205d026f90308164033840b204900ce102c8154033840b2055024e102c815c033e40c205902bf10308144023c40a2049008e10288124023c40a204d008e10288134023c40a204f008e1028813c0234409e04d008d3c2834f097d3c23f4f088d3819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc0be04fa68506e813408a00dba05102681167813409600ba48506c812408a009c5032811400b8a0550228017140ca055022e2815409a045a084ee82137a084be8212da084a68211f,0xa770a490a1b0a0509d709a9097b094d091f08f108c3089508670839080b07dd07af07990783076d07570741071306e506b70689065b062d05ff05d105a305750547051904eb04bd048f04610433040503d703c103ab0395037f031b02b702530224020e01e001b20184016e0140011100e200b30084006e00580042002c00160000) else (0x6082c4142041c105c82c4083820bd05881070417e0a1020e082fc162041c105f82f4083fe0bf05b827ffc17e0bb04fff830417e09fff06082fc15ffe0c105f82df0417e0b7057ff830417e0bbc105f82ec15ff40be05e02ec1640aa04d7d82ec13603bfb05d82ac077f60bd05d80efd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c812c036f605f02e016e0a604b00dbdc16e09701bfb82dc14e037f106082c4153e20c105882b7c41820b1057f582ec15e0abeb05d82b4157760ad055822f9c16e0a9053db82a414e087e1060828413b820a104e82668413e09d04cd0827c13a09bdb05d827c137b60bb04e826eec13a09b045ed827c13a09bbb04f82741374209f04c825f5c16e09f04bdb827c12e087d705b826412fae09f04c825f3415a09d046e682b411a085ad04e823410b920a904c822724132089043c081c40c20418103c8184083020790388106040fa061020c081f40e2041bf85f6fe14fbf8507f81dc0de05fbe8507e81ec0b603bfe07d03d816ef2161,0xc030bd40ba50b760b470b180ae90aba0a8b0a5c0a2d09fe09cf09a00971091b08ec08bd088e083807e2078c0736070706d806a9067a064b061c05ed05be058f05600531050204d304a404750446041703e803b9038a035b032c02fd02ce029f02700241021201e301b401850156012700f800e200cc00b600880072004400160000))) else (if page < 5 then (if page < 4 then (0x3440a39a04dbf01fd980cebc05f5602ba9014d3809e9404b3e01f9b00dcc80665c02f2a0158f007c680362c0171200987003c28016020f10708306020ff0788306020ff07e83e7fc1f60f706fc041fe0fb07bc041fa0f506ec041fe0fd07dff83ec1b60bbff07d83ac177fa0fb06d82eff41f60eb05dff83f41f60bb8083fc1f20f7ff07b835c16ffe0f707382dfe41ee0d705bfc83dc1ce0b7ff07c83dc16ffe0f907b835ffc1e20ef057fe83b419a0aded075833415bd20e706482a7e41d20e7054f083641a20a1ff06f833c13ffa0dd0668277f41ba0d504eee835419a09dfd06e835419bfa0dd06d8277641aa0c904ce8833c19a0c9ee06f034019e0ca047013bac1b60cf065e7833419608bd90648314113ce0cf064831f5c19e0c9063f2831410a045e506a831408baa0cd0628117541920c5022e6832418a085,0x9e609d109bc09a70992097d09680953093e0929091408ff08ea08d508c008ab08960881086c08570842081207e207b207830753072306f306c4069506660637060805d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01d601a701780149011a00eb00bc008d005e002f0000) else (0xfe07802780fc07000f7c03c013c078038007bf01c009e03e018003de00e004f01c00c001efe06602780fc04c00f7f032013c07e024007bc015c09e03800b803dc00ae04f018005c01ef005602780e002c00f7802a013c070014007bf81f809c03f01f0039f00f004e01e00e001ce004e01cc0c001cf006602700e004c00e7f032013807e0240073f019009c03e0120039e00c804e01c009001ce006402700c004800e7802e813807001d0073c015809c03800b0039e00a804e01c005001ce005402700c002800e7002700c002300e7f03c013007e0380063e01e009803c01c0031e00e004c01c00c0018fe06402600fc04800c7802e813007001d0063c016c09803800d8031f80ae04c01f005c018f005702600e002e00c7002b81300600170063c013c0980380078031e009c04c01c0038018f807801e00e0013f005601c0058013ae05600b8058013f005401c0050013e004801cc0c0010cc06402400980480087002e812006001d00433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f281977c0bfba05ddb02dec81675c0afaa055,0xd700d270cde0c950c4c0c030bba0b710b280adf0a960a4d0a0409c8097f093608ed08a4085b081207c90780073706fb06b20669062005d7058e054504fc04b3046a042103d8039c0360032402e802ac0263021a01d101bb01a5018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 6 then (0x9c0120078a00d002ca00d002d401a00594012005a802400b1804ec00bc00bda8eafb08d5ffc0f807801f80f0070fc07c03c00f80780387f03c01c007e0380183f01e00e003e01c00c1f00f007001e00e0060f807803380f00700277e038019c07c030013b8019c073030013bc01c00ce038018009df00e006601e00c004cf806703300f004e0267003381980600270133c01c00c80380180091f00f005b01e00e0036f005d02d80e003a01b7f03f015c07e03e00bbf81f00ae03f01e005df80f805701f00f002efc07802b80f80700177c03c015c07803800bbf01c00ae03e018005df00e005701e00c002ee005701cc0c002ef007002b80e006001778033015c07002600bb801980ae030013005dfc0c805701f809002ef006402b80e004801770032015c06002400bbf01740ae03e00e805df00b605701e006c02ee005b02b80c00360177f03c015807e03800b3e01e00ac03c01c0059e00e005601c00c002cf806702b00f004e01670033815806002700b3e01980ac03c0130059e00ae05601c005c02ce005702b00c002e0167f03e015007e03c00a3f81e00a803f01c0051e00e005401c00c0028f806702a00f004e01470033815006002700a3e01980a803c0130051980c80540130090028f005702a00e002e0147002b815006001700a38015c060017008fc0158070016008ff81f009e03f01e003df80f804f01f00f001e,0x100c0fec0fcb0fab0f8c0f6c0f4d0f3a0f290f190f010ee90ea00e570e0e0dc50d7c0d330cea0cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094208f908b00874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0153010a00ce009200490000) else (0x7c82e416f720b704cdc82dc153820b905bfa02f01700b20520253d412bea0a5b904add82dc167520a5042d682a414baa09d04ace825410b3a09904ae582ac1174e089043e2825410b8a08d042ca823410b8a089042ca822410b0e085ea06502afd03a8157c81d40cbf40f2075d604b015ef03681af3811c04f9408a025da065012ed0328117681a40cb9c0cbec0be05bf605d02ddf02b805ec815402bd40b2055e6013b60138203d016c101e80ee080e4033040720298203901bf500af501ef6037019e5012801690128016d0148096b011ce023940475402a005d804ea0139601b005d601b005d600f005d600d005ec01a00b9c02e007,0x7b7079507730751072f06e606d106bc06a7068506630641061f05fd05db05b90597057505530531050f04ed04d804b70496047504540433041203f103d003af038e036d03590338031702f602d502b402a0028c026b024a0229020801e701d301bf019f017e015e013e012b0118010500e400d200c0009f007f005f003f00200000)))) else (if page < 10 then (if page < 8 then (0x1ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c08400300122007102680bc0400110070032000f9072836018a0b88003e41ec0e506282e27407a01f00f007602a00d7702f81600af053023b8a0e5066f141ca0c9c105b810406f7004001c40d806102780c005f7004001c40d006102780c005f7003c81c40dc06803081400611e02f00f804001f00d005ac008003081780b80500105c02200f0048016c007903881840bc0580280082e008003881b00d00500185300d8050026812808800cfd07a8357e41ea0d5fd07c83d7ec1d60abe9073829f9418a0a5f50728317b41ca0c5e90728317ac1cfd60e5e7072ef835c12fbe0d906bea831412bea0d5062ee835412bea0dd06aee835418bb20d504aec835418bb60d5d706af203501980c80628213f417a09dc105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbf905c8267e41820b9c105c8267041720a9,0xb050aed0ad50abd0aa50a8d0a750a5d0a450a2d0a1509fd09be095a091008c6086f0826080307e007b1074d06e90685062e05d7059e053a04e3048c046a04480426040403e203c0039e037c035a03450330031b02f902d702b502930271024f022d020b01e901d401bf017601540132011000ee00cc00aa00880066004400220000) else (if page < 9 then (0x10007883b81ca0c505871008203fe806ed03501980c9c08d633605b015c08e03e01c00dc065c80cc064031412b69813801cb4c09800c7702f81600af055023aaa002800c0048c018409203800c8050023fa0d505e02e01640a404cf5638181c40de064017f003300d406603201800997004001c40d006502680c00237004001d40e206e03280c25c06e01f00c005e023be02000fa07a03881940797e04001fc0e606e01f4b00e206501d80bc05bd58e060e403c81c40d4069dd86aff007203501a40cc06402400a0045d00e2e06f02780bfab1cb419a0bc056829011803b01780af7019a0bc04e826810bc80d4066032008802400a0030012d207203501980c8022a381c80d4066032008a1a07203501980c80228481c80d4066032008abe07202d01580a8012a581c80b405602a004aba07202d01580a8012a081d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031cb0e060e403270236c83680b5ac0d0e0cc0267563a083c00e1550114086005001b441974190048ed20fc07c01f00f1dac1f0078e28338181c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce7c717e046db,0xf110ec70ea40e650e4d0de90dad0d880d630d1a0ce80c910c3b0bef0b990b350ade0a940a3d09f309a90950093808c9088a080a07c10752070806be0674062a05e00596054c04f504c30491045f042d03fb03c9037d034b031902e702b502830251021f01ed01ae017c013d011800f500d200bc00a60090007a0055003000180000) else (0x9401a007003001480900111e02f00f804001f00d003ae008003881b80d00500185c010007103701b00a00309700f806002f015009801d1002800c0040011007002220050018008002200e0064600b003801000640280088c00e004001900b00500110007e83d01d60bb056c001fa0fa07a03b01770007e83d01d80dc05dc001fa0fa07a0370177e80dc06c0354188094dc05e028013a09a04a6e02f013a09a04a023230058010006402c008e006002841380980484041f80f807803801810107f03e01e00e00607f03bc1d40e606702bb801800a104f0260121e00c005882b8150090e805c02a414c0a40447b03b81d00e7063029bc01800b105702b012146033015809c0470036c03401920c60620223e41ec0f407403601710007c83d81d00d805c5f010007d03d01b00b9f40de06e036c19409aff07d03d81dc0de05f7e83e81e80ec06e02f2000ff07d03d81dc0bea501a80b404e025802bb817c0b005782a814d0007883b81d80e80586c02e013209604a0222000f107703a01a00b0c804c02401120860426c02e014009904a0223801800a104f02701210007f83d81dc0de05f4001fe0fa077037817dbc0be050027c12c08ec8054026012008904270034419c0cc0640243b01780ad0550290119c50648216000ff07c83d01ce0d805c55400f804401e004db60d502d4600c205701b8080032008bf02000fe076030816c07c03be80703bc02000f2074038819c06f2e01f00dc06002f015004400f7804001e40e206702c00de3c03e01b808003e01a008801ed81200360084001820be0580274133c4059f1417603b,0x1260120911b2115b110410ad10560fff0fa80f510f070ebd0e730e290de00d970d4e0d040cbb0c710c270bde0b950b4c0b030aba0a710a2709de0995094b090108b8086f082607dc0792074906ff06b6066c062305da0591054704fd04b4046b042203d903b6035f032002fb02a40240022801d1016d011600b20083003900230000))) else (if page < 12 then (if page < 11 then (0x1ac41ae05a02a74007001a80cc06403063605b02b806c02ee280e003071407201935703300997e015802cbf00a80146ae067013b6d83680b597017403ac680b601b63405700bb430320091ac41ac0d402b01538b03901c00640306b0067033009c04cdd8118030816806e02000c8023811abc23006102d00dc0400190047102fc11e04001fc0ae02000ff0235781680ac054e046c306a81680adf80f007503901780b005682a8149ac019c0ae02700bb8a0cd042e582b81580abe203040832e02780f806002f015009a5007103280e00600290135f010007d03a01c40d603b9600f006002d015004400b0007c83d01b00c9054ea83141780a004e826a5806c01e00c005a023e203fc1f40f9077037b9c1920b70548290111c407c83241600a904cea82d813803600e7202b01500a50426a02701300950427e03e01ea0e406a71019e04fb801c40d0061027810405f7804001e40ec07103280e23006102b80dc04001900a58010006102e015c0a002097010406e02f015004400f9e0c9053025811c088043ff833c17c09f04d025811d5e03f017c0b4056027007ad007803481980c80480145200b00500248118088008be02000fa07a03a01b00797c04001f40f407402e00f2b807c02e81680a804c00e4b80dc03e01800bc04c00e86013005801c00680280090802400a00300090030012c008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124b007803001680a804800c,0x1191115f111310d410af108a10651040101b0ff60fd10fac0f870f620f3d0efe0ebf0e800e1a0da70d430d040cc50c550c160bf30bc40ba10b4a0af30a9c0a4509fb09b20968091e08d5088b084f081307d7079b0778072106ca0673061c05c5056f051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xbe02000fa07a0308154079f20e705b82c01520a4e201fc0fa020be02000fa07102d81340778d015c0a801b809f1b174415c0a801b809eaa009c01a00a004e3405702b007602bd620e00305540148044014009aa8110028012406002d010007c0237004001fc0e206c02780c0023c08d5e07f030817c0a91802b812406e02000c8022aa006402200a004fc839c1b00d00678324189b60cd05d827412808cd6065d0e28130091ab838a04c0247101f20c905482741337004001f40e206e02680c0023550027e00bd05d81c005801cde05d82dc13e09a04c823aaa04400a004d018008003201100758010006102a814009a02000cdc010007f03881ac09a030008ca0070030014808c01155022004f02680c0040019008d54026804401a0068c016007002000c804ec008003e81840aa0500100067a01bb4047cf8ddb1801c00800320130044600aa04901c0080032011aa804f008803c00955022005002480c005e0200088032aa04400a004f02280c004001100676a35781a80cc064b002000fa06102c0134040011b402200f007003600a0030012aa00bc02200f0026af07001800b405602a7c835419a0c904ef6a357808e2004f02480c0040011003cb809e03e01d80c005e02d0134400a0030010004401c005e046af009f0235781cfb51c0e3c05e02780f804001f00b00468208003081780aa03c01c00c8048020b002000c205e02b8124040011d6205a02b01523c05b02780f807602000f803b811abc0c205f02a013e2004f018008002200c0044780c205b01f00ec04001f00758010007d03081540a00490104001f40c205b02800f807602000f805b57071410bab838a065,0x131012b91270124011e911aa115e111f10e010bb107c10090fa50f590f020ec30e6d0e240de50db30d690d050ced0ca40c4e0bdb0b770b130ac90a630a2409da09760951093908ef0898085907e60773073406d0066e062f05e305a70582052b04c70470044b0426040e03aa032c02c80296023201e6018f012b00c7004a00250000)) else (if page < 13 then (0x11e02f010406e01f00c803bd81dc0e7067832416e0a9be01f40f40710308137fc1b80db06502ec13fe80bc05902a4132085b5055507002700c001cf906b833c1920b704ffc835c1760b704f80db811abc0c205f02a007e3006102a80dc03e019f906482a414c0a40447f83ac19e0cd05d82b79f83f81f807e03e73f07f03c00fc070ba409c048007002174813c09000f0042e9026012001800855504f026003c018ba409e04c00780315541c00980300062e9027813801e00e5d204e0260038018e7e0fc07801f00e1d041e00ae03800bb81808e5807203881a80cc03c01800b4054022009002800c004c004001b808203e01e00e006002f015003b0010007103701b00a004101f00f0070030be04b017608003e81c4076030016806fab1c0c2f817803e81e40ec07101d80e2aa0440108050027811406002000880225011805b81a006e0300148080032008be04b010007d03d01c407602f016cb807c03b01800bc04c011005c780ae04f01f008003e0190074400e2061018007c02200e0064b80dc04101f00bc05401100771028207b01800bc04001f0074b80e206b01f00ec06002f00744009e04901800a40400110074b00e206b01d80c005a024bc02000fe07903a01a006fb80c104e8264119cf8e2a06a0334001c20c105f02e016009df005b02600e004101cee02800f806002f013008002200e00444009e04901800bc040019008eb1030817c0a804ff907a039c1920b704cd040d206501e00e00640148c00e004001900b004400bd58e061c40bf02000fe071032017afc08003f81c40ce05e01f00dff41e80eb06e0334177c409404600c204901800a4040019be01f40f406502e013407928038819c0820370148093ab9ac758808f58804e5807d03880ec05e02d01275638185f010007d03881980b803beac70303e81c40da066,0x14f914a2144c140213b91370132412db1292124611fc11b3116a112b10ec10ad106e102f0ff00fb10f720f330ef40eb50e760e5e0dac0d220c980c1a0b9a0b1a0a9c0a2b09c7096308ff089b083707d3076f071806c10685065305fc05b3053704d30494044b03f4039d032a02c6027d020c01b5015e0146012e011600bf004c0000) else (0x1ac0cba1c5032eae0e28397ab1c0c2e00e404001e40e206e02680c0023ac0cba1c5002ea82d815c04101feb032e871410b8d8bf20b6057010407fd00b805802b41520888801c40a0029010006402200ed6065d0e281840a204fd6065d0e28157d01780b705902b4152094d6214e06701b80c805e02a014009e0490074b807c03b01800bc05a0260076b00e282140cbab838a005d6065d0e2835758817c0a804f00fce817406f03580f807803b01955402780bc01e0048801c409a02f016808002200e9601b007803001680a40197004001c40ca05002280c2c008003081540a0045010702357858010007d030814009e02000ce3405b02b808203f94019408a03801800a404d8d016c0ae054009f7601fc0be05400feec030817c0a801fdd807f030817c0a910038812406002000c804401dabc1fc071037819005f0007f03e41ca0e106282e016dd58e060e607201980c94104001c40dc04902280c00400110075b01d80bc04f01f00dc05201f00c8046aa071025c12c032810405e02d008df025808003e818409a0300168047ab1c0c38814104001f40cc030016f102f011804001e40c202000c8022f812c04001f40d603b01800b6aa04400a004f01680a40400119701b809e03e01b80bc0520119701c40ce03e01b80c005e02ae201d805e029010007c02c01188013c09203000f80640232803881240700290120046e007f038819408202f012cd816c04101d80dc04c016b802000e206702800bc05328038812406e02f0148046e0080038819409a029008ff03800fc06a03301900c12c01e00bc05a024008802e2002f016808002200b0047c83b81ce0cf06482dc153c509b01d808203b01b805a8207902a80f006402400cde00f207403881840920388f018409e03e00f80580237c04001f40d806102d80eef808003e81d00c205b01df1028208003e819406002d,0x155d152b150614791447140b13d9138d134412e012941262120c117f111b10e910c4109210530fef0fb00f4c0ef50e9e0e470dc70d880d310cf20cb30c740c350bd10b850b210ad50a5709da096708f60883081207ae074806e40680061c05c5056e051704c00469041203bb0365030e02b70261020a01b3015c010500ae00570000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x357155038a11002780c0040019008f2035018a0c104e826813209604265c09d02e80e603e01e00abb51abcaa812e03901b80c803e01d80c005e00e002756381955025c06e03200f806e0300178038009abcaa80e0030015006e01f00d805c009abc23c0e006a015009e03e010007c02c00eba055408f02ec13a09b01f008002c0110026b032e87141cb2808c02dc06e0300148080032011002f101bc09f04d025811d100308124060019008803a800c0030810407c03b01c00c3ab1c0caa812e037019008203e01780a401c004ed46af037819009e02ffe07c83d4180011a082000c205502800f007003201200823005802a80e004001900b58010006102f01540a0020e202fc13fc407f82ffab1c0c2f808003e81e80e807103300f3ab1c0c0de06402780bf8a0d506082b014009d0485d205b827012e01e00e0062aa82b013c02c00f5d00480042aa83f813c07e00f55507002780c001eba009800c555057026005c018aaa0fe04c01f80315541fc0e003f0182e8027803d74013801cfe07e03e4180011ba011e04f015c09e03e011008003200eba05a70115d22d4808ae9169c13c02200f5d827c1360860427f83f41e80e106e02ef641aa0bc05c02c8149c20d5060827fe41c20c105f02f01600a0b802000e206e0328140061ac40e70007e83e41ec0d805c6e02f013e09d04c8233f41bc0dc06d832817609f8003f41e80cd0568277f41f40de06d833c19a09add81c502d015a3c05e01f008003e013b002000c205c02c013c041c08d5e05f02a013c03f1e030813c07c02000f806801df80fb07502f01740a004e82535707140a204f008eae0e283579f01a80cc064d6065d0e283301910007883941a00c50584d816c07601f00dc04c016,0x13d6136312f3129a11f3115910d9104c0fbf0f8d0f0f0ec50e6e0e0a0d700d240ce80c6a0c130bbc0b990b760af60aaa0a5309fa09bb09960957091808f308b408750836081107ec07b00730070b06e606a7066b062205d905aa055404fd04e5049b045203fc03b2035c032a02e00289023d01d901760137011200e000a100570000) else (if page < 16 then (0xe820f007001c00c1cfc1fc0f803f01e2aa83e01e00780387e836c13e09d04cf3f07c03c00f0070e203f41b60aa04fd5507802780e001eaaa0f004e01c00395541e00e003801835783800e6060ed20fc07c02040c2041ed61c407f03f0041c409701b809e030017801e740ba01f00ec06402d00d002ef012804001e40ce03701800a78817808c02000f206803080800337004001c40d806803080c0023b6838a0d606a01940adc50728270038005ba010006082f81700b000f0073ec1be0d606a6af07803681ac0d403855507e03800f8060aaa0ae05400b80515541f809e03e007ae8030414201c00c5d0060828403c01caaa0c804f012003d748aaa0f004c01c00318d8aaa0f005701c005d5541c00ae03000baaa838015806001667827c11e0848003fc1c80d406782f816ffe0f907703901bc0d406082fb2415208a044e682b411a086afc555009450218109b00a004c825811197c182041fd06d82f81760b204f80ebdc16c0a8053821a000fc07883b81ce0d106282c01580a9b005001c00c004001900a004401c008d841c506a5fa2e882b01500259701c407c02f015009801dc407f03f01c00980300080031abc1c006a03301900c1e00e0067032012005102777039817c0b605802bc1540a8db05e028013a0940464b807c030017808c01d8d025c0c105d826812c03e01d00d806002f00765c059810407e02fed46af03901c40da066016eb032e955038a11002780c0052020008f0307801c35885801f008003081780b405001071025c04101780b4022007aa81c402080bc05a01f008f0303901a80cc06488014009a030016808002200e,0x12ac126d122e11ef11b31174113710f810b9107a10480ffc0fbd0f660f020e9e0e2d0dc90d7d0d400cda0cab0c5f0c200be10ba20b630b240ae50a990a4d0a0e09cf09a0094908e608b7088808630841080507e0078a074e06d00654062f05f00599053504e90493043003e7039d030302c4026b01eb01c6015300fc00a300640000) else (0x4b80dc04f01f00c005e02a008ef033c17c0b704f8268114084dda0f80780380102041cbc0ba05b0240066010f007003381980510270046e804b822003e01800bc040019009004401c00c0055d004f026006e017e705f02e016e0b204b00db5785e01c008003c81c40d406403001680ac037ed46ed07801c3b51abc1e0070fd06682f013a09a04c8232000fd07d03801b40c505e026412b978ba20ba05b02b81580a8034010407000eec07282f01740b005702b72e87141ca055cba1c5072833809dfc0f003801840be054027fc83d81e80e806c02a7b51d04d5fa80cf05d82dc14009f04255408f0178076037010007c01c004b505550480048021ac4aa814e06702100dc054028013c09a01f0024782200c104e82640bc03e018008003e0110076b12aa047810805402780f806e02000f8013000c205002080f8076038018004401c008aa8110042014009e04501800b4040019008d540a703380dc05e028013c01c00d004f5638184b80e206401d80dc06002f00763405b02b015006801d80e006002f0076e02800f806e02f014808003201100771025c11e03b80c005e02000f8047e41e80f106c03441820be05e028376058010006102f014009a02000ce802800c0052024010006402200ec0028010407c03c014806402200cb001e40e206102d81600a0020aa81c409704a005e029008801aaa04b00d803b01800b40180068003fc1fa0ee07203781a80be8003fc1f20ee07203781a80bee205f823c08003f816c04001fe205f825c08003f819c06002fd006102480c0052019008803af807d03a01c40c204d020de010007903b01d00c2019b702f010406e02f00f80463c05e01d80bc03e019005cb00fa04d01800b4048011e202000f206502080c0053d80dc05e02d0148038011e009c03801a80cc06400e5540e2047803e01900880278811e017808003e019005f1023c01f00c8044017b80cd05682741340948003fc1fa0f406d82775783f00e206d03300b7880f605c02a413e087e2050405e02d01480478812e03881ac05e029bc01f40f206102b80df8812e038819c05e02d,0x17fb1797173416e8169c1646159f1560150a1470143e140c13b6134512b81262123011f1119b1152112d10d7106410250f8b0ef30e660ddc0d4f0ccf0c4f0bcf0b530ae20a7209ff0990092008bc085607f0078c072806c4066005fe05a7055004fa04a3044c03f503a1034b02f2029b0251020801be0172012800de0094004a0000))) else (if page < 19 then (if page < 18 then (0xff07d03d81c80d406782fb8809f04e8266e803fc1be0d400f4001c20de06c035818209de006702b80e206f0320183f41da0e6056f101f20ea07202f8152096ff07c83901bc0d406082bf880ff07c83981c80de067f083741ac09df003901c00b405602a00480140060027c83681b2099d5e07203501980c80220050018009fe0e106f8353c41de0e4057f5039016e0a9053f6839819a0adeae072ed474103976a39f83c00e4070ff07883bc1c9fe0df06a033ffc1be0d404fff83bc1c80cff907083681b3be0d4067827f681ac0d4ea0730392aa04b00d803b01800b40220059400dc060029013004400bfe0f907a03a01b00b7e2058027408003d01840b605001f00a8041f20ea07482a78814107c83d81e80300148080032011e200cfb41cfec008003c81840aa0500268083880ff07e83d419e0addd80139700f806002f011807c0231e02d813c07c03b010007c023c409d01740b603e0155d02aa047823009e04c00f806e02000f8068023740afc55408c027813009002c00dc015ac423005a02480dc040019008dc010007f03881940a002f008d5408801c409a030010006402200ee200f7880fd07d83e41b00c9056f101fa0f905e02b415209f04ef101f40f605e02b415209f04e8213701780bb056827412808be203f41f20e605e02b415209de203f41d40e806482f01620ad05582a6e9030414209000f0070021c08d5e16004001fc0c20500268080033c407e83341780ad04e8266e9035412a01c00c60020008203c01b807c03201400444009e04d01800b40400110074b80dc04f01b80c005e02a008ed0364192099e0607d03d81980c803baa812808c00dc060029010006402c007,0x134012ea12ba127b122411ce119f114810f2109b106c0fef0fc00f4d0f1e0eef0eb30e840e6c0e470e080dd90daa0d7b0d4c0d1d0cee0ccc0caa0c440bed0ba40b190aea0a6c0a560a3e09da09900978092108bd087307d9075906f3068f061c060605af054b04da0484042003a2034902c90272023301c3015f00fb00cc00800000) else (0x33813c0900478216000ff077035c17c0b805b82c806dc507d02f81780bb059026a20045018008002200e002d8010006102f016009e020008f6a357853819c06e03201780a8050027812401dd58e0611106701900bc05002780f806002f0076ed07f83f41c80e006f035017c0bc05c0204083ac0cba1c506782f814009f04efc82e409dbb00e72801b80bc05202400c8046aa008fb51554120010ed45a7009f102f011804001e40c20250100067811abc0fa06102e815b7017609d04d0264119b80cd05e02ec13a094045d8010006102e01600a001fd601c5066032000b97438a0cc0640197811b0c1c005f027807e3005502280e004001900b4001e20ee072834018b8a0bc05d02c015c0ad042f1410204eed60fe072838418a0c10408106000f9072835c18a0c1e7e0fe07e03e0102041ed60fc07c0204083bb41fc0f00700204083ac41f00e004081079f83e01e008103081078a04e018c001fe0fc07b03b81d40be05d6b1030817c0a801fd625d02aac7807c02f010007c026011e204b806002f011803bb51abcba0555ed455503501980c80220050018009abc1f007103501a40cc029bf02000fe07303080f803f7804001e40ec06102a80e2000ff07703781a80be04d825ffc1c20dc06a03401820a08003e41b00d705d02e01670007883841bc0cd0500277a01bb4aa812e037019007c03b01800bc01c004cba1c50428197b5197438a0ce03780bfd01c80d4066032018a0bc05c02cbc41ca0d006703141600aee2833019009c00e0016aa013c03e00f0026b12e91554120010bf20fe05701c40de064e203fc1fa0f9e106b030413a0940464001e20ee06a034018a0c10548213fc1fa0f9072035019e0be8003c41dc0d406803141600a90427f83f41f40f1072035017c0b7,0x144214061395133e12e7128311e9114f10b5104f102d10150fbe0fa60f740f4f0ede0e920e490df30d9c0d5d0d1e0cd20c7b0c310bdb0bb80b520b080abc0a7d0a3109f209a60983091f08e008bb0864081a07e80775071c06c5066e060a05b4055d0506046c043a03ee037e032802de029f0260021401e4019b012a00d400630000)) else (if page < 20 then (0x4001fa0f4076038413b0007883b01a00c506082bee8047813c09802b813c07c022010003aaa047c19c06e02f014009e045018008002200eaa812f06701b80bc0500278114060020008803a000f907a039c16e0a99603f41e20ed05f02c015e0a601e00c005a024ba455507002400c0010f107083041780bb05c02bc141da8d605550e28396000f9072838418a099d5e5d02aa83800c1740aaa0fc07c01f00f1da8ba05550700183c01980b90570266fd17442500ac05400e00600260045540880140092030014808003e0110025d02aa83e01c007803076a357955025c06e03200f806002f01680380098d816c0ae04f010407f7441dc0c506082bc08203ded46af2e915541300188c012407002000c804f589748aaa09c00e60827413208f04276b06f83501820b803e01e3141820a004e826810b28032811407003001480232e04d81740b605702a0070016ff06a030413e09d0470212aa87141fc0cc06401fb0415e08501fea8314182085fc07003501980c105e028013a09404665d066032018a055022c001fe0ee07203781a80be05bc001fe0ee07203781a80be05dc001fa0f4073037018a0bcfd06e830413a0990447141f40be05d82c813e09dcba1c507f033819005f00ff5635781cf8802d00980478817807e83901b80cd04001e40e2067e205c026c080038819c0a003e01c00c0027ac038a0e502ac001fc0f107283141600aebf45d12aa0440182084028012408202f0088013ab1c0c2f00ff07b839016e08003c81c40cc038e060ff07d03d81c80c105f01c80e19c03ded473f07801c3b587141dc0d406082f017609d03f01f31b17441dc0c506082ec07402e0166362e883fc1c80c105d821007402e0166b032e871422004f01800a4040019008803b58197438a0fe067017c03f7e8ba20c102080b0051da8cba5d00e284401c0030010006402200ecba1c5070014409e011cb80df06a030417809d01d00dafc030408202c0145540e204b825002f014804401f740aaa007,0x16c7167d162615a6150c147214281390134412e112a21258121911cd118e115210df105f10130f790f2d0ed40e880e3e0dff0dc30d6a0d210cca0c640c0e0bc20b930b640ae70a9b0a3709d3097c093308dc0883085e082e07b0072506f3069c0602056804f504e004ae042e03bb033b02ae02550209017c013000ca008b00250000) else (0xbf45d10e284b02500ac05400f0070030011e5d0e283c00de04f017c1010eaf2e885e025c12807002b815008003c81c40c004101f00ec06e030eac7032fd155025c0ac054019009e03e01800bc01c004dc06282f014009d042f142000fd07a03c41aa0a004e8250120084ff07c83b81bc0db05d827f5784a01e00e003501980c003801800a404d9702580ba05702b015000cd600cc064014409e011afc03700f805c014004c005c02b81580a90530290120088ba01c4060010407c030017808003e01900b0047880cd06482b415209d0457101e00cc06002000e004c0106ed07c03c01c007002c81263004501b808003e019002d55066027809801eaaa0cc04c0130031c507f83b81760b005782b72e87141980c8002f141980c8048013c03e00fff07e03e81e00ee07003781800be05bdf809602a414a03b0178044017c404001e40e204101800a4040008e202b4102041008f102000ff072033c13f7e0ba01c407802a01020410178047a083e01c00780305f82e804a02300a804c00e006e030013008002200ae20104062011e0465d0e285380dc050027807c036017007002eaa01b80bc04501f00c005e02000f803801a009f805b827c13807802080f8038011cf06683241760ad054827c113da8ba255406081c809e04101f00ec05e020008f0232e955038a0c004001840a004101f00c0040011d605d12aa044018204f02080c005e020008fc83d81e80d806482a7811abc1e00c004001fc0c8061028013c08203e0180083811abc18008003f81b80c205e028010407c0300106af078030010007f03681900c205e028013c08203e0180083811abcba05540e204601fa0f906783241780b804f82740c2020008f101fa0f906a832417c0bc04e826b1b17441f20e5057022006e027e046af08c01840be03700f8067880ff07c83901bc0d60678324171c407f83e41ae09f04cf6b0e205f023c0fc07c835c1320800308144023ac0cba0ff07b035c13209602701236d1a1c1ba0da06b02740ac04ced617807f03e010007402c00defc02a0130090004e702b812008f042eed07e03c01c0081020f6b0e283fc1fa0f907803b81c80c005b02b813a081030810406f400600290130080032015008803aaa87141e00d50385550e283f81e00e403f01c2e815541e00c80380122aa87141e00850384081fc083bb01fa0f906a027c13a099,0x1af01a631a171a0319281874182b17a0174a16bd1664161815cc155c14c2146b140713ae1357131812d91282124311ec116f11091098105b10110f9e0f5f0eb80e880dee0d540ce40c810be70b400ab30a6a09b6090f084e07730702069c063605c5057b04e1046e040803a20363032702db020d019e015f010600ba007b00590000)))) else (if page < 24 then (if page < 22 then (0x76b0be03f01f008003d017007997438a10007c83d01aa0b703f65d0e2833819004ecba0cc06401840a204fd5e63407f83e41e20e006a83141820ae02780f804001f00cf02376997438a160070020009e02000ceb12e8047813c098042015c09e03e01000138a0de06782ec16e0ad04f8268109abc1fc0e004e017c0a804f00e6b10b003e010007d03081780a0020d5e5d007001800ac05400f806c00c004eac7032fd155025c0ac054019009e03e01800bc009bb438a0f807883801aa0ad0408106aa030010006e02080f807803801b80c005e02d00700125c04f01f00c005e023aa811e02f013c07c037010007c014004ba0555039eaf0e203800f207102d010406002d00cf6a357871010007f038810406002f00a6af0e203800f207102d010406002f00ceaf0a083e0100079038818409203801b80c0041b68d5e0ff07d03901a80cf05f02dc0ac054e046af0e2050410007902d0104033c4030813c082030017807f8808003881ac0a004101800bc035c404001fc0e206102b810405fabcba055507801c39f85e01fa0f0072033c1800bb04001e40e006102a810406fc08d5e14104001e40e206102480e006e020e046af0e201e40e2061024810406001fe061780b803e010007103081240700370187f03e01e00e00408107811ac0cba1c50a082000c204f01f008003e00ee2a1c507c03c01c0081037810405fc506f835017c0bc05d82e016f0007f03841aa0c506082839f155038a12e037013c07c03001780a40091e02f013c07c02f010007c035c507f03c01c00cc064030010007002080f80610007f83e41ca0c505bff83841aa0d00628282000ff072035019e0be05de5c05d02b808203fe283fc1e00e4070030017c0bb05b82b813fc08d5e0c004001840be04f022810407c030e0465d0e28580100061028013c040019cba1c50b003c0100070030813c040019e046af2aa04780c2054027810407c01f00c8013579740aa811e08c038013c098027811408203700cd5408f021810805e02780ec04001f00c8012aa050410805e027811408203700f806776155038a11e02780f804001f00cf5638185c01c808003881b80a003001680a75783800be054027807f811ac0cba1c506002000c204f02080f005e019e806ed2aa04b80dc06402780f807603001780123c06102780f805e02000f806b8017409c030010407b8d038a12e06a030417c0bb05c02c815c0a8037010407c030017803b1b17e425c0d406082f817606e01f00d806002f00765d2aa071425c0e003701900c003e01800bc05a00ecba1c5070017c09e01fd5e5540e284782300e0042813c07c038010007c03200e0054b0078030016809003600b,0x1e6f1e091da31d641d181c571bd71b4a1ad91a731a00198018d9186617b2176816e816c3164315c3154314a9141c13a9135212e1127d123e117d10f010700fe30f9a0f000e8d0e290dd20d450ce10c490bff0bb60b5f0b200a950a0809880908086e07c7073a06ba064705ba056e04d4043a03d6038d02b2020b0164011800570000) else (if page < 23 then (0x65d2aa071425c0e502780f8076030017f3e2aa071409e03e01d80c005e02000c8047b583b81c80de06a030417c081020dc0100079038819c0a004f01873e2aaf3e2d3df827c09dd04d5e0f003876b07f83c41c80d4060827c102041aa811e042018409e04101d807c032004ed67032fc87101fc0ae04001c408203c01d80e006002f00a76b38197e43880fe05702000e206402080ec06002fed670235785f82f016007f03f41c00c005e02000f205401f00ec0700370105fa2e885001e20e4070835018a0c1057821010004101f00f38a13a07f83c41c80d406703041700b605802bc07c03c01d80dc06401aed66af07f03c01c00c004001c40c8054028013c08203e01876a358197438a0f0070030015c080037010407dda8d601c5070033815c04f02080ec060010d6065d0e283c41c20de06082678a10007883901c00d5067030415e09f0484001fe0f9078835018a0c105b02bc15a0a804c82137683f01f00e0040810758197438a0ff07803b81c00c004c8204083c507f83f41e00c005b827c132081020eb032e87141e00c004f82641020418003fc1f80ee075039017c0ba05beb12e91554130018e283c01c00510278047b51abcba455504f007a5c07102780f806002f013003bb515541e00708003fc1c80de06a02dc15f0007883041780b8057828013fda8bf45d10e205c025c12805402000e205001c00bc023c0c38814104001e40e204101780a7880fd07c830015a0a904f82678817e0b804b81fc0ac04c02000e205002080ec05e02c00c00477687101c0081020f5032416e0ad0548298133c407f835014c09f04c823ba81920b70548298148099e205c01fc0fd067832415a0a904f82600fc0790388194082018008dc025c0fe06783241760b705682a413e09804001f80e206b01f00ec06002f00c0047b51744aa81c409704b00e003001400475785f82f016007f03f41e00c005e02000f2070030815007c03b01c00dc041d58e065540e204b825007101f00ec06002f0148047880fd07303241620ad05582a6c007103081780b8041008dd02aa87101e008003801840b405002080f0025da8ba05550e202000e206102d010407802fd5e5d02aa87100f006102d010407803be2050410006102b8140082026fd06c035419a0c904a6af0bc05c02500b704001e40e407103080e006e03001480440140060027101fa0f807803801b80cd06002f81700ad054825811803bd5e12e07803800cc06403000f8076030017803bb51abc3880f003c81d00c205a02a0104078011aa81c40bc04d825c0c905f02e01520a6052025811007903081680a804101800bc05401e00c001ae8155400b55022006102480c005e0200088033f41e80da06a8334192099ba0555005c88107681a80c905b8264128088,0x1f771ef71e6a1df71d931d7b1d631d411d0f1c9c1c1c1b5b1ab419bf18fe1818175716bd163015ca153f149a144e13c1134312d0125f122011d6118a112610f4109d10390f850f120eae0de20da30d4d0cf60ca00bc70aba0a3a0945089e083a07e3074906bc063c05d8058f04a703e8034e02b4017e015900e60090006b00560000) else (0x7882b8100041d62160066032010006102f01500a004f0228104032010eac7032fd1744aa812e060819009e04101f00c005e01f0088012e8033c18009e040013c08a04101f00c005e011d621c50b003e418208003081780a004f0208042e815502200e006a03040a004d02080c002200e8003fc1f20f106b035018a0c105f02dfb587140fc0780275d008803801a80c102801040600180076af2e8038019c06403001780a004f024811407c03001780800237e038a0fb06a030017c0bb05b827c10808003f01e00a0041018004401d97438a11e070013c07c02f010007c035a80cf05f02ec13e09d04b0212e804401f00e006a030413a0500278124060020008803b5807141fa0d406782b813e09d04c810407fac0ba01c508803781800ae04e813c09804101f80c005e02c008f022e8155038a141070030013e09d040013c09a04101f00c005e011c005f02dc13e09d04cdfa2e895502200c102801340820300178044009ac0cba1c508803f41e20c104e823009e04c02080c005e01e008fe835019e0c904f8274132084d5c5f82e8155038a11007e827c13a04f02600c004001100770235797402820e006002f013e09d04001e409e04502080f80600110076b00e284401fa0d504f827409e030010004401dc50a0020009e04101f00e0061c08d5e5d00e205041e809d04c82000fe06101c0083880f4052027413374038808003c818408203001780b4023abcba01c404f02000c204f02080c3811abc38808003c818409e04100c8046aa04601d00de067832417c0b805b82a413e09a01c00dc05e0270100064023740aa81c408c03fc19e09d01c00bc040011007f6a35797403880e004001e40820300178046aa0710100079030810406002f00c8047811abc388178097047810007903080e006002f010007c02200ee203f41d80cd0568277b51abcba01c409704b006002f0168047880fe07e83e01c00d505c027410004101780b6e807101ae0d4067827c1000500248104060011ed45d00e204b8258110066014008203001780b402374038812e09601b008203001780b4023c08d5e1c4070015008202f00f8046e8071028203e01800bc04001f0088012aa04780bc03b01b808003e0110024100ef883941900c506082a41300900427f83c41ca0c506082be000ff07e839418a0bbcba1c509604a01c006f03000f007003001680a4049da8cba1c507e03e01e00e004001f40bc05002780c0041bb4ba00ff07703901c00d4060827c102041aaa0fc070027810204100f76b07f83901a80cf05f020408397438a0d5028813c023bb0d865d02aa04781c80d4060813c08203e00f803ae8955038a13609704a018206e02080f807003701800bc01dfc0f906002ec16e0a404a0047c41c80e106a034418a084ba409e0178088024011007801358071410a04c0246b00e282140a204f008ff03f01e00c00408104023dc0e106082c015e09f04265d0e28354098048,0x214b211c20681f9a1f001e661dcc1d4e1d0f1c8f1bc11ad91a5919f6194218b517e7170c16c31629155b14f81437134f12b5125111aa116d10ed107a0ffa0f050e6b0dde0d5e0c900c460bc60b2e0a9409ed096d08fa087a080707f30783073a06f006490595050804af044903fd03560295023201dc0176013700eb0095003f0000))) else (if page < 26 then (if page < 25 then (0xe2050410007f03880bc02fc407002000e2060017807e800c002080f807803801850010004101f00f0070030e106082bc13e09d04246005202000c804c023b00c90548274132096ff078839418a0c1057ff83c41d00d006082b71b02b813c09c02080ff8a0fe07801bc09e02fe2833815009f04800c71b071409c02e00f0042fd030413c041018807a3003700f80640220059600ec05a029008802ef807d03c81840b603b9401e40e2030014808f1b02e815c09e02080fef007f03c81840aa037e201fc0f20650208052800c0040010407c030e203e4198061028df905d02b808203fdb06682ec13a085bf40ac0540104063c40bc8104023c404081fc083820ae02080c78814002080c38b1ac0cba1c5c505602a014be208002080475897e82200cc06402b013804f02080c0022004d6265d0e284401aa09e04e013c0820300148046aa05041740b6028013c08a04101f00ec06e030008df92aa07142820b6028013c08203b01800472e95f838a11e030813c07c03b01b808003e011d6065d0e285800fa061027810403e019cbc63507703141820af05680eb8a0e003001680ac005bf21c508003fc1dc0d4060810407e01f8003fc1e20ee07203801aa0ce06282f816009e0480116fc87142000f107203801820af04f810407ffe0d406082bc13e09d0427141c80cf06082c015e04101fdd0060823c10801c00c65d2aa87142200e0064830413a060028013c060029010004401d55022005002680c0052020008803afc07142200e00608140082030014804401d5502500ee05f02c015e08401c00c005202400880280099742820f1070030410004e02601076016e09904a022010fab8aa81c5088013c06002d01000475419a0bc04e8268119da8d5e5d00e203801a80cf040012408202d008d540e202000a004f02080b4032011aa81c4088018409a041014807c023c402801340820290088017811ac0d0e1c40700330100079020807c023ec0de06b833c1920b704cde02300b704001e40920370100064023abcba01c407002781000540278104023c08d606872e807101c00ce04f0200082030,0x181017b91762170b16b4166b162115d8158f154614fa14b01466141a13ce1384133a12f012a6125a121011c6117c113f110010c41085105510250ff60fc60f940f650f360e9c0e020d5b0cce0c340bb40b4e0b040a8409d2094508ef088b083f077106fe067105bd054a0501048e044503ab033802c5026e01e1018b010d008d0000) else (0x10007d038813c07c03b01780b402380080037010407c030017809801d8007f03881ac0bc05002080f80618008003081780b805002080f8061c507883841aa0c105d0274121ac0cba0f107203841820af054f883901a00c1057828411c041d6065d0e283c41c20de06082779f87101fc0fc06001e0040011e203b81a80d0067827c13a084ed60f1070830415e0990408106aa071015a04101d80bc052011d6065d07f83f41e20c102080c7fc1c80d4068033c19a08e02776a35787100fe06402080c005ffe0e7072035019e0c705d82deaa071023c07f030807c022004cb80fe07e83e415c08502080fefc071025011805402600b0041da06783141780bb04f8274133c507f83f41c00c105d82781397401aa0cc064030408201c00c4d816c03e01b80c8052019003f2037c1a80c50608274132084ba00ff07e83b81c80d4060807b5418209c024010405802800e702357871023c06102a007c01dc406002000f2058020809c0336004001f40e206102a80640238d81fc0f005b01c008203f017de025007903b01c40820290137f83e41e20c90500278132094aa81c40a080c005e02000f8013fc1fa0f907703781ae0c5054db81fc0d604101d80dc06002fc0036010407603801780b4049fe0f107203841a80b7057f883901820b705782a41097401fa0c104e8230110018ff07883901bc0d406082ee000ff07703901a80b704ffe83341920ad05482301117e03f81e40c205b01d80dffc1fa0e407083501820afd6065d0e283c415e04e020f101fa0b005682a413e099ea074039016e0b005482225006501b80c005e0290047c02dc13807802080f8023c506f03041780bb04f8277641ae0be05b82c8132036b002000c205e02480640230007f83b81c80de05d82dfc41c20de06a032418209de205f80fe07903881ac07d1002800bc05a020008802fc01c00ce064014409e0119701b808202f013007c023c406001fc0e205e02080bff81e00e0057020408202ec505e02e814009e04e8217fc1f20e406f03501820b7ea06482dc1520a60520223fc1f20be05b82c812c036,0x17cd175d16ed167d160d15a9154314e0147a141413b0134a12e4127e121b11b5115210ec108610200fbd0f590ef30e8f0e2c0dc60d630cfd0c990c350bcf0b6b0b080aa20a3f09dc0979092308cd0874081e07c70771071a06c4066b061405be0567051104ba0464040d03b60360030902b2025c020501ae0158010200ac00560000)) else (if page < 27 then (0xe203e41e00e006002b813206002400b8051d58e0617007201f40f2071035019809e030eac7032aa04b025007103780f007002d014eb032e871428208003881b80c205e018008300100071027813408a04101f00bc040011f907b03601a80cc062830417008402080c357155038a0c0027810407c03c018006402355022206e02f010407c02f010007c022004cba1c50a7038019c06e03001780a00490075d008c02f014009a04600e004001900b0022ec16e08003f81b80bc04101d80dc06002fcba1c50bf04001fc0e5070833810003ed600ff07803b81bc0d505d020408203fd605f907883801820b805b82bc1020418003fc1fa0f107203501700b705780db8185e02e0079038818409203801b80c35785e01c008003c81c40c005a02480df5787101fc0fc03c818409204101800bffc1fa0f1072035018a0c105782a410955038811e08c04400a003000f8064023fa0f907503981c00d906403141820bce046af2aa071023c118030807c032011ff07e83e41e00cf062827c13a0990484001840bc050024810407c03c01800671b17e41fe0f9077037c1a80c105f00dad407141980c804f0270038012008803f2e07141fe0fd07703501820ae05600ae000f107203841a80c506082bc15a084cb85f809702e815806e01f00bc02200ee046af06001e40c204f026810407c03caa81c409704a022002f014808002200cd6217e06a02000fe07d032015009e03ec0040014008203c01c00c002200e00455409704a00ca03b01b80c005e029008f703781b80d0067833417609f04e813b000a004101f00f007003000880300117e02200e006a030409e04d020803b579740afc55508c03800f202000cff83c41c80d406803141820ad0426af0e2050410006102d0140082023fd07883b81c80d4062830415a084cba1c509b016807c03801b808c03fc407e839019a0c905682a4118088f206102f014009204101f00f0061fa0e106f03501980c506082f013b55038812808c00c005202000c802a6c12805b01bc0ce03e01b80c0053c507f83e41c80d406082dc13a099e801c409704a01c006001780a4023d00e046af0e205f02f007d03c8187b81bc0d0067832418a08f044813ba01bb4aa81c409704b005e02d008f1428011e02080f807803800f804fc41c80e106a03141820af0548213811abc38817c0bc01f40f206102a55408801c40c2029010007c02200ceac7030be01f40f40790388198083c40a082000e206503080e0028011c004001e40ae04101f00f006e019c0040014008203e018004401c008c004001840aa050022810407c030f206102f01600a004101f00f00617009701f40e206702780f805e011c003e81840bc0500268104070030,0x1ed01e451db81d2b1c9e1c141b8a1afd1a7019e3195618cc184c17cc174c16ce164e15ce154e14d1145113d4135412d7125a11da115a10da105c0fdc0f5c0edc0e5c0ddf0d5f0ce20c650bf20b7f0b0f0a9c0a2c09b9094808d9086907f60785071406a1062e05be054b04da046a03f70384031102a0023001c0015000e100700000) else (0x1fc0fc078839015e08402080472e83f81e20e40578204083ac038a10007f03841aa0c100e7f03c41c80af040810403dfc0f107202b808203efd07883901c20d4062830413bfc0f10700107a0155025c0e003701900c004f01f00ec06002f0088038009ac0cba1c507e83e41e20e406082c2000f107703ac1c00ce062830415e0ad04e8242e895501820ac05402000bc04f02080f807801fd60100078839017609e04001f40c205e02080f8079fc0f10678107c4180041ed46af2e8047813c09802a013c07c0200088013b51974bf45d10e284401e209d04c013c06002f01680800230007f83f41f20f1070035418a0bc022eb02aa07142200850278104060029008dd22d415541f00e004e02040830007f83f41f20f1072035018a09d0427f83e41e20e907203501a00c505802138a0ff07703901c00cf05d827c102041aa811e02f013c076037010007c00955025812808f017809e04501f00f007003001680a404802000f8013ab1c0c2fc12c07202ec10007f03880f807603701800b404800c9604a02000f1077034018a0c105f02bc07803801800b4053da8d5e5f82aa04b81e20ec06082900c804f01f00c005e004eac7032fd1744aa812e07882c40c804f02080f806002f0026af2e9155438814104c02000fe07103080f807002200c00478198d8ba212e05702b00e406402780f806e030009003800955038812e07b03341700ad054829c13e0300178044015da8d5e5540e204b825007202080f806002f0148080023c08d5e17004001c40cc06402800bc05a02200500180095502300cf05f02dc13e09d04d025406e02000c80471a04d825c12805b02b815006e02280f8070030014c001fe0fa07883901a80ce06082f81700b605782a6fc12e05d82dc10007f02780ec06e030017803b8187102fc17809702000fe07903880f807002fe061c40bf05e025c0fe04001e40e203e01c00bfab1abc2820e003e81e40e206002d0150076037d5e1c40a0838010006d03301900c004101780b6000ff07c83c41dc0e4070035019c0c105c02a6fc12e05d82dc10007f03700ec06e030017803aaa07102f012c08c02000f206101800b4032011ed46af2e8050407803b01b80c005a029008f6a35784b025006f03200f007003001680a7b587141fe0f1070030413807c03c013c083d58e06554097019009e03e01d80c005e004,0x1ad51a721a1919b3195d191418b1188217c1174e16b6161c157515461524148a13c9134b12cb126511e7116a10ec10790f9e0ed00e110d500c8f0bce0b0d0a5909a508f1084a07a306fe066605cc0532049803fe036602ce023401a7011a008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1776 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10711 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x5002001000000000000080000000001000000000000000020000000000020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10712 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10712 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10712 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10712 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10712 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10712 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10712 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10712 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10712 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10712 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10712 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10712 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10712 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10712 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10712 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10712 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10712 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10712 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10712 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10712 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10712 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10712 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10712 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10712 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10712 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10712 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10712 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 48, refAt (1728+i.val)<10712 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1776) : refAt i<10712 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10712, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1776) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10712, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1776
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ad0155c2fbc055707450155c00dc055704850155c36cc0557016b015540ab613d202ad839e80ab6003602ad842480ab6006e02ad839b80ab6115e05a88118c371404630bff0118c311c0463010f0118c040c046308d70118c0fe4046303fd0118c115404630b9b0118c075c046305670118c05a40463054b0118c252c0463073d0118c006c046309890118c2e9c0463073b0118c07540463022b0118c1ebc04630a7b0118c1664046305a50118c05940463042f0118c1cd4046301e90118c3344046304850118c045c046303eb0118c2fbc04630cb10118c05ac046300370118c10c404630c3501564075e0a9601d7837f8075e129601d7839e8075e150a01d7800d8075e07f201d781fe8075e08aa01d784c48075e045601d781148075e045a01d7853d8075e02fe01d7820a8075e022e01d783f68075e13d201d782178075e17da01d7846e8075e12e601d785fa8177202ff054b00bfc1be402ff073d00bfc2a1402ff001b00bfc0fe402ff03fd00bfc262402ff0ba700bfc1cec02ff022b00bfc08a402ff022d00bfc29ec02ff092f00bfc246402ff016500bfc35c402ff09f90427405a61b8a016982a5805a60df20169837f805a617fe016984a5805a602060169846b805a6021e016981fc805a607fa0169822a805a617360169839e805a6150a016984c4805a6174e0169839d805a607260169803b805a600f201698623805a603aa0169853d805a6029a016980a7805a602fa016980bb805a602d2017f808b805fe0226017f80bf8075e105a01d784b882d5202ff022b00bfc334402ff09cd00b2405a600360169822a805a60a9601698115805a6045201698116805a6188e016983d7805a607ee016981f9805a614f6016983f6805a613d201698217805a611ba016980b4805fe0512017f821b805fe0536017f860e805fe0632017f801b805fe007e017f8023836c202d30a7700b4c1d4c13ed016583a2805960df201658375805960e7a0165800d8059607f2016581fe8059613160165801b8370a021f0dc50087c2e9c021f073b0087c0e4c021f054b0087c08ac021f02290087c2ffc021f094b0087c08b4021f01030087c235c021f01d50087c2c0c021f0a7b0087c0e9c021f03a90087c1c24021f01850087c060c021f04550087c3354021f010d0087c1c14021f03f50087c043c02cb01ed00b2c2bdc02cb0b5500b2c29cc02cb017f00b2c05e41855010f86e28043e0a96010f83848043e08aa010f85d38043e0e76010f80818043e03aa010f85818043e0e7a010f83e58043e02de010f83a88043e029a010f85738043e070a07d88086c3714021b01030086c0754021b054b0086c08ac021b02290086c11e4021b05ef0086c24fc021b05990086c044c021b0dbf02024040e1b8a010383d78040e07ee010381f98040e07de010382a58040e0456010381148040e174e010385818040e1b8e010386e98040e03ae010380378040e0206010d81068043607b6010d81ee80436076e010d80c480436021e010d80a58043613fa010d823f8043603fe010d810b8043602ca010d861f804360e96010d83318043607da010d863b8043607e2010d83308043607ea010d84d7804361ad2010d842f804360ede010d84308043614aa010d8086805a614a601698487805a610a201698373808c202cb054b00b2c1bf402cb045500b2c16f402cb022b00b2c0ee402cb03b700b2c2e9c02cb094900b2c166402cb047900b2c1dbc02cb03f500b2c0fc402cb03ed00b2c1cec02cb039300b2c04fc02cb09ff00b2c251402cb038500b2c1c9c02cb0169035e4043e1b8a010f82a58043e0456010f86e98043e00de010f80818043e0776010f81db8043e0dfa010f81ee8043e07b6010f81068043e0762010f81d78043e03ae010f86e38043e1606010f853d8043e17fe010f86238043e1346010f826b8043e1406010f84a58043e1292010f80a68043e029e010f84a78043e1386010f82cc8043e03fe010f823c8043e0ede010f84ab8043e07ea010f81f88043e0ace010f81f68043e0ae6010f82b88043e1b56010f83a58043e009a06aa8037c371400df01d70037c1ebc00df03f70037c0fcc00df03ef0037c2e9c00df0b030037c07ec00df00750037c2ffc00df0c3f0037c052c00df09c10037c198c00df0c770037c189c00df06610037c0de400df006f02434040e1b8a010386e98040e03ae010386e38040e1336010383d78040e07ee010381f98040e07de010382a58040e0456010381148040e174e010385818040e1bae010380b28040e0e96010383318040e07da010381c98040e027e010381f88040e1572010381fa8040e1baa010386ee8040e064e010382a78040e093a010381ae8040e06be0103837a8040e12360103853a8040e15f6010384dd8040e1212010383cb8040e08f2010381048040e0afe010382cc8040e080e010382028040e1a82010380818043e021e04ff857f813fe0a2a04ff81c2813fe119e04ff810d813fe13de04ff84908245a064f0dd70193c2c0c064f01650193c1d2c064f03ed0193c0fc4064f03f50193c3774064f0dd30193c3714064f01d70193c152c064f022b0193c2e9c064f07af0193c0fdc064f03f30193c0fbc064f06630193c04fc064f0ab90193c238c064f014b0193c371c064f099b0193c29ec064f0d150193c2e34064f0c770193c3524064f0b650193c10cc064f09fd0193c12c4064f06610193c3134064f04350193c1e8c064f00810193c020c064f00850193c0c9c09ff0215027fc084409ff0505027fc13fc0dab0a7f036ac1b54131f050304c7c1ccc131f030504c7c17cc131f085304c7c243c131f098f038a40596174e0165861f805961bba016581fa8059607e2016580b28376607da073a80b2c2e9c02cb0dc500b2c152c02cb0dd300b2c075c02cb0c3f00b2c280c02cb040700b2c166402cb047900b2c376c02cb0dd900b2c07b402cb014b00b2c08ac02cb039300b2c04fc02cb0dd500b2c377c02cb058300b2c321c02cb045500b2c05941bc305bd06f0c1c9c1289) (ReplayFast.packedGroup 3 0x17f83d7805fe07ee017f8115805fe14f6017f82cc805fe0b4a017f80b2805fe02fe01d782178075e0e6a01d780f48075e19a201d786908075e022601d781f58075e17de01d786588075e0af601d7801b8075e186a02ae80b4c05a403af0dc500ebc152c03af06f900ebc1bac03af0bff00ebc252c03af010300ebc235c03af010f00ebc0fe403af03fd00ebc115403af0b9b00ebc1cf403af0a8500ebc006c03af098900ebc2e9c03af073b00ebc0e4c03af0c4700ebc075403af022500ebc1ebc03af03f700ebc08ac03af022900ebc29ec03af022300ebc373c03af0d2f00ebc075c046304370118c159c046305730118c08c4050f09970143c1054050f04310143c045c050f09e90143c0a1c0557))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45500ebc10bc03af09e900ebc152c03af06ff00ebc262403af022b00ebc08a403af022d00ebc29ec03af0bed00ebc25cc03af0bf502ee405fe07f2017f81fe805fe08aa017f85ff805fe02d2017f85aa805fe1b8a017f82a5805fe1296017f8081805fe11ae017f8087805fe1736017f839e805fe0036017f84c4805fe174e017f839d805fe188e) (ReplayFast.packedGroup 0 0x3af03f900ebc0ff403af07ed00ebc237403af))))
def a0 : List (Nat × Nat) := [(55,0x78838408203f), (129,0x3f81e2041), (134,0x1ac41e20e006a82f0102041), (135,0x5d007883901c00d5057021008203e), (178,0x76a3581974ba01c5070027813004f01f00c0040011), (180,0x3581974ba00fd07883901c00ae042010407c011), (191,0x3b51ac0cba5d007883901c00ae042010407c011), (235,0x1ac0cba5d0070035018206002f013c08203e01800bc02200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f80ff8023e0122008f86c08023e011e009383658024e0b52009383648024e0406009380b582fca0123022b0048c08a4012300910049c024c05570a9504b9407e614f601f986e2807e60a9601f98081807e617fe01f984a5807e6174e01f9839d807e603a201f98115807e6045201f98699807e603f202ab817e829b2050f0bff0143c018c050f00690143c1014050f01130143c1fb4050f08dd0143c1154050f042f0143c27a4050f0ba70143c1cec050f010f0143c05fc050f01690143c0fd4050f03f10143c3714050f01030143c235c050f01d50143c152c050f022b0143c08a4050f094b0143c08b4050f0b550143c0e14050f0d8d0143c15c4050f01d70143c159c050f001d0143c01dc050f00790143c311c050f07af0143c0fdc050f03f30143c29ec050f09790143c3074050f01ff0143c34cc050f05730143c0c64050f01f90143c0104050f00490143c0144050f06930143c2ba4050f05ed04e4407e61b8a01f98081807e60a9601f98115807e61a6601f985ff807e6129601f981fa807e60ace01f9800e807e6174e01f9839d807e611ae01f9853d807e603a201f982b5807e6055601f985bd807e6041601f98668807e6156a01f982cb807e60e8a01f98017807e6004a046c80e8c07b403a3039300e8c08ac03a30cb100e8c120403a3020b00e8c334403a3098700e8c21cc0b2d006985ff801a6174e0069839d801a6021e006980bf801a602d2006981fa801a607e2006986e2801a602060069846b801a603aa006982a5801a6045600698114801a6129600698116801a600c60069822a801a616aa006981c2801a61b1a006982b8801a603ae006980f6801a60ace0069800e801a60f4a006981c9801a6188e0069853d801a60b3200698497801a612a600698217801a601660069860e801a6005a0069801b801a6156a006982cb801a603d6006980f3801a60efa006983a2801a6153e006982b4801a602d600698642801a617e60069855d801a61902006981d58248200c701d70031c371400c7054b0031c2ffc00c7094b0031c2e9c00c7073b0031c043c00c7017f0031c05a400c703f50031c159c00c7001d0031c0fc400c707a50031c0e4c00c700770031c311c00c701030031c235c00c701d50031c089400c7022b0031c29ec00c702230031c34bc00c70db90031c352c00c705730031c018c00d305810034c055400d300370034c013400d300650034c24cc00d30ae30034c21fc00d307350034c03e400d300f70034c0fac00d307b50034c01a403a30b9300e8c105403a3099700e8c045c03a3077b00e8c1e0c085d006982a5801a60f4a006985d3801a60e7600698115801a614f6006982cc801a612a60069855a801a60b2e006980f5801a603ce006983be801a60e8a0069854c801a600d2042e80aac152c02ab070b00aac2e9c02ab073b00aac29ec02ab0d3700aac2f940bb5006982a5801a60dc2006982c0801a603da0069800e801a607ea006983d2801a6174e0069839d801a604560069853d801a6182a0069801b801a6009a00698032801a61ae2006985c9801a6151e00698343801a609ee0069807c801a601ee006980f5801a603ce00698180801a608f6006983be801a608da0069846d801a610e600698017801a60f26077a8031c2ffc00c70ba70031c1cec00c7010f0031c05fc00c701690031c0fd400c703f10031c371400c7054b0031c08ac00c701030031c235c00c70d2f0031c15cc00c70d4b0031c075400c70db90031c088c00c701d70031c252c00c705670031c007400c703930031c01dc00c70c470031c089400c702290031c115400c702870031c105400c709970031c045c00c7056b0031c1fb400c709e90031c10bc00c708dd0031c018c00d301ff0034c08c400d300470034c013400d305430034c360400d303410034c0d140a05006381f88018e1b8a006382a58018e0456006380818018e11ae006386978018e0ae6006382b38018e17fe006384a58018e00ee006386238018e03aa006385818018e120e006382b88018e0556006384178018e19a20063850a8018e1032006382b48018e06f2006384808018e0442006380e88018e0fae006384be8018e075a006380fc8018e02aa00638031801a603e20069803481682055705670155c371405570bff0155c01e405570c470155c040c055701d50155c05dc0557016b0155c12c405570211042140a1e08aa028780f680a1e003a028785d380a1e0e76028782a580a1e04560287811480a1e14f6028782cc80a1e125e0287821780a1e01660287811880a1e006e0287802380a1e009a0287854780a1e0d0e028782a180a1e10fe028780f580a1e03ce028783b180a1e0efa028780478370a0463054b0118c08a404630a7b0118c212417dd01d786e28075e0a9601d785ff8075e129601d785d38075e0e7601d780878075e02fe01d780b48075e07ea01d782b38075e003a01d781c98075e188e01d780818075e11ae01d7853d8075e0e7a01d786678075e11f601d785b78075e02de01d785cd8075e138a01d7864e8075e0f7601d7822a8075e12d601d786118075e0ad601d782c08075e0dc201d7846d8075e03ae023184f2808c60ac2023183bf808c608a2023180268374203af094b00ebc29ec03af011700ebc044c03af07eb00ebc279c03af08b905be405fe1b8a017f8081805fe03aa017f82a5805fe0456017f823c805fe0bde017f849f805fe0b32017f8089805fe1b72040480b4c371402d3054b00b4c2ffc02d3094b00b4c040c02d308d700b4c043c02d303f900b4c0ff402d3045500b4c2e6c02d3073d00b4c2a1402d3001b00b4c262402d30ba700b4c1cec02d3022b00b4c08a402d3022d00b4c311c02d301d500b4c1ebc02d303f700b4c29ec02d306eb00b4c1be402d3016900bfc2d5402ff038500bfc363402ff017f00ebc101403af011300ebc27a403af096700ebc075c046304370118c0a2404630c1d0118c00dc046304fd0118c165c046301eb0118c079c0463077d0118c1d14046309fb0118c009415d5) (ReplayFast.packedGroup 3 0xd8d0049c15a4012706c90049c271c0127063d053440246156a009182cb8024603d6009180178024603ce009183be802460e8a00918012811b2011f054b0047c1c2c011f0d370047c2fbc011f06a302ed401a600c6006980eb801a61b8a006982a5801a617fe006984a5801a6174e0069839d801a6021e006980bf801a602d2006981fa801a60ace0069800e801a607e200698115801a6045200698116801a600f200698623801a602060069846b801a603aa0069853d801a608aa006985aa801a6070a006986c6801a60ae2006980348023e080a008f80898023e0fda008f84f48023e085e008f846e8023e050e008f801b8023e007e008f80238023e009a008f80e88023e0ad6008f84578023e03f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d70031c075400c70a7b0031c043c00c707a50031c05fc00c701690031c0fd400c703f10031c159c00c7001d0031c075c00c700630034c01a4012306e10048c023c012300370048c0134012300590048c24cc012301d10048c2b8c0123056b0048c1cd4012303eb0048c1ed4012300910049c2e4c0127020b0049c2d5401270c850049c0e140127) (ReplayFast.packedGroup 1 0xc70ba70031c1cec00c70dc50031c152c00c7022b0031c08a400c70bff0031c252c00c7022d0031c01e400c70c470031c040c00c7))))
def a1 : List (Nat × Nat) := [(49,0x5d007883901c00ae042010407c011), (71,0x6ae2fc17402200e006a030409e041018007c02200e), (170,0x6ae2fc17402200f8070035018204f02080c002200e), (191,0x6b107883901c00d404e8210102041), (232,0x65c2e8071423c0ff07883901a80c105d827410804f01f008003e011), (280,0xba055408803801a80c1042014009e04101800b402200e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa330056c02b4027b0b55009ec0e14027b0d8d009ec10cc027b0631009ec3084083100ad81f6802b607e200ad81fa802b6131200ad837f802b6003a00ad81fc802b607fa00ad822a802b6085e00ad83f6802b611ba00ad84b9802b60ea600ad81c9802b607ee00ad81f9802b6045600ad8111802b61a5e00ad84cb802b6086a00ad8218802b60f0200ad8021802b60bba00ad843f802b6015a0d6e8051c37140147054b0051c2ffc0147094b0051c018c014703ed0051c0fc4014703f50051c075c01470a850051c02440147010d0051c043c0147017f0051c1be4014706ff0051c1bac014703f90051c0ff4014709890051c1ebc014703f70051c10dc0147001d0051c08ac014702290051c08b401470c470051c29ec014702ed0051c1664014709190051c1694014709ad0051c04f4014700370051c0134014700a90051c2fa4014707730051c32340147087f0051c0294014700a300fcc28fc03f3030100fcc0d2c03f303470473404f61b8a013d83d7804f607ee013d81f9804f607de013d81f6804f607e2013d81fa804f607f2013d81fe804f60b4a013d8399804f60b32013d82ce804f617fe013d8048804f602fe013d81ff804f6021a013d822a804f60a96013d84a5804f61312013d821b804f6003a013d8115804f60452013d8116804f6188e013d8081804f611ae013d80ea804f614f6013d8279804f609ea013d8519804f603c2013d80ee804f60f6a013d80fc804f616aa013d81c2804f61b1a013d8219804f6000a013d8318804f6084a013d820c804f606ca013d809e8330203f303ed00fcc0fc403f303f500fcc08ac03f30d2f00fcc10d403f30dc100fcc26cc0c5501d780318075e07da01d781f88075e07ea01d786e28075e0a9601d785ff8075e012201d780868075e021e01d780bf8075e0dfe01d781fc8075e07fa01d7822a8075e129601d783d78075e07ee01d7821b8075e003a01d786238075e03ae01f980fc80a1e009a0287810180a1e0fda0287821780a1e11ba028783a980a1e0e8e025381f68094e07e2025381fa8094e07f2025381fe8094e0fda0253846e8094e08aa025382178094e0a960253837c8094e0dfe025383d78094e07ee025381f98094e150e025383b28263204070dc50101c040c040701d50101c152c0407022b0101c045c040701130101c105404070db90202407e617fe01f981f6807e607e201f981fa807e6012201f980bf807e6021a01f986e2807e60a9601f984a5807e6131201f983d7807e607ee01f9821b807e6003a01f98623807e6020601f9846b807e607e601f98115807e614f601f98279807e6146601f980f0807e6173201f985ec807e61a5e01f983c0810d203af03ed00ebc0fc403af03f500ebc0fe403af03fd00ebc371403af054b00ebc2ffc03af094b00ebc1ebc03af03f700ebc10dc03af001d00ebc08ac03af022900ebc08b403af007900ebc311c03af010300ebc0fcc03af03ef00ebc29ec03af02ed00ebc246403af0b4700ebc26b403af0a3700ebc28cc03af043100ebc00fc03af004d00ebc016403af016700ebc2e441511010f81f68043e07e2010f81fa8043e07f2010f81fe8043e08aa010f86e28043e0f5e010f81fb8043e086e010f82a58043e17fe010f84a58043e188e010f81f98043e07de010f85d38043e14f6010f832b8043e150a010f80878075e02d201d780bc8075e0bde01d783f68075e085e01d7837f8075e0df201d785198075e11ba01d7802682fea02f30dc500bcc152c02f3094b00bcc040c02f3011700bcc044c1b05016986e2805a60a96016984a5805a60206016983d7805a607ee016981f9805a607de016985d3805a602d2017986c1805e602260179833a805e604a6073280b4c2e9c02d3021f00b4c045c02d30dbb00b4c094c0e65010f85d38043e08e6010f81f68043e07e2010f81fa8043e07f2010f81fe8043e0a96010f81158043e0452010f81168043e0f5e010f81fb8043e07e6010f81f78043e14f6010f82cc8043e1232010f82d28043e12c6010f823c8043e0e66010f837c8043e084e010f83da8043e1ae20a328086c0244021b03f90086c0ff4021b04550086c040c021b08d70086c3714021b01d50086c05bc021b08d30086c20bc021b082d05aa402461b8a009182a580246129600918081802460dbe0091823c802460bde00918086802460b320091808b802460226009181c98360a00c70dc50031c152c00c70bff0031c252c00c70c470031c040c00c708d70031c08ac00c702290031c2e9c00c70a7b0031c1cec00c703930031c018c012301d90048c26fc012305830048c153c0123035d0048c0d7c012304550048c2e6c0123073d0048c006c012300690048c1bd4012306e30048c0fd4012305670048c0244021f00930087c00b4021f00370087c0134021f09330087c2b8c021f07350087c0fac021f07b50087c043c02d309bd00b4c101402d3013d00b4c05e402d307cd00b4c044c02d30a9f00b4c2dec02d307ed00b4c10bc02d3098700b4c23741b01010f86e28043e0a96010f85d38043e0e76010f80818043e11ae010f81158043e137e010f82c18043e08aa010f85cd8043e00d2010f837a8043e0e7a010f81ac8043e06ba010f81c98043e1296010f803c8043e03aa010f81128043e14f6010f81118043e1966010f84cb8043e1506010f86438043e0ad6010f80bc8043e103e010f8105820ba0127054b0049c1bd4012703f50049c0fc401270b870049c006c0127022b0049c26fc01270d370049c2fbc012706a305c4402460a960091837a8024607ea009181f8802460dc6009185c38024600360091811580246137e009183d2802460b06009180ec802460452009181168024614f6009182cc80246125e009183b18024612a6009186b88024613ee009184ed802461b7a09848034c371400d3054b0034c08ac00d309bf0034c0e4c00d301030034c235c00d302250034c11e400d305ef0034c24fc00d305990034c045c00d301130034c0e1400d309cd0034c265c00d30b7b0034c05e4190d) (ReplayFast.packedGroup 3 0xb5d0051c10bc014704310051c32c4014701670051c33440147065f0051c2a84014700410051c01440147005b0051c2e441511006385ff8018e1b8a006382a58018e00c600a381f68028e07e200a381fa8028e021a00a380878028e014600ad803481bd2014700630051c2ffc014703ed0051c0fc4014703f50051c04340147010f0051c0244014703f90051c0ff4014704550051c37140147054b0051c252c014709890051c1ebc014703f70051c10dc0147001d0051c08ac014702290051c08b401470c470051c040c014708d70051c0754014702250051c0fcc01470a7b0051c05fc014703ff0051c1bfc014701d70051c2a14014700a30056c080c015b07ed0056c10bc015b08dd0056c25cc015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74b0051c0fb4014703f10051c0fd401470bff0051c2e9c014707af0051c0fdc014703f30051c0fbc014706630051c02440147017f0051c1be4014706eb0051c10dc0147094b0051c0434014706610051c007c014703f90051c0ff4014704550051c08ac014702290051c08b4014700790051c311c014701030051c1664014709650051c24640147) (ReplayFast.packedGroup 0 0x1470dc50051c152c01470b030051c018c0147))))
def a2 : List (Nat × Nat) := [(49,0x3c41c80e0057010407c011), (52,0x6b107883901c009e04e8214102041), (72,0xcba0f10700354102041), (73,0x1ac0ba0110070030410a04f02080c003e011), (81,0x3b503c41c80e0057021008203e), (134,0x19741e20e4070027c102041), (180,0x1dacaaa0f10700270102041), (188,0x1dac1e20e004e02040c2041), (257,0x76b07883901a809d04202040c2041), (297,0x6b02e8955025c0e006081b80c004101f00c005e00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa386978313201370b03004dc37140137054b004dc040c01370063004dc2e9c013707af004dc0fdc013703f3004dc0fbc01370663004dc0e4c0137016d004dc235c013701d5004dc08ac01370487004dc0de401370cb5004dc2d0401370abb004dc358c01370c4d004dc37341699008d861f802361606008d86e2802360f5e008d81fb8023607e6008d81f7802360cc2008d81fa802360206008d80ea802360a96008d837c8023619ce008d8202802361b92008d8619802360862008d806d82db200ef0dc5003bc152c00ef001f003bc040c00ef08d7003bc08ac00ef0009003bc275c00ef03ed003bc0fc400ef03f5003bc009400ef0c3f003bc2c0c00ef07af003bc0fdc00ef03f3003bc0fbc00ef0ba7003bc198c00ef0229003bc08b400ef0063003bc309c00ef0661003bc2a1400ef01d5003bc05b400ef014b003bc121400ef065f003bc0e4c00ef03f9003bc0ff400ef0455003bc29ec00ef0081003bc037c00ef0715003bc2bd400ef064f003bc1ccc00ef0853003bc2a6c00ef0487003bc0de400ef0cb5003bc2d0400ef0abb003bc358c00ef0dcb003bc37341699005181fc8014607fa0051822a8014616060051853d801460b32005184b28014608f20051857a80146085e00518375801460df20051806d82a82004b0dc50012c1ebc004b03f70012c0fcc004b03ef0012c30fc004b0b030012c040c004b01d50012c05b4004b014b0012c2e9c004b06630012c1214004b065f0012c0ca4004b01f70012c0894004b054b0012c08ac004b02290012c29ec004b093b0012c319c004b0ca70012c31e4004b04790012c17bc004b00df0012c3064004b05990012c0234004b0bf10012c24dc004b00cb0012c3414004b009b0284400261b8a0009808180026003e000980b68002602960009846b8002603aa000982a58002604560009811480026174e00098581800260e76000983a58002607260009861f800261296000981168002600c600098004800960b06002582a780096093a0025822a800960942002585cd800960962002584bf8009619e6002582378009607be00258643800960292002581de8232200130b030004c37140013054b0004c040c0013001f0004c08ac001302290004c1d2c00130c3f0004c252c0013022d0004c018c001300510004c01dc001300790004c07540013016d0004c052c00130ba70004c1cec001304850004c1d14001308d70004c29ec00130c270004c1cf40013001b0004c028c001302030004c2dec0013020b0004c0024004b007d0012c00dc004b0d170012c0744004b04fd0012c165c004b063b0012c15ac004b00330012c0094015b002f0056c1c5c015b0c2f0056c11b4015b042f0056c1ed4015b064f0056c1cd407d500098581800260e960009861f800261b8a000982a580026020600098115800260452000984a580026045a0009803180026174e0009839d80026040600098613800260e7a0009800d8002607ea000981f88002600f6000980ea8002602da000980a580026090a000983a28002611ae000980478002608aa000984f480026001200ad85aa802b6070a00ad86c6802b60ae200ad860e802b603fe00ad86db812c200130dc50004c152c001302290004c30fc0013007b0004c29ec0013094b0004c006c001309790004c040c001308d70004c05b400130b7b0004c082c001303f50004c0fc4001300790004c07540013014b0004c1214001303930004c08940013022b0004c2c0c001302230004c356c00130d2f0004c265c001305710004c2854001305730004c15ac0013058b0004c0024015b03190056c11b4015b0c1b0056c076c015b0041054e4028e160600a383a58028e1b8a00a382a58028e187e00a384a58028e003e00a385d38028e0e7600a380818028e045600a381148028e045a00a380318028e184e00a3839e8028e003600a383d28028e00a200a381fa8028e07e200a3803d8028e03aa00a380b68028e029600a382428028e0e8a00a3853d8028e0b3200a384a98028e014600ad801b802b603a200ad82cb802b60cfe00ad831d802b60ad600ad80f3802b60ad200ad8457802b606f200ad85a0802b60e2e00ad86b1802b616aa00ad85f9802b6190200ad81d582482014705990051c2c0c0147074b0051c006c0147054b0051c023c014704550051c24bc0147042f0051c02cc01470c1d0051c08c41309006380b68018e02960063846b8018e03aa006381158018e0452006385ac830aa00a30b030028c1d2c00a30c3f0028c2e9c00a3073b0028c371400a3054b0028c043400a300510031c01a40de9005186e2801460a9600518581801460e960051861f80146129600518086801460e7a00518542801460036005181fc8014607fa005180488014600f6005180818014603aa0051800f8014602da005180a580146174e0051839d80146090a005183a28014614f6005180bf801460dd60051837c8014602ca005181018014613d2005184b38014600a20063801b8018e0ee60063827e8018e13f60063801282baa00a30b030028c1d2c00a3001b0028c152c00a309890028c2fd400a306a302ee4007e1b8a001f83d78007e07ee001f81f98007e07de001f82a58007e174e001f85818007e17fe001f80318007e0e96001f83318007e07da001f81f88007e07ea001f80868007e003e0051803481bd2003f0dc5000fc1ebc003f03f7000fc2c0c003f0063000fc1d2c003f03ed000fc10dc003f054b000fc2ffc003f094b000fc0fcc003f03ef000fc0fc4003f03f5000fc0434003f0661000fc007c00a303f90028c0ff400a304550028c024400a30ba70028c198c00a303930028c311c00a301030028c235c00a3022b0028c29ec00a3017f0028c1bac00a306ff0028c1be400a300a30028c080c00a307ed0028c10bc00a309f10028c237400a307530028c094c00a300510056c2fa4015b07730056c07ac015b01e70056c1dd4015b077d0056c121c015b065f0056c05ac015b03790056c18ec015b0b7b0056c2aec015b05a90056c00cc045d) (ReplayFast.packedGroup 3 0x9510426402b61b8a00ad82a5802b6001200ad81f6802b607e200ad81fa802b6187e00ad83d7802b607ee00ad81f9802b607de00ad8581802b6020600ad80ea802b6003e00ad80b6802b6029600ad85d3802b60cc600ad8242802b60cbe00ad846b802b6045600ad84eb802b6004a00ad8114802b6045a00ad8031802b6184e00ad8330802b600a200ad8194802b600ee00ad85e7802b6014600ad8202802b6013600ad8013802b6150a00ad853d802b6015a010f86268043e1a66010f86188043e03fe010f85fb8043e0b0a07888056c235c015b01d50056c0e04015b0d8d0056c240c015b01ff05764028e020600a3846b8028e1b8a00a383d78028e07ee00a381f98028e0a9600a381158028e1ab6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14b0046c2e9c011b06630046c1214011b065f0046c152c011b022b0046c08a4011b08d70046c0024011b09d70046c0fb4011b03f10046c0fd4011b00250046c08b4011b00630046c309c011b06610046c0ca4011b00770046c2f3c011b009b0046c009c011b00510046c2a14011b0a7b0046c0234015b00ad0087c0364021f00db0087c2974021f) (ReplayFast.packedGroup 1 0x46c3714011b07af0046c0fdc011b03f30046c0fbc011b0c3f0046c2c0c011b01030046c0754011b001f0046c05b4011b))))
def a3 : List (Nat × Nat) := [(4,0xba00f1072038008203e), (15,0x1e20e407002b808203e), (18,0x65d078838015e080027010407c03c), (40,0x1da8cba1c5070020009e04101f007c032010), (49,0x38a0ff07883901c00d5067030415e090), (59,0xa083c41c80e0042020008203e), (70,0x55407883901c0084040018408203e), (77,0x1e20e4070033815e08402080d8062010), (81,0x7e83c41c80d40578210082031)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6581168019601220065803c8019600f60065822a80196003e006580818019611ae006584eb8019603aa0065853d8019602f2006582cc8019608f200658375801960df200658018801961542006585aa80196006e006581c2801961b1a006583c6810ca00a30ba70028c11cc00a30dc50028c1ebc00a303f70028c0fcc00a303ef0028c05a400a305a50028c258c00a307330028c109c0f69003586e2800d60706003582a5800d6004a003584a5800d60012003581f6800d607e2003581fa800d6005a00358542800d6045600358114800d6045a00358086800d601220035803c800d600f6003581fc800d607fa0035822a800d6003e00358081800d611ae003584eb800d603aa003583d7800d607ee003581f9800d614f60035801a801460bde0051837c801461aca0051821c8014600a2006585aa801961b1a006582198019616ae006583c680196086a006583d180196006e0065801f80196008e0db08028c0fb400a303f10028c0fd400a306f90028c2a1400a303f70028c0fcc00a3022b0028c356c00a30cd70028c10cc00a304310028c1e3400a3003705d4400d6174e003586e2800d60f5e003581fb800d607e6003581f7800d612ce00358399800d6084e003581c1800d60a9600358012800d6129600358004800d607da003581f8800d607ea00358016800d6150a00358115800d6045200358116800d6021a00358048800d600f20035803d800d607f2003581fe800d608aa0035800f800d602060035846b800d613ae003580ea800d614f6003580bc800d60b320035823c800d60df2003586b2800d608720035801a8014616aa005186c6801460866005185ab801460f1a0051821a801460f460051801b80146007e00518023836c2006b03ed001ac0fc4006b03f5001ac0fdc006b03f3001ac08ac006b0d5b001ac335c006b0433001ac10c4006b078d001ac00dc1869002d8004800b607da002d81f8800b607ea002d8012800b6021a002d8048800b607f2002d81fe800b61b8a002d83d7800b607ee002d81f9800b607de002d85d3800b60cae002d8016800d60e8e0035810182d1a005b0dc50016c152c005b00090016c0fb4005b03f10016c0fd4005b00250016c0244005b010d0016c1ebc005b03f70016c0fcc005b03ef0016c2e9c005b06570016c05fc005b06f90016c1bac005b01030016c0754005b001f0016c05b4005b014b0016c1214005b065b0016c252c005b09890016c08ac005b02290016c08b4005b00790016c01ec005b03f90016c0ff4005b04550016c235c005b09d70016c29ec005b05b70016c00c4005b0b550016c0e14005b08f10016c3634005b0d4f0016c3594005b04330016c1e34005b002d001ac00fc006b0047001ac0164006b0065001ac02a4006b0051001ac09ec006b020b001ac01dc006b0431001ac0c7c006b0cd3001ac2d8c006b046d001ac0c2c006b00350046c029c011b047702d4401de07e600778219801de07da007781f8801de07ea007780fb801de09020077852b801de1326007783d1801de103a007785cf801de1ade05dc8028c001400a30dc50028c0e1400a3054b0028c1bac00a3007b0028c0fe400a303fd0028c040c00a301d50028c08ac00a30a7b0028c080c00a305990028c100400a304950028c10b400a301b30028c0eac00a30d750028c131400a301fd0028c084400a3082702ee400c607da003181f8800c607ea0031837c800c60b6e003180b6800c602960031846b800c603aa00318115800c61ab600318697800c608660031821a800c60f46003183c6800c6000a0031841c800c6007e00318023800c613c200318108800c603e2003184f9812d2004b00090012c0fb4004b03f10012c0fd4004b03f90012c0ff4004b0dc50012c007c004b01030012c235c004b054b0012c08ac004b09d70012c05b4004b014b0012c0754004b07af0012c0fdc004b03f30012c0fbc004b02290012c2e9c004b0b030012c29ec004b0c3f0012c198c004b04850012c197c004b03290012c00940063022d0018c01440063054f0018c1274006306f50018c26ec0063090f0018c17bc0063061f0018c2be400630bfd0018c037c006300d90018c036c00630bcf0018c01dc00630a530018c1c3c00630a830018c18ec0063003102c8401de1b8a00778581801de174e007783d7801de07ee007781f9801de07de00778331801de072600778081801de03aa007782a5801de18ca00778449801de167e007781c0831a200a30b030028c371400a3054b0028c040c00a3001f0028c08ac00a302290028c235c00a300090028c275c00a303ed0028c0fc400a303f50028c009400a3022d0028c018c00a307af0028c0fdc00a303f30028c0fbc00a30c3f0028c075400a3016d0028c052c00a30ba70028c198c00a304850028c197c00a303290028c29ec00a30c270028c198400a30051003bc01dc011b0bcf0046c026c011b03d90046c009c011b00a30046c1014011b00ad0046c10c4011b008d006ec243c01bb09f1006ec1bb401bb0c33006ec161401bb00db006ec0374021f0d2d0087c345c021f07330429402361b8a008d83d7802360012008d81f68023607e2008d800f802360a96008d8115802360452008d80818023611ae008d84eb8023607ea008d801280236045a008d85818023600c6008d81fb8023607e6008d81f780236187e008d80ea8023602da008d80a580236174e008d833180236090a008d832f802360652008d803b80236179e008d804d8023607b2008d8056802360862008d805180236184e008d833080236004e008d85428023607f2008d81fe8023608aa008d810c80236011a010f82f78043e0466010f82178043e0df2010f84888043e0cfe010f802d8043e0d3a010f83468043e03e2010f810e8043e096e010f84ce8043e077e09388056c028c015b0dc50056c040c015b016d0056c052c015b08d70056c0754015b07af0056c0fdc015b03f30056c152c015b022b0056c295c015b0c4d0056c0e04015b09030056c1ea4015b0d990056c071c1191) (ReplayFast.packedGroup 3 0x3f50018c00b400630a850018c006c006309890018c08ac006302290018c08b4006300910018c01e40063007b0018c0fe4006303fd0018c11540063001f0018c040c006308d70018c275c0063016d0018c0754006307af0018c0fdc006303f30018c0fbc00630ba70018c29ec006300510018c00d4006306550018c0194006305ef0018c10bc00630031003bc166400ef0b55003bc2dec00ef0385003bc363400ef0d4f003bc10cc00ef067f003bc00dc0f19006586e2801960f5e006581fb8019607e6006581f780196174e006580048019607da006581f88019607ea006581fc8019607fa006580128019600a20065801a801960caa00658016801960a96006584a580196131200658115801960452))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x358697800d608660035821a800d60f46003583c6800d6006e0035801f800d6008e0db08018c37140063054b0018c00940063094b0018c0024006303ed0018c0fc40063) (ReplayFast.packedGroup 0 0x3581f6800d607e2003581fa800d60df20035846b800d6045600358114800d61ab6))))
def a4 : List (Nat × Nat) := [(18,0x1e20e4070020008203e), (22,0x7883901c008402080f803c011), (24,0x7883901c009c042010407c011), (26,0xd605fa2e8955038a0ff07e83c41c80d406082bc10805e02780f8078038018008003e011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7290013c26fc004f02010013c08b4004f007b0013c01bc004f0ba70013c1cec004f06570013c2744004f0d4d0013c0fb4004f06dd0013c10dc004f09730013c2f6c004f09a105c0400960012002586e2800960206002580ea800960f5e002581fb8009607e6002581f7800960a960025811580096174e002585818009617fe0025861f800960296002580b68009618e2002580d8800960cc6002583138009607260025809f8009606e2002581c08009606f20025800f8009611ca002586ea80096196200258253800960e1a002581d980096077e0798800fc04fc003f01b1000fc052c003f0cf7000fc295c0ea1000986e2800260206000980ea800260a960009811580026045200098581800260012001f85d18007e07b6001f81ee8007e076a001f80c38007e17fe001f803a8007e00f2001f84a58007e045a001f82508007e129e001f83818007e18de001f810b8007e029e001f80be8007e02ee001f800f800960ede002581fa8009607e2002581f6800960e96002581fa8009607e2002582b8800960ace00258623800960a96002581148009614d60025800e80096183a0025801f80096009a0025802c800961a8e002586cd8009606de0a8a800fc3714003f054b000fc08ac003f0009000fc040c003f01d5000fc0f74003f0b03000fc0f6c003f0229000fc2e8c003f0bff000fc252c003f022d000fc1284003f0703000fc05f4003f017b000fc0ec4003f03af000fc11e4003f05ef000fc24fc003f0599000fc044c003f03e5000fc355c0809000986e2800260206000980ea800260f5e000981fb8002607e6000981f7800260a96000985818002611ae000980048007e00ea001f85ff8007e187e001f80a58007e0e96001f86128007e07da001f80318007e1852001f86168198200130dc50004c1ebc001303f70004c0fcc001303ef0004c2e9c00130b030004c0024003f03ed000fc0fc4003f03f5000fc0094003f0091000fc00c4003f002d000fc198c003f001f0013c27c4004f020304b24007e0012001f86e28007e0f5e001f81fb8007e07e6001f802d8007e0866001f81f78007e0062001f80168007e1606001f80818007e03aa001f800f8009e02da002780a58009e174e002783318009e090a0027832f8009e07da002781f88009e07ea002780128009e021a002783308009e0122002780bf8009e008e002782438009e004e002f82a5800be0df2002f84a5800be150a002f8115800be0452002f8116800be00f2002f803d800be07f2002f81fe800be08aa002f846b800be13ae002f8112800be14f6002f8488800be0cfe002f801c800be0082002f8024800be00ce002f8055800be006a002f8217800be0b32002f8440800be08da002f8032800be16aa002f81c2800be00d2002f852b800be1862002f843c800be005e0b628034c10cc00d303ed0034c0fc400d303f50034c08ac00d304350034c1e8c00d30dad0034c2e7c00d301ff0034c029400d30d6f0034c02640bb9006581c98019607da006581f88019607ee006581f980196045600658111801961a5e006584cb80196086a006583d18019608620065843c80196150207e4802dc00c400b70dc5002dc152c00b7022b002dc08a400b70025002dc252c00b7022d002dc002400b703ed002dc0fc400b703f5002dc024400b703f9002dc0ff400b70455002dc007c00b70103002dc235c00b701d5002dc356c00b70381002dc363416a900358018800d6005a00358581800d6003e00358004800d607da00358012800d607e2003581fa800d60122003585d3800d61b8a003583d7800d607ee003581f9800d607de00358331800d602fe00358023800d6090e00358086800d60cc200358081800d603aa003580b6800d6029600358242800d60cbe003582a5800d6129600358542800d60df200358488800d60cfe00358055800d600ce0035802d800d6009200358020800d6007200358013800d60dfe00358115800d6045200358116800d600f20035803d800d607f2003581fe800d608aa0035846b800d613ae0035853d800d6040600358376800d6006a006585aa80196070a006586c6801960866006584408019608da00658028801961b0a0065869180196086a006582d88019614ae006586188019610f206da8028c1bfc00a306eb0028c0fe400a303fd0028c029400a309750028c02640bb9003581f6800d607e2003581fa800d60df20035837f800d60dd6003581fc800d607fa0035846b800d60456003586ad800d61a5e00358219800d6086a00358440800d61b0a00358236800d6014a003584ba800d6013205dc8018c0024006303ed0018c0fc4006303f50018c00940063010d0018c37140063054b0018c1bd4006304790018c17bc006300690018c05e40b31002d8004800b607da002d81f8800b607ea002d8012800b60122002d86e2800b60a96002d84a5800b600f6002d800f800b60f5e002d81fb800b607e6002d853d800b6005a0031800d800c6150a00318018800d602fe0035801a80146008e0051821c8014600a20065833f80196006e00658351801961322006582ee801961112098c8028c371400a301030028c075400a3001f0028c05b400a3014b0028c121400a300090028c0fb400a303f10028c0fd400a300250028c024400a303f90028c0ff400a307af0028c0fdc00a303f30028c0fbc00a309d50028c080c0cb1004786e28011e06f20d64801ac3714006b054b001ac0024006b03ed001ac0fc4006b03f5001ac0094006b0091001ac00c4006b017f001ac1be4006b094b001ac00b4006b0a85001ac006c006b022b001ac08a4006b022d001ac01e4006b007b001ac0fe4006b03fd001ac1154006b001f001ac040c006b08d7001ac275c006b016d001ac07dc006b01d5001ac1ebc006b03f7001ac0fcc006b0a7b001ac00d4008f0b550023c0e14008f08f10023c3634008f0d4f0023c10cc008f078d0023c00dc008f00470028c13f400a308550028c2b8400a303030028c0c2400a30c310028c10c400a309950028c1e8c0a01) (ReplayFast.packedGroup 3 0x3f10016c159c005b03ed0016c0074005b073b0016c1cf4005b03930016c04fc005b09090016c23e4005b0aaf0016c14fc005b01e10016c082c005b01ff0016c07ac005b04f30016c00dc09f9002786e28009e0a96002781158009e137e002781ce8009e0752002781d38009e004a002780048009e0206002780ea8009e16060027836f8009e08f2002782cc8009e004e002d81c9800b6027e002d867b800b614e6002d8557800b602ce002d841e8250a004f0dc50013c1ebc004f03f70013c0fcc004f03ef0013c152c004f06df0013c1824004f07330013c182c004f06070013c11e4004f02290013c08ac004f01830013c0614004f0a550013c2554004f00250013c252c004f0b950013c0024004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d50017c0fbc005f022b0017c1bd4005f0b5b0017c2e34005f06550017c241c005f0d330017c10cc005f04350017c00141031002d80b5826e2004f0dc50013c152c004f00250013c252c004f007b0013c0024004f006f0013c040c004f01d50013c08ac004f0ba70013c29ec004f03990013c0ea4004f039d0013c1ca4004f00270016c0fd4005b) (ReplayFast.packedGroup 0 0x17c1cec005f08e50017c235c005f))))
def a5 : List (Nat × Nat) := [(4,0x3c41c0041), (15,0x1c507f83c41c20d506082bc13a090), (18,0x3c4100041), (19,0xf106a82b8082011), (22,0x8003fc1dc0e406f03501820b7), (23,0x6b032e97e838a0ff07883901c20d40608270076037017807002200e), (40,0x3b51ac0cba1c50a703380dc05e028013c01c00b)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x753001ac1ddc006b0841001ac013c006b004d001ac229c006b05c70146400be1b8a002f8004800be004e002f81c9800be0206002f82a5800be0456002f8114800be003e002f80c3800be11ca002f81ee800be1a4e002f80c4800be07b6002f85d1800be004a002f84a5800be00f2002f803d800be03aa002f8581800be14f6002f83b7800be14d6002f81fa800be07e2002f82b3800be07da002f800e800be005e003584a1800d6070a003584f5800d61562003581f2800d6174a003583a2800d6040a003582b8800d6142a00358364800d6141a07a68017c3714005f054b0017c0094005f094b0017c08ac005f01030017c007c005f0ba30017c1dbc005f03f50017c159c005f001d0017c0fc4005f03ed0017c0f74005f03db0017c29ac005f09570017c2694005f00270017c08a4005f01870017c0624005f03bb0017c0edc005f06fd0017c0834005f022d0017c01ec005f00090017c01bc005f0b030017c29ec005f05990017c27b4005f07630017c36ac005f004d0017c27dc005f06430017c1c44005f073d0017c2714005f09cf0017c2e941429002786e28009e0a96002781158009e003e002781db8009e07ba002781ed8009e0206002785d18009e004a002784a58009e00f6002780048009e00de002783d78009e07ee002781f98009e07de002785d38009e0e76002783ed8009e07da002781f88009e086e002781fa8009e0ede0027823c8009e13a2002782cc8009e004e002f8017800d60862003585bf800d6009a0035861e800d6072208628017c3714005f054b0017c08ac005f001f0017c040c005f0ba30017c08a4005f00250017c252c005f022d0017c2454005f00090017c0754005f03890017c2e84005f01670017c250c005f03850017c0f94005f01a703934009e174e002786e28009e0f5e002781fb8009e07e6002781f78009e003e002782a58009e0e76002781f68009e07e2002781fa8009e0ede002784e88009e0c160027823c8009e0456002780818009e17460027821b8009e0fb6002781ee8009e07b6002781068009e004a002784a58009e00f6002780048009e00de002780a68009e1b5200278026830f2003f0025000fc0024003f0dc5000fc040c003f01d5000fc1ebc003f03f7000fc0fcc003f03ef000fc152c003f022b000fc2e9c003f0b03000fc007c004f074b0013c198c004f03ed0013c0e4c004f013f0013c0fc4004f03f50013c009c005f08e50017c32c4005f091f0017c3254005f0cf10017c0e5c005f04790017c321c005f0b6f02cc4009e1606002783a58009e07da002781f88009e07ea002780048009e1b8a002785d38009e0f5e002781fb8009e07e6002781f78009e0cc60027809f8009e0726002780128009e0206002780ea8009e0a96002781158009e074e002781d48009e073a002784df8009e19ee002785578009e0dbe002785398009e02ce0027841e8009e08f2002784a181662003f0103000fc235c003f0dc5000fc152c003f0025000fc252c003f0009000fc01bc003f01d5000fc1ebc003f03f7000fc08ac003f0ba7000fc009c003f014b000fc05b4003f001f0017c2394005f0cb70017c32a4005f0cb10017c2dec005f04a70017c12a4005f05990017c0874005f002f001ac0e4c006b013f001ac247c006b0c95001ac189c006b0397001ac11d4006b0381001ac0d54006b070d001ac1eac006b03bf025b400be08f2002f80a5800be07e6002f81f7800be0e76002f81f6800be07e2002f821c800be07ea002f81fc800be0dea002f867a800be0dd6002f85ad800be07fa002f85c1800be0866002f832a800be0cae002f838881ada003f0dc5000fc152c003f0025000fc252c003f007b000fc0024003f006f000fc040c003f07af000fc0fdc003f03f3000fc0fbc003f022b000fc08a4003f0ba7000fc2c0c003f0a7b000fc0804003f09bf000fc1ca4003f001f0017c195c005f073b0017c006c005f03ed0017c0fc4005f03f50017c1b7c005f0b950017c11e4005f09d10017c1664005f0ceb0017c1954005f002f001ac10c4006b0031001ac00dc006b06a3001ac30ec006b08490666400c60c76003182c781642005f0dc50017c152c005f0ba70017c2c0c005f01030017c0024005f001f0017c1cec005f03ed0017c0fc4005f03f50017c1b7c005f04790017c1664005f07af0017c0fdc005f03f30017c0fbc005f09d10017c1ca4005f06570017c08ac005f02290017c0614005f01830017c244c005f09bf0017c0e9c005f03a10017c0804005f014b0017c0094005f094b0017c01ec005f006f0017c0754005f02250017c29ec005f0a570017c1cb4005f0c3d0017c250c005f00370017c2bf4005f084d029a4009e02060027846b8009e1b8a002782a58009e0456002781148009e004a002784a58009e045a002780048009e03aa002785d38009e160600278013800be11ca002f8658800be005e003181fa800c607e2003181f6800c60e76003181c9800c6027e0031848f800c6192a003181cb800c61426003184e5800c6190e003180b7800c6124a04a48017c3714005f01030017c009c005f00090017c2394005f0cb10017c0094005f01d50017c152c005f022b0017c00bc006303930018c04fc0063091f0018c325400630cf10018c0e5c006304790018c321c00630b6f02cc400be1b8a002f8081800be03aa002f846b800be004e002f8004800be11ca002f8016800be1962002f82a5800be004a002f84a5800be00f6002f8037800be0f5e002f81fb800be07e6002f8115800be174e002f839d800be07da002f81f8800be086e002f821c800be0862002f800e800be005e0031823c800c60c0e00318391800c60b32003185bd800c602ee003180ba800c60062003580ec800d60a9e0035824e800d61236003584a6800d61b4a00358026830f200630dc50018c040c006301d50018c235c006300090018c23940063002d0018c32c4006300250018c01e40063054b0018c08ac006307af0018c2e34006309070018c34cc006304b10018c084410c9) (ReplayFast.packedGroup 4 0x1ac3714006b054b001ac08ac006b0229001ac007c006b0187001ac0024006b0027001ac04fc006b0103001ac0754006b0025001ac0e4c006b08e5001ac0f74006b0d27001ac00bc006b0479001ac1664006b0943001ac251c006b08ed001ac248c006b01ff001ac0e14006b03e3001ac0874006b0189001ac2c0c006b03db001ac27ac006b0ba5001ac2ac4006b060b001ac2e8c006b020d001ac252c006b022d001ac01ec006b006f001ac1ebc006b03f7001ac0fcc006b03ef001ac29ec006b0861001ac158c006b0035001bc0fb4006f0433001bc10dc006f0439001bc0074006f0753001bc00ec006f0841001bc1aa4006f0b4b001bc0174006f09f7001bc0cdc0e0100358017800d61b8a003582a5800d6045600358114800d6003e003580c3800d60206003580ea800d6004a00358004800d6004e003581c9800d611ca003581ee800d61a4e0035823c800d60b32003584a1800d6128e00358430800d60ac6003581ed800d614aa0035809f800d611da00358491800d603fe00358465800d6040e003581c2800d607ca00358102800d6031200358581800d613d6003585d2800d61562003585d1800d6041a003584a5800d600f20035803d800d600de003583d7800d607ee0035853d800d6126a003583a2800d60b6e0035801a800de142a0037827a800de0f4e0037801b800e603ca00398579800e6026204e2801ac16dc006b060b001ac11e4006b0437001ac10e4006b))
def a6 : List (Nat × Nat) := [(15,0x3c41c8041), (19,0x788270082011), (23,0x35803c4082011), (24,0xd6211e02a013c07c03b010007c03200e), (26,0x32e83c4082011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378403800de19d20434801ac0fbc006b0ba7001ac0804006b073b001ac0fb4006b03f1001ac0fd4006b03f9001ac0ff4006b0bad001ac195c006b0455001ac10bc006b0053001ac3114006b0087001ac0214006b08a1001ac1034006b0029001ac07bc006b036b001ac10d4006b0787001ac010c006b0693001ac150c08d9002f8100800be00a6002f8622800be01f6002f8043800be010a002f8041800be00fa002f8204800be064a002f85d3800be0e76002f81f6800be07e2002f81fa800be07f2002f81fe800be08aa002f859a800be08fa002f8207800be081a002f8239800be07fe002f81fd800be07ee002f81f9800be07de002f8004800be14f6002f82cc800be10d6002f82d2800be10b2002f84b1800be085e002f85d6800be0e66002f805f800be0cae002f8213800be167a002f83da800be1a32002f821a800be0716002f81b5800be0052002f8214800be003a002f807a800be0b3e002f839282472005304830014c102c0053037b0014c1cac005307570014c2e9c0053073b0014c0fb4005303f10014c0fd4005303f90014c0ff4005304550014c2cd40053040f0014c0024005308d10014c2924005301a50014c009400530a510014c136c005301cf0014c071c005303c30014c22fc10b50025823e800960906002582058009600a6002585d38009603a600258234800961476002585de81952003f040f000fc0fbc003f0a7b000fc007c004b07e90012c009c004b038f00124009e080e002780298009e188a002780858009e01f6002780438009e010a002780418009e0812002781928009e1896002785d38009e0e76002781f68009e07e2002781fa8009e07f2002781fe8009e08aa0027859a8009e08fa002784508009e081e002782068009e0816002781f78009e0012002783278009e0f16002786ca8009e0e66002785b58009e16d2002780798009e082a002782138009e061a002780f28009e08b2002784528009e1b16002783da8009e171e0027821a8009e017e002784c18009e06d602548012c29ec004b07e90012c0f14004b04070012c0804004b00530012c3114004b010b0012c037c004b04090012c0c94004b0c4b0012c2e9c004b073b0012c0fb4004b03f10012c0fd4004b03f90012c0ff4004b04550012c2cd4004b047d0012c1034004b0b670012c00940829001f81008007e00a6001f86228007e020e001f807d8007e010e001f80428007e0106001f82048007e064a001f86258007e174e001f839d8007e07da001f81f88007e07ea001f81fc8007e07fa001f822a8007e166a001f82418007e081e001f82058007e08e6001f85ba8007e07de001f80048007e14f6001f82cc8007e10d6001f82d28007e10b2001f84b18007e085e001f85d68007e0e66001f805f8007e084e001f859e8007e0f6a001f81bd8007e1a32001f821a8007e0716001f81b58007e0e56001f800f8009e19de002785de8009e1a260027832a8009e0e9e002784468009e0966002786ae8009e023a0260800fc2e9c003f073b000fc0fb4003f03f1000fc0fd4003f03f9000fc0ff4003f0455000fc2cd4003f0409000fc0c94003f0009000fc21ac003f0053000fc3114003f0087000fc020c003f00fb000fc1664003f042f000fc02fc003f0b3d000fc2164003f0085000fc11cc003f0963000fc0fbc003f05a5000fc1ccc003f0427000fc1ed4003f0d19000fc10d4003f036b000fc103c003f038b000fc102c003f037b000fc0804003f0bad000fc195c003f047d000fc120c003f001f0013c11a4004f0a3b0013c2ef40ca90025802980096174e0025839d8009607da002581f88009607ea002581fc8009607fa0025822a80096166a002586228009602160025804380096105200258204800960816002582068009619760025810080096010a002580418009600fe002581928009608fa002582418009605d6002580048009614f600258217800960b36002582f38009611ba0025864580096083a002583f880096102e0025868c800961a7a0025812c8009604ae002583748009603ca002581cf80096111a00258235800960a4e0025812f800960aaa0025851880096043a0492800fc0f04003f0053000fc3114003f00fb000fc021c003f0085000fc020c003f007f000fc1024003f0325000fc2e9c003f073b000fc0fb4003f03f1000fc0fd4003f03f9000fc0ff4003f0455000fc2cd4003f047d000fc2284003f0483000fc102c003f0473000fc0fbc003f0009000fc1664003f086b000fc1694003f0859000fc258c003f042f000fc02fc003f0733000fc2cf4003f0427000fc1ed4003f0d19000fc10d4003f06e9000fc0794003f039f000fc2234003f03a5000fc3434003f046b000fc2b6c003f06bf000fc098c003f0649000fc227c003f0215025e40026174e00098581800261b8a000982a5800260f5e00098114800260456000981fb8002607e6000981f7800260206000980ea800260012001f80378007e004a001f803d8007e1296001f800f8009e041a002785d18009e07b6002781ee8009e0312002780c38009e11ca00278013800a60e9600298331800a607da002981c9800a61a4e002981f8800a6086e002981fa800a60ede00298430800a614aa0029823c800a60c1600298487800a60b32002983a9800a60db2002984a1800a6070a002984f5800a61562002984a3800a607c60029832f800a6174a00298251800a6090e002982b1800a6043a00298014800be144a002f83bb800be00ba07008013c040c004f00090013c3714004f054b0013c08ac004f02290013c007c004f01870013c2394004f01890013c0f74004f03db0013c2e8c004f020d0013c0094004f094b0013c01ec004f006f0013c0754004f0b030013c29ec004f00270017c0e4c005f013f0017c349c005f002f001ac11e4006b060b001ac1664006b0943001ac27ac006b0ab1001ac251c006b0ba5001ac23b4006b0923001ac07fc006b0035001bc0fd4006f03f1001bc159c006f06c9001bc2854006f001d001bc1d4c0c45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x25805780096010e002580428009601060025803e8009608120025819280096174e0025839d8009607da002581f88009607ea002581fc8009607fa0025822a80096166a0025845080096081e00258206800960816002581ff8009607f6002581fb8009607e6002581f78009600120025853d80096085e002582cd800960b3a002585d68009611ba0025832b8009600720025801a8009608520025800e800960166002582c6800961a7e00258279800960a16002581e780096108e002580ee80096040a002581048009601ea0025807c8009601ee0025820e80096102e0025868c800961a7a0025821a800960ba60025812b8009606d6002581bd80096004a003f8202800fe0d9e003f811e800fe0e9e003f8446812ca004b040f0012c0704004b03c50012c009409cd003581f7800d6174e0035839d800d607da003581f8800d607ea003581fc800d607fa0035822a800d6166a00358029800d6188a00358217800d60b3a0035801c800d60402003585d6800d60cae003583ab800d6081e00358206800d6081600358004800d611a2003580d2800d6006a003f81c7800fe02ba0a50801cc037c0073008b001cc11f400730ba7001cc1cec007303ed001cc0fc4007303f5001cc0fe4007303fd001cc002400730a7b001cc1fc4007307b5001cc02fc00730427001cc1ccc00730317001cc34c4006f08c1001bc22b4006f033b01e7400d600a600358622800d6081a003585d3800d60e760035801a800de0866) (ReplayFast.packedGroup 0 0x96005e002581008009600a6002586228009601be))))
def a7 : List (Nat × Nat) := [(4,0x1e2041), (15,0x17e83880fe07003541800ae04e010405e011), (18,0x3811ac03880ff07203801aa0c004e010405e011), (19,0x3b59c0cbf41c407f03801800ae04e010405e011), (20,0xba45540e203fc1c80e006a833c1800bc054829013e09c030810405e011), (23,0x3b51ac03880ff07203801aa0c004e010405e011), (27,0x38816009d02000c205b02800f8054020), (28,0xba45550e205041380800308104024011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e90023c102c008f0b350023c014c008f0c450023c1674008f00390023c00d4008f04330023c0dec008f059b0023c2374008f010b0023c037c008f00870023c0214008f007f0023c312c008f047d0023c120c008f040f0023c1034008f04090023c0024008f041d0023c0124008f0d190023c09a4008f04350023c1d84008f0047002cc0dac06ed004f82058013e0812004f806a82082008f01e50023c1024008f03250023c2e9c008f073b0023c0fb4008f03f10023c0fd4008f03f90023c0ff4008f00090023c29ec008f00470027c2ce4009f06550027c14c4009f03570027c11ac009f08910027c0d6c009f025f0027c34ac04c9004985d3801260e76004981f68012607e2004981fa8012607f2004981fe8012608aa0049821780126064a004982398012616ea004980048012614f60049856482d9a008f040f0023c102c008f00090023c2e9c008f00b70023c02ec008f02650023c097c008f0a390023c32b4008f01210023c1edc008f07bf0023c04a4008f01410290400a60816002985d3800a60e76002981fd800a607ee002981f9800a607de002981f6800a607e2002981fa800a607f2002981fe800a608aa0029859a800a600a600298622800a6085e002982ce800a600720029801a800a60866002981bd800a6020e00298043800a6010a00298625800a6090600298239800a616ea00298004800a614f600298435800a610b20029805f800a61a320029821a800a606d600298017800a60cae002980148011e0e72004786778011e0a5e0047868e8011e06ee004783338011e03ca0ada8017c01f4005f0cbf0017c00640b3d002985d3800a60e76002981fd800a607ee002981f9800a607de002981f6800a607e2002981fa800a607f2002981fe800a608aa0029859a800a600a600298622800a6085e002982ce800a600720029801a800a6086600298043800a6010a0029842c800a61a320029821a800a606d600298004800a610d6002982cd800a6081200298192800a608fa00298207800a6081a00298205800a60052002f859c800be171e002f80f2800be0a62002f8686800be03b2002f835f800be0b5607788014c2e9c0053073b0014c0fec005303f70014c0fcc005303ef0014c0fb4005303f10014c0fd4005303f90014c0ff4005304550014c2cd4005300530014c31140053042f0014c1674005300390014c00d4005304330014c021c005300850014c216400530d190014c10d40053036b0014c00240053086b0014c1024005303250014c11f40053040f0014c102c00530a7b0014c136400530c9f0014c2b1c00530bbd0014c1064005306550014c047400530ca50014c14e400530b230014c2324005307f50014c13b40053037505804009607fe002581fd8009607ee002585d3800960e76002581f680096086e0025802980096188a0025808380096010e002580428009607e2002581fa8009607f2002581fe8009608aa0025859a80096081e002582068009607e6002581f78009600120025800f80096005e00258012800a60c9e002983c5800a60e660029801f800a60052004781c78011e0716004782028011e086a0047835a8011e100200478441818fa007f0ba7001fc109c007f0009001fc1e2c007f0053001fc3114007f00fb001fc0224007f0409001fc0c94007f073b001fc0fb4007f03f1001fc0fd4007f03f9001fc0ff4007f0455001fc2cd4007f047d001fc1ed4007f0675001fc0c34007f030f001fc0cc4007f00bf001fc3434007f0acf001fc269c0f0500298004800a6004a002983c5800a600a600298622800a6010e0029803e800a6081200298192800a6174e0029839d800a607da002981f8800a607ea002981fc800a607fa0029822a800a6166a0029823e800a6114200298206800a607fe002981fd800a607ee002981f9800a614f60029801a800a6086600298014800fe0852003f800e800fe016a003f807a800fe1a7e003f8279800fe168a003f843f800fe008a05f2801ac014c006b0c45001ac1034006b0807001ac33a4086900298004800a6004a002983c5800a6005e00298029800a6188a00298042800a6174e0029839d800a607da002981f8800a607ea002981fc800a607fa0029822a800a6166a00298241800a6081a00298205800a607fe002981fd800a607ee002981f9800a607de002981bd800a6006a00298202800a6008200298395800a60052003f863e800fe0cae003f8524800fe034a003f826d800fe11de003f81e1800fe035208c28014c102c0053037b0014c00240053078b0014c014c00530c450014c02040053007f0014c01f4005304830014c0fec005303f70014c0fcc005303ef0014c2e9c005300bf0014c00fc005304150014c0f0c005300290023c0ddc008f06570023c35641119004180f78010606d600418302810d2006b08d1001ac0024006b0025001ac1e2c006b002f001ac1d5c006b0053001ac3114006b00fb001ac1024006b0325001ac312c006b0ba7001ac1cec006b03ed001ac0fc4006b03f5001ac0fe4006b03fd001ac1154006b0b35001ac103c006b040b001ac0ffc006b03fb001ac0fdc006b03f3001ac0fbc006b090b001ac0704006b0415001ac00d40083003f0020c31f4008302670020c195c008308dd0020c0694008304bf0020c267c008300e10020c03bc09f5003f8205800fe06f6003f8004800fe0f16003f81cd800fe00a6003f8622800fe01f6003f8204800fe064a003f8625800fe174e003f839d800fe07da003f81f8800fe07ea003f81fc800fe07fa003f822a800fe166a003f81fd800fe07ee003f81f9800fe07de003f8581800fe1ac2003f85de800fe0832003f832a800fe111a003f8442800fe023a003f8256800fe0966003f8096812aa006b03c5001ac2344006b040f001ac102c006b073b001ac0fb4006b03f1001ac0fd4006b03f9001ac02e4006b00bd001ac02fc006b041f001ac0974006b0267001ac0674006b0613001ac2374006b09a9001ac2324006b08e1001ac267c006b01ab001ac0634099d) (ReplayFast.packedGroup 3 0x1780438005e07fe001780148005e080e001784148005e0812001782058005e081a0017865d8005e07f6001781fb8005e07e6001781f78005e085e001782ce8005e00720017801a8005e12ce001782cd8005e01f60017806f8005e012e001781928005e18960017845d8005e1142001782078005e14f6001782148005e008e0017805f8005e159a001780798005e1916001784528005e09f6001786c58005e0bce001782238005e0892001782d58005e002e004983688012618b2004983af8012609960049828d8012605ee0049806281462008f03ef0023c2e9c008f073b0023c0fb4008f03f10023c0fd4008f03f90023c0ff4008f04550023c10bc008f04070023c013c008f06570023c29ec008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10b000bc021c002f0ba7000bc1cec002f03ed000bc0fc4002f03f5000bc0fe4002f03fd000bc1154002f0b35000bc103c002f040d000bc102c002f0409000bc0ffc002f0029000bc101c002f00170023c00741b2d001780298005e174e0017839d8005e07da001781f88005e07ea001781fc8005e07fa0017822a8005e166a001786228005e0216) (ReplayFast.packedGroup 0 0x2f0053000bc3114002f))))
def a8 : List (Nat × Nat) := [(11,0x70235807101fc0e407003501800bc04e010405e011), (18,0xd601c407203801aa0c00570270082011), (23,0x5540e205040a0030017808003e011), (26,0x2fd1744aa81c402080bc052011), (31,0x7032d415543880e004e010405e011), (32,0x5fa2e884b01520a503e81c407602f), (39,0x7100fe06102080bc03e011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4981fa8012607f2004981fe8012608aa0049859a8012608fa0049820780126081a004980e0801260092005d863e8017604ce005d832b8017611ba005d84698017600b6005d847f80176097e005d821480176042e005d800e80176016a005d83928211200b70599002dc242c00b70415002dc102c00b70409002dc06f400b7099f002dc232c00b706a7002dc07d40fe9004982cc8012612160049820a80126174e0049839d8012607fe004981fd8012607ee004981f980126006a00498219801260012004983c58012600a6004986228012601f6004980438012600fa0049820480126064a004986258012608fa0049845080126081a004982058012607da004981f88012607ea004981fc8012607de0049853d80126017e0049856180126177a004980178012608320049832a801260cae004983a7801260092005b82148016e003a005b807a8016e1a7e005b82798016e168a005b843f8016e008a05f28024c0474009300530024c2ef40093040f0024c07040093040b0024c0dec009307570024c3114009300890024c021c009304090024c0c9400930c4b0024c11f4009308ff0024c0874009301bd0024c0544009309270024c232c00930b310024c081c009307f50024c1efc009301f50024c0db40093048d0586400a600a600298622800a601f60029806f800a6010e0029803e800a6174e0029839d800a607da002981f8800a607ea002981fc800a607fa0029822a800a6166a0029823e800a6081a00298205800a607fe002981fd800a607ee002981f9800a607de00298004800a614f600298217800a60b36002982ce800a60072002984b3800a6006a00298219800a60052004980248016e080a005b80238016e0852005b800e8016e15a2005b80598016e0d9e005b82cf8016e0cae005b83a78016e0caa005b802d8017601ea005d8681801760c66005d83f38017610fe005d839280176008a044a802dc2e9c00b7073b002dc00d400b70433002dc0fb400b703f1002dc0fd400b703f9002dc0ff400b7059b002dc237400b70757002dc014c00b70c45002dc041c00b70087002dc021400b70c4b002dc120c00b7040f002dc115400b70009002dc107400b70d19002dc347400b70435002dc174c00b70269002dc23cc00b70a1f002dc071c00b70147002dc232c00b7013700b14011e11aa00468024c00a4009303ff0024c0fec009303f70024c0fcc00930ba70024c1cec009303ef0024c0fb4009303f10024c0fd4009303f90024c0ff4009304550024c2cd4009300530024c31140093042f0024c1674009300390024c00d4009309670024c166c009304010024c1d5c009300fb0024c037c009300870024c01f4009304090024c0c9400930c4b0024c11f4009308a10024c103c0093040d0024c102c00930a7b0024c242c009301c10024c105400930bbd0024c012400b700bf002dc2b1c00b7002f002dc195c00b70059002dc10a400b7001d002dc03d400b70b79002dc34fc00b7059f002dc18cc00b707e7002dc1c9400b7044302864016611fe0059810e80166037a005980dd80166124e005984658016611920059856a8016603260059829280166041206788024c2e9c0093073b0024c0fb4009303f10024c0fd4009303f90024c0ff4009304550024c2cd4009300530024c0ffc009303fb0024c0fdc009303f30024c0fbc00930c450024c10bc0093059d0024c00e4009300290024c242c009304150024c2ef40093040b0024c00d4009304330024c0dec0093059b0024c2374009307570024c037c009300870024c02140093007d0024c1024009303250024c11f4009308a10024c1034009300090024c29ec0093041d0024c3464009304350024c012400b30429002cc007400b30ad1002cc02cc00b30d45002cc34fc00b304f3002cc1d3c00b30265002cc077400b301e1002cc34ac00b30b13002cc097c00b30209002cc297c0e2500498207801260382004985d3801260e76004981f68012607e2004981fa8012607f2004981fe8012608aa00498217801260eae0049862580126166a00498205801260812004982398012616ea004980048012611fe0049856480126037a004980dd80126175a004984658012611920049832b80126028e07f48014c2e9c0053073b0014c0ffc005303fb0014c0fdc005303f30014c0fbc005303ed0014c0fc4005303f50014c0fe4005303fd0014c115400530b350014c014c00530c450014c10bc0053059d0014c00e4005300350014c10cc005300fb0014c021c0053007d0014c11f40053040d0014c002400530a7b0014c21ac005308590014c02fc0053002f0014c195c005308d30014c00a4009300470024c10a40093001d0024c03d40093059f0024c1c941239004783ab8011e081e004782058011e155a004784688011e09b6004780df8011e11de004786708011e0286004780d48133a00530ba70014c1cec005303ff0014c0fec005303f70014c0fcc005303ef0014c014c00530c450014c0fb4005303f10014c0fd4005303f90014c0ff40053059d0014c00e4005300350014c10cc005304550014c021c005300850014c216400530d190014c10d40053036b0014c103c0053038b0014c29ec005300090014c21ac005300bf0014c00bc005306570014c01f4005304090014c0c940053047d0014c102c0053090b0014c327c00530ac70014c2ef4005304190014c19540053074f0014c0474005305390014c3294005308f50014c2c8c0053049f0014c1fd4005301e10014c232c005304f30014c06f40053001d050d4005e004a001781ff8005e07f6001781fb8005e174e0017839d8005e07da0017821b8005e07e60017800b800a6004e0598800bc014c002f0c45000bc021c002f0085000bc2e9c002f073b000bc0fb4002f03f1000bc0fd4002f03f9000bc0ff4002f0455000bc2cd4002f040f000bc0ffc002f03fb000bc0fdc002f03f3000bc0fbc002f0a7b000bc10bc002f059d000bc00e4002f00170014c0e3c0053038b0014c1fa4005304350014c21641a31) (ReplayFast.packedGroup 3 0x3f9000bc0ff4002f0455000bc0ffc002f03fb000bc0fdc002f0437000bc014c002f03f3000bc0fbc002f0009000bc29ec002f0409000bc1034002f08a1000bc11f4002f0b35000bc3114002f0325000bc01f4002f0087000bc0094002f00170014c00a4007f064f001fc1e2c007f0733001fc00fc009300350024c10cc00930049002ec011c00bb0429002ec007400bb00b5002ec03d400bb0d3f002ec13cc00bb0b45002ec21fc00bb004502f9401260052004981ff8012607f6004981fb8012607e6004981f7801260c9e0049839980126007e00498004801260f16004983ab8012600a6004986228012601f60049804380126081200498192801261896004985d3801260e76004981f68012607e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2583798009618a2002580368009600d600258466800960f7e0025842b8009606de002581c78009609ba00258096800960f5a002581be800960ba2002580ab800961196002584388009602b200258397800961936002580dc800961192002581b080096182e0025826c8009603860866800bc2e9c002f073b000bc0fb4002f03f1000bc0fd4002f) (ReplayFast.packedGroup 0 0x2585d3800960e76002581f680096086e00258004800961606002580fd8009618da))))
def a9 : List (Nat × Nat) := [(11,0x6b00e203901c00c00570270082011), (18,0xc6c0fe07e83901c00d406783141800ae04e021008203f), (35,0x3880ff07e03c01c80e006a033c1800a9), (44,0x1b68d5e1780b003fc1f40e406a033c17c0bb05b827c1000790308140070020), (45,0x75638187102f012e07f83f41ee0e406a027c10007101f00e006002f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x201003ac01dc00eb073d003ac019400eb03fd003a401de081600778204801de001200778027801de104200778362801de0cca05bc803ac068400eb03c5003ac0da400eb0a41003ac311400eb0087003ac020c00eb007d003ac103c00eb038d003ac120c00eb040b003ac29ec00eb0b73003ac04bc00eb04e1003ac078400eb0d43003ac2c2400eb0571003ac159400eb037b003ac1ba400eb0a27003ac2ed40ae5006581f6801961482006586228019602160065806f80196010e0065804280196081e006581c6801960812006581928019618960065823e80196081a006580048019614f60065822a80196175a006585b88019610d600658593801960e7a0065868c80196082a006582b98019619d20065844e815c200c702010031c290400c70c450031c041c00c700fb0031c021c00c700850031c020c00c7040f0031c0e3400c704090031c0c9400c70c4b0031c228400c704830031c103400c7040b0031c0fec00c703f70031c0fcc00c70a7b0031c0fc400c703f50031c0fe400c703fd0031c115400c70bad0031c16f400c7042f0031c018c00cb0065003ac02fc00eb0069003ac101c00eb0749003ac216400eb092f003ac04bc00eb0b3d003ac01bc00eb0cef003ac34740ccd006f81bd801be06d2006f81e2801be0342006f8374801be06ee006f8270801be086a006f80f7801be03c2006f80218140200cb03f90032c0ff400cb059d0032c1ed400cb04550032c10bc00cb05bd0032c166c00cb02010032c290400cb0c450032c042c00cb00df0032c103c00cb038d0032c102400cb03250032c312c00cb047d0032c228400cb040d0032c0fec00cb03f70032c0fcc00cb03ef0032c002400cb0a7b0032c236400cb06650032c2dc400cb07f30032c1fa400cb0b670032c179c00cb05bf0032c23f400cb0b730032c04bc00cb04150032c1ccc00cb04250032c289c00cb00250032c35440831006381f88018e07ea006381fc8018e07fa0063822a8018e085e006382de8018e0402006385d68018e0b36006385208018e188a006380838018e18960063853d8018e00c60065803480196080e0065842c8019600ca006f8677801be1a3a06668032c0fc400cb03f50032c0fe400cb03fd0032c0da400cb040f0032c0e3400cb03fb0032c0fdc00cb03f30032c0f1400cb00650037c019c0e79006982f38322a00cf04550033c290400cf0c450033c021c00cf00850033c020c00cf047d0033c120c00cf040b0033c29ec00cf08590033c368400cf0d190033c10d400cf06e90219401960342006581e280196017e006581f88019607ea006581b4801961482006586228019601f60065803e80196081e006581c6801960812006581928019608fa0065845d801961142006580048019614f600658097801960092006582708019609b2006580f08019609d200658279801961a720065810a801960b560065827c801960fbe0065817a801960c36090c8031c0fe400c703fd0031c115400c7042f0031c16f400c702010031c2eb400c7059b0031c0da400c70a410031c311400c7010b0031c037c00c700870031c021400c700830031c01f400c7040f0031c0e3400c704090031c0c9400c70c4b0031c11f400c704830031c103400c7040b0031c002400c70a7b0031c236400c706650031c2dc400c707e90031c2d9c00c70cbb0031c20a400c70d190031c0f1400c704150031c11ec00c70d3d0031c009400c700490031c09b400c706e90137401260342004981b480126081e004981c68012616e60049809780126144e00498270801260832004980f0816d2004b00bb0012c314c004b05a7020c4005e07fe001781fd8005e07ee001781f98005e07de001780048005e174e0017853d8005e0e76001781f68005e07e20017821b8005e07ea001780298005e002e002582088009608260025836f800960df20025853e80096004a0049846880126007e004980248018e0c9e006382cc8018e0f16006383998018e00ba0063808c8018e16a6006385cb8018e0cea0063832a8018e065200638031801960cae00658542801961ae200658351801960b8e05dc8031c2e9c00c7073b0031c0fb400c703f10031c0fd400c704110031c262400c701710031c05cc00c704310031c2a3400c70c37063d401760012005d82088017614fa005d800e801760452005d80298017614f6005d862a801761aee005d835c81772009304130024c234400930ba70024c1cec009303ed0024c0fc4009303f50024c1b7c009308d50024c0024009304110024c29f4009306f90024c1bac009309890024c0fe4009303fd0024c1154009300530024c0ffc009303fb0024c0fdc009303f30024c0fbc00930a7b0024c10bc0093058d0024c012400bb0227002ec046400bb0a11002ec2d4c00bb082f002ec1fc400bb0655002ec0ca400bb005d0031c195c00c70d710031c1a8c00c705c702ee401760012005d85d3801760fe2005d8208801760e76005d81f68017602e2005d80b98017604b6005d861b81d9a009304110024c2e9c0093073b0024c0fb4009303f10024c0fd4009303f90024c0ff4009306eb0024c1634009300090024c29ec00930c550024c28d400930d7903f8400fe174e003f839d800fe07da003f8004800fe03f6003f8636800fe0de6003f855483142004b00170012c2e9c004b073b0012c0fb4004b03f10012c0fd4004b03ff0012c0fec004b03f70012c10dc004b00090012c1044004b0a7d0012c1bfc004b06eb0012c1bd4004b06df0012c2624004b03f90012c0ff4004b04550012c014c004b09410012c2bbc004b0025001fc2d7c007f0b61001fc1e2c0051002585d3800960e76002581f68009607e2002581fa8009607f2002581fe8009608aa0025800480096128200258208800961312002582098009604560025821b8009600a60025853d8009600e600258012800fe080e003f839c800fe173a026a8014c0fe4005303fd0014c11540053042f0014c0024005309410014c1bfc005304110014c29ec00530b5f0014c28bc080d) (ReplayFast.packedGroup 3 0x75803e801d6081e007581c6801d6090600758206801d608160075853d801d612ce0075839a801d600ea0079805f801e6005e0079839e801e611fa00798097801e608e2007985de801e60006007980f0801e609c200798609801e60412007981d1801e60342007981e7801e60fd20079839c801e619de007985d8801e60b7a007982b9801e60d8600798674801e60dd202988001c290400070c450001c01f4000704090001c0c940007047d0001c228400070a7b0001c13cc00070d390001c000c0b55007581f6801d612ce0075839a801d6040200758520801d600120075853d801d600ee0075839e801d611fa00758238801d6177a0075803a801e60e7200798174801e60bf602e6803ac0fb400eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xadf003cc237400f30009003cc107400f308fd003cc1d1400f30a41003cc311400f3007f003cc103c00f3038d003cc29ec00f305bf003cc11ec00f30735003cc0fac00f307b5003cc0c3400f309ab003cc31d400f30c57003cc15cc00f30235003cc22740475007581f6801d606d200758100801d6148200758622801d601be00758043801d6010a) (ReplayFast.packedGroup 0 0x3cc0fb400f3))))
def a10 : List (Nat × Nat) := [(1,0x5540e203000a0041017806402200c), (11,0x35803901c00c00570270082011), (18,0x68832e87101f20d504e81840a2011), (20,0x702358197438a0fe070030015c06e028010407c030), (31,0xc6c1c507f83901c00c0057027008203f), (36,0x3441974aa81c408803f41f20d504f82740a004e01800bc040011), (46,0xd6065d0e2830010007102080f805e011), (49,0x1c08d105f90e203f81c00d506002b813a080027010405e011), (50,0x70235797e0aa81c407f03f41c00c004e82000e006102a010405e011), (51,0x76a35797e8ba25540e203d0178094039010405e011), (52,0xe046af0e203000fe071030815008202f), (55,0x17e8ba212c07e83541780b705902a413a09a01e00ec06002f), (58,0x1c08bf05540e203f81c00d50600274100061027010405e011), (59,0x1c407f01c00c205402080bc03e011), (60,0x6ed2fc15543880fd04f82740fe0700350198082011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9182058024606f60091853d8024614820091862280246017e009180178024608aa009182de8024600fe0091820780246071a0091820480246064a009180488025e0cb6009785de8025e0ffa009783b08025e171e0097844b8025e03ca009780db8025e0286009780d48025e10b6009782688025e040a009780ee813c20123036b0048c02fc01230a410048c3114012300df0048c103c0123038d0048c1024012303250048c312c012308a10048c102c012300090048c29ec0123088f0048c0d9401230bcb0048c09dc01230b8f0048c086c012302830048c1a24012308b70048c09d401230b0f0048c047401230207058040236017e008d81fe802360b36008d82148023612ce008d852080236188a008d80858023601f6008d80438023600fa008d820480236064a008d8625802361176008d845080236081e008d8206802360816008d81ff8023607f6008d81fb8023607e6008d853d8023611fa008d85b980236011a009183a280246006a00918219802460122009782038025e1976009784148025e01e6009780348025e114a009786c58025e09f60097862c8025e0ebe009782d58025e08a60097817d816d2012308fd0048c02fc0123059b0048c115401230a410048c31140123010b0048c03ec012300870048c02140123040f0048c0e340123040d0048c236c01230d190048c2cdc0123089d0048c0244012f08a5067140246017e0091822a802460b7a0091852080246188a0091807d80246010e0091820480246064a0091823e80246081e009182068024608160091853d802460ffa00918563802460496009185968024616560091835f8024608f60091807080f4a011b040f0046c04bc011b0a410046c3114011b007f0046c01f4011b038d0046c102c011b04090046c29ec011b00030046c3674011b01e10046c1384011b01a30046c107c011b08a30046c00340b55007581fc801d607fa007582cd801d611ba0075822a801d60b7a00758520801d6188a00758085801d601be00758043801d6010a00758041801d600fe00758207801d6071a00758204801d6064a00758625801d608fa00758241801d6081a00758205801d600120075853d801d60cca0075820e801d610d60075865d801d6105200758027801d61a32007583f4801d608f60075869e801d600f6007583fb801d612da007583b0801d600ea008d81368023604de008d81b5802360dd2008d844b802361796008d80f280236036e008d80a1802360352008d811f8023609a2008d82638023603ba008d8102813c200eb0a41003ac103400eb0c45003ac020c00eb0087003ac102400eb040b003ac32ec00eb03f9003ac0ff400eb0455003ac166c00eb08dd003ac002400eb041d003ac042c00eb0829003ac11ec00eb0d3d003ac021400eb0d19003ac103c00eb038d003ac0fec00eb03f7003ac0fcc00eb00750046c10d4011b089d0219401ee0012007b8435801ee08aa007b82de801ee064a007b853d801ee15920b66803ac23f400eb03f9003ac0ff400eb0455003ac16f400eb0a41003ac311400eb00df003ac01fc00eb040f003ac0e3400eb0409003ac0c9400eb0009003ac29ec00eb0745003ac2ef400eb07f7003ac25b400eb0a29003ac106400eb05b9003ac179c1931004b85208012e188a004b80438012e08fa004b80048012e00c6004b81f68012e009600758217801d608aa00758459801d612d6007582b7801d600ea007b83f7801ee0e7e007b83da801ee01e6007b81f5801ee08be0734803ac237400eb03ed003ac0da400eb0a41003ac311400eb0087003ac021400eb0083003ac01f400eb040f003ac0e3400eb0483003ac102c00eb0a7b003ac01d400f70c7d003dc1cf400f708fd003dc04bc00f70745003dc01ec011b07e90046c236c011b0d1f0046c15c4011b008d0048c000c012301e10048c138401230c130048c0e8c01230bb10048c1ba40ae5008d820780236025e008d81fe8023606d2008d81c6802360816008d805c80236017a008d82ba802360aca008d80cf8023612b6008d8226802360f72008d83d9802360f7e008d80948023602820520803dc0fb400f708fd003dc1d1400f7040f003dc04bc00f703fd003dc0da400f70a41003dc311400f70087003dc020c00f7007d003dc0e3400f7040b003dc29ec00f703c5003dc068400f7007b0046c1384011b00b90046c02f4011b01e10046c15d4011b05650046c350c011b095b0046c184c011b044d0046c15c4011b07b90046c1ecc011b08e10046c1efc011b01290290401d6148200758622801d6021600758043801d6010a00758041801d6090600758206801d6081600758204801d600120075853d801d605ca0075820e801d60bf60075865d801d610520075868f801d605c6007582be801d60ae2007581e2801d60d6a00758374815ca009703ed0025c290400970c450025c037c0097047d0025c22840097040f0025c29ec009700750025c2ddc00970b0b0025c2eac0097073d0025c23f400970b730025c04bc009707450025c012c011b00bf0046c01ec011b07e90046c33bc011b0b1d0046c032c1069007b81b4801ee1482007b8622801ee010a007b8207801ee071a007b823e801ee1142007b8241801ee081a007b8205801ee078a007b80d0801ee09c2007b80f0801ee106e007b82b8801ee06f6007b8374801ee06ee007b82b9801ee03de007b802181402009703ed0025c29ec0097047d0025c290400970c450025c2c2c00970bab0025c1cf4009708fd0025c1d140097040f0025c04bc00970b050025c2ddc009703690025c08040097010b0025c037c009700870025c020c0097007f0025c01f40097038d0025c1024009703250025c120c0097040d0025c102c009700090025c2d0c009706650025c1fa400970cbb0025c20a4009703c50025c0684009704e10025c0784009700790025c22cc009706c30025c1ed4009708750025c35ac00970c990025c0fac0097004b003dc281c00f70735003dc290c00f70a27003dc0dec00f706e9003dc2ed40509) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x670048c199c012301e5056d4023614f6008d852080236188a008d805f80236005e008d81fe802360b36008d84b3802360216008d807d80236010e008d803e802360812008d8192802361896008d845d802361142008d820780236081a008d82058023607fe008d81fd8023607ee008d81f980236011a0091839e80246006a009180488025e080e0097865d8025e1052009780798025e00d2009784528025e1b160097827d8025e18b2009783af8025e0b56009782298025e05f605b48048c29ec01230a410048c3114012300bf0048c00bc0123073d0048c00d4012304330048c1154012300fb0048c021c012300850048c0fbc012308db0048c3464012304350048c0244012f08a506714024606d6) (ReplayFast.packedGroup 2 0xcf0a410033c311400cf01070033c103c00cf038d0033c312c00cf03ff0033c0fec00cf03f70033c0fcc00cf0a7b0033c0fe400cf03fd0033c10a400cf04550033c166c00cf05bd0033c01d400cf008d0033c1fa400cf07390033c33bc00cf08db0033c14bc00cf0bbf0033c347400cf))))
def a11 : List (Nat × Nat) := [(37,0x1c08d101c407f03901c00d506002b813a080027010405e011), (51,0x7023581974aa81c407f03901c00d40600274100061027010405e011), (61,0x70235785f82f016007f03f41c80e006783001780bb04001e40e006102080f8076037)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f80278026e0e92009b804d8028e104200a381b28028e144600788027c2904009f0c450027c021c009f047d0027c013c014700f30051c117c0e61009b85bb8026e1482009b86228026e010e009b80408026e0812009b81928026e1896009b845d8026e1142009b82078026e0816009b853d8026e0e92009b800c8026e175a009b85dd8026e0ebe009b83fe8026e03de0b8e804bc02fc012f0a41004bc3114012f010b004bc03ec012f00df004bc022c012f0087004bc01fc012f0409004bc0c94012f047d004bc2284012f040d004bc102c012f0a7b004bc23f4012f0097004dc0ff4013703f9004dc0fd4013703f1004dc0fb401370adf004dc2c2c01370981004dc2c1401370745004dc026401370b1d004dc101c01370cbb004dc20a4013700f3004dc22940137045f004dc13ec0137044b004dc31d4013709d3004dc170c013700cb022940266065e0099801b802660f6a0099818b802660e6a03ea804bc23f4012f00bf004bc2904012f0c45004bc01fc012f0409004bc0c94012f047d004bc0fbc012f0a7b004bc01e4012f0091004bc025c01330c7f004cc01a4013300c703ae4025e16ee009785208025e188a0097807d8025e010e009780428025e01060097803e8025e081e009781c68025e0812009781928025e1142009782068025e14f6009782038025e0ffa009784978025e0b4a0097859e8025e113a0097821a8025e0f0e009780218025e10020097822c8025e1922009782a18367a012300df0048c29ec01230ad30048c032c106900798043801e60e8200798079801e608be0da68033c2ddc00cf0a410033c311400cf010b0033c022400cf00870033c102400cf03250033c11f400cf08bb0033c228400cf040f0033c103400cf040b0033c002400cf0a7b0033c199400cf0cbb0033c20a400cf004f0033c1fcc00cf012f0033c019c00f303f5003cc0fc400f303ed003cc01e401230adf0048c2c2c012309810048c2c1401230acb0048c22cc0123056f0048c1ed4012308cd0048c0fac012307350048c0c4c012303150048c1e540123045f0048c078c0123076b0048c079c0123012b0048c015c012308cb0048c03fc012301090048c081c0123059504754019e07fe006781fd8019e07ee006781f98019e07de006780048019e11fa006783e38019e081e006780978019e16e6006785bb8019e0cca006785208019e188a006780858019e01be006781c68019e18960067823e8019e081a006782058019e08120067853d8019e07f2006781fe8019e08520067803d8019e119a006783fd8019e00ce009184488024614c2009180d180246089a0091843e8024617ce009180c88024602560091838e8232a00cf08cd0033c103c00cf040b0033c02ec00cf0c530033c106400cf06730033c232c00cf01c5038c4019607fe0065800b8019600960065852080196188a0065806f8019600fe0065803e80196081e006581c6801960816006582048019614f6006584b38019600ce006581fa8019607e2006581f6801960e6a0065803280246017e00918017802460e7a0091847e8024616e6009180978024608e2009185de802460006009180f080246001a009180488025e19de009782de8025e08aa009781fe8025e0ade009782ba8025e119a009786ce8025e0bbe009782708025e1196009781048025e1766009780958025e0a0e009782b28025e17ce009783b58025e040a009780c58025e032e009780c08025e03c6009782648025e03ba04f48048c29ec01230a410048c31140123007d0048c259c012303ed0048c1cd4012300bf0048c00bc0123073d0048c23f4012304710048c000c0123000d0048c07840123040f0048c04bc01230b730048c01fc0123038d0048c102c012304090048c0244012f056f004bc15d4012f0d9d004bc068c09c1000d845180036001a05aa8048c2904012309670048c0fb4012307350048c29ec01230c450048c02fc0123002f0048c1cf4012308fd0048c11c401230bbd0048c01fc012304090048c0c940123059b0048c0244012f0c7f004bc01a4012f00c703ae4024608aa009182de8024607da0091852080246188a0091804380246010a0091804180246081e009181c68024608fa0091853d80246080e009183fe802461b42009185db802460ae20091844e815ca00cb03f10032c0fb400cb040f0032c0e3400cb0a410032c120c00cb040d0032c102c00cb00650048c1ce40123052f0048c01d401230bc90048c2ef4012305730048c1d1401230ce90048c0d94012306e902b8401d600120075853d801d605ce007582fd80ba200cb03f10032c0fb400cb0a410032c311400cb007f0032c103c00cb038d0032c11f400cb04090032c002400cb0a7b0032c019400eb073d003ac2eac00eb0785003ac00bc00eb0c63003ac15cc00eb00b7003ac1d1400eb088f05304019612ce006581f88019607da0065839a801961482006586228019600fe00658207801960816006582048019600120065853d8019611fa006585b980196025e0065823880196177a00658032801d60ade007586ce801d600ea0091817480246082a0091852080246188a0091808580246010e009184148024608120091820580246081a0091865d8024601be009180428024600120091853d8024610da009184cc802460e0e0091835a802460ae6009180468024614c20091805b802461076009182e681b0a011b01a30407401d612ce007581f8801d607da0075839a801d611fa00758238801d6148200758622801d6010e00758042801d6010600758207801d6071a00758450801d6081a00758205801d60812007585c7801d603de007584b4801d60ae20075844e801d6149e007582b9801d60be2007583c3801d60a0200758005811b200cb0a410032c259c00cb03ed0032c1cd400cb08fd0032c11c400cb0bbd0032c311400cb00870032c021400cb00830032c01fc00cb040f0032c0e3400cb00090032c115400cb0b710032c21ac00cb0065003ac346400eb0415003ac031c00eb0573003ac227419b5) (ReplayFast.packedGroup 3 0x4f81f98013e07de004f80048013e14f6004f80328013e16ee004f80338013e0fd2004f86778013e1686004f805f8013e0136004f81f68013e07e2004f81fa8013e07f2004f81fe8013e009e0079847e801e201370009004dc2d0c0137047d004dc228401370a7b004dc026416390079805f801e6081200798192801e6148200798622801e608fa00798048801e200cf0a410033c311400cf047d0033c0ffc00cf03fb0033c0fdc00cf03f30033c0fbc00cf0a7b0033c019c01370097004dc013c013703fd004dc0fe4013703f5004dc0fc4013703ed004dc2c2c01370bab039e4013e017e004f85208013e188a004f803f8013e0812004f81928013e08fa004f82058013e0b3a004f83da8013e07d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38d0015c0c9400570c4b0015c11f4005708bb0015c29ec005708fd0015c2dcc0057012f0015c2274005708cd0015c0934005702e10015c3014005700fd0015c0d3c00570c570015c0b440057062d0015c285c0057002b002bc084400af0bc3002b4013e07fe004f800b8013e0096004f85208013e188a004f806f8013e0116004f81fd8013e07ee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x37b0015c2904005704090015c1034005700090015c0b9400570cbb0015c31140057010b0015c021c005708290015c1ffc0057057d0015c02240057007f0015c103c0057) (ReplayFast.packedGroup 0 0x15c102c0057))))))
def a12 : List (Nat × Nat) := [(6,0xaa8110038813406002f010006402200d), (21,0x1dacaa81c407f03f41c00d406782b415209f04e82000e0060027010405e011), (39,0xe046b00e203f81c80e006002b8100061027010405e011), (58,0x7101fc0fc07c01e00e0041), (70,0x1fa0cd0568274134094), (72,0x1c08d5e1c40a082000f20710308140082019), (75,0x1c08bf45550e203f81fa0c004f8274100071030810405e011), (76,0x1740aaa1c40b004e810006102d814007c020), (77,0x1da8ba05550e20580274080030814008202f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa58520802960ace00a581fa8029607f200a581fe8029608aa00a5821780296017e00a586228029600fa00a580408029600fe00a586ac8029608e200a581be8029606ca00a5800480296191200a5806f80296081e00a581c680296081200a5819280296090600a5853d80296040200a581e280296034200a58234802960cde00a585e6802960a1600a581028029609ca00a580528029e059200a78053802a600ce00a98374802a6083e00a98606815c2014f03ed0053c259c014f07350053c2904014f0c450053c01f4014f00810053c01fc014f0d590053c11c4014f00090053c2c0c014f0a7b0053c1334014f05730053c3104014f05370053c17ac056900a581e280296073600a581fc8029607fa00a5822a80296085e00a585208029607fe00a5860480296158a00a5858381062014700bf0051c159c014703f50051c0fe4014703fd0051c0ffc014703fb0051c0fdc014704370051c0fb4014704010051c290401470c450051c037c0147007f0051c01f40147040f0051c0e340147040b0051c102401470a7b0051c23f4014707590051c04bc014707450051c3674014700910051c01e4014708cd0051c015c0147041f0051c228c014708910051c1734014701e30051c0b240147076b0051c0dfc01470a290051c04ac014702b50051c10b40147000702f2401e6148200798622801e6010a0079803e801e6081e007981c6801e6081200798192801e608fa00798450801e6090600798205801e614f6007981e2801e6034200798270801e603c20079841b801e609e60079869c801e60ae2007982f1801e606f600798374801e6060e007981bb801e60ae6007980f781402009f004b0027c159c009f03f50027c0fe4009f03fd0027c1154009f042f0027c0ffc009f03fb0027c0fdc009f04370027c0fb4009f00090027c3224009f0a410027c3114009f007d0027c005c009f0a7b0027c21ac009f07c50027c1fa4009f004f003cc10a400f30c01003cc02cc00f308fd003cc1d1400f30c0f003cc171c00f30573003cc0ae400cf01af05dc4013e14f6004f82b38013e07ea004f81fc8013e07fa004f80048013e10d6004f83f48013e08aa004f82de8013e0cca004f82178013e1912004f85208013e188a004f80858013e01be004f80408013e00fe004f82078013e071a004f82048013e064a004f86258013e08fa004f82068013e0816004f803d8013e0586004f83b08013e06fe004f85e68013e0e8a004f86aa8013e04e6004f85148013e0566004f82dc8013e0bce0c988025c290400970c450025c021c009700850025c103c0097040b0025c00240097004b0027c089c009f0b850027c2504009f0ac10027c292c009f04550027c1d84009f03fd0027c0fe4009f03f50027c0fc4009f03ed0027c15cc009f0a470027c2ebc009f09f50027c0854009f08c90027c070c09d5004b85208012e188a004b80858012e01f6004b80438012e08fa004b82078012e081a004b82058012e0812004b800b8012e0012004b80258013e003a004f86cb8013e009e006781728019e168a0067805a8019e01ea006783198019e007a0067839281a52009f0a410027c0074009f0c450027c042c009f04090027c1034009f040b0027c103c009f00870027c365c009f04070027c11f4009f0ae30027c03ec009f007d0027c0024009f0a7b0027c02cc009f059f0027c13d4009f004f0033c2d0c00cf0b450033c0f5400cf03d70033c03d400cf06330033c0bfc00cf003d0033c0cfc00cf08870033c01141259004f85208013e188a004f803e8013e14f6004f800e8013e0166004f82798013e09ea004f80438013e08fa004f82068013e0812004f80278019e168a0067807a8019e0be6006780228221a009f001d0027c29ec009f0a410027c3114009f007d0027c02cc009f04f50027c2b44009f010b0027c1024009f040d0027c102c009f040f0027c021c009f0d970027c101c009f038d0027c0024009f06650027c21ac009f027f0027c2dd4009f03fd0027c23f4009f03f90027c11c4009f03f50027c303c009f0bbd0027c0014009f03f10027c15cc009f02e90027c15c4009f089d039c4012e1482004b86228012e010e004b823e8012e002e004b81ff8012e0012004b80258013e009e006782178019e08aa006784598019e07fa006781fc8019e07ea006781f88019e07da00678033801e60fde0079839f801e60f6a00798079801e607d60079822f81cd200cf04550033c0ff400cf03f90033c0fd400cf03f10033c0fb400cf056f0033c25ac00cf08b30033c290400cf0c450033c021c00cf00850033c020c00cf007f0033c103c00cf038d0033c228400cf04830033c103400cf040b0033c102400cf0a7b0033c259c00cf002b0033c1fa400cf07390033c236c00cf052f0033c347c00cf05710033c0dec00cf00650033c31f400cf073d0033c23f400cf0b730033c04bc00cf079f0033c367400cf06e90033c0ddc00cf05730033c17c400cf01ef0033c293c00cf07870033c200400cf05430033c18bc0c99006580048019614f600658172801960bf602e28015c1154005703fd0015c0fe4005703f50015c0fc4005703ed0015c15bc00570a410015c31140057007f0015c01f40057040f0015c102c005704090015c29ec0057002b0032c31f400cb073d0032c23f400cb0b730032c04bc00cb08cd0032c1d1400cb0d9d0032c015c00cb05750032c02e400cb000d00014015e081e005780978015e071a005782058015e0346005782268015e12b6087c8015c1154005703fd0015c0fe4005703f50015c0fc4005703ed0015c15bc0057096b0015c15e400570a410015c31140057010b0015c021c005700850015c020c005704090015c0c940057047d0015c22ec005708a10015c10340057040b0015c002400570a7b0015c0b94005707ff0015c32ec005708290015c347c0057057d0015c18a4005705710015c1ad4005708d90015c15cc0057002b002bc09e400af0bab002bc208400af031d002bc1b1c00af0353002bc0c440875) (ReplayFast.packedGroup 3 0x41f0055c30340ae100a98203802a60ace00a981fa802a607f200a981fe802a607da00a98004802a6191200a98581802a6099a00a982b9802a60a6600a9829b802a6182202b48053c005c014f03650053c0fe4014f03fd0053c1154014f042f0053c166c014f03ed0053c2904014f0c450053c03ec014f040f0053c0e34014f0c4b0053c2284014f040d0053c102c014f04090053c0ffc014f00090053c2c0c014f0c090053c2b14014f01a30053c223c014f09a90053c256c014f04190053c1334014f05730053c1e3c014f0d870053c1f7c014f05710053c0844014f00e30053c1ee4014f0ca30053c084c0b6100a582058029607fe00a581fd8029607ee00a5821b8029607da00a584b3802960e6a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa410053c02fc014f0c450053c01f4014f00810053c01fc014f0d590053c11c4014f03650053c103c014f038d0053c1024014f03250053c22ec014f08a10053c120c014f040d0053c102c014f0a7b0053c101c014f00a70054c0b24015307610054c2e3c015301ef0054c1d7c0153066f0054c2ea4015301d90054c02a4015700670055c1ba40157) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f70052c10dc014b03ed0052c0024014b0c890052c159c014b03f50052c0fe4014b03fd0052c1154014b042f0052c028c014b073d0052c0294014f09670053c1cd4014f) (ReplayFast.packedGroup 0 0x52c005c014b004b0052c013c014b03ff0052c0fec014b))))))
def a13 : List (Nat × Nat) := [(21,0x1bb0aa81c407f03f41c00d40600274100060027010405e011), (37,0x1c08d601c407f03901c00c0057010405e011), (39,0x1c08d601c407f03901c00c005701c0082011), (43,0x1c407e837819e0cd05f027c13a094), (50,0x7101fc0fc07001c00c0041), (51,0x1c407e833415a09d), (60,0x5f82aa07101fa0d506002741340940280104032011), (81,0x70235815503880fe07e833c1800ae04f8274100071030810405c011), (82,0xe046b02aa07101fc0fd072038019e0c005701f8082011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc490052c008c014b04370052c159c014b03ed0052c0fd4014b07350052c0fe4014b03eb0052c0ff4014b00a50055c1f0c015707b50055c2b7c015700bf0055c0c340157032f0055c269c01570d0d0055c2c6c01570c9303c14029607fe00a581fd8029607ee00a581f980296002e00a5802580296004600a582b38029607ea00a581fc80296086e00a582cc80296080e00a586248029614f600a583f480296001200a583c580296148200a586228029600fa00a58052802ae015600af80578031e018a00c782148031e181e00c782e38031e0ae600c7803380ada018b040f0062c0fb4018b0a410062c3114018b007d0062c0204018b007f0062c3564018b073d0062c04bc018b07590062c0e34018b040b0062c1024018b0a7b0062c3674018b00790062c2334018b00570062c0adc018b08a30062c078c018b076b0062c04ac018b08cb0062c1fd4018b019b0062c0714018b04c10062c1384018b054d0062c0d8c018b011f043e402be0ace00af81fa802be07f200af81fe802be07da00af82cc802be080e00af8624802be14f600af83f4802be001200af83c5802be148200af8622802be021600af807d802be010600af8040802be081e00af81c6802be081200af8192802be189600af823e802be090600af8205802be048200af8027802be06ca00af8415802be0ab200af8054802be082a00af83b0802be171e00af80f7802be015a00af82b9802be00ce00af8374802be056e00af8144802be0b9600af834b802be0c1a079c8056c0af4015b08dd0056c0024015b078b0056c2904015b0c450056c03ec015b00850056c020c015b007d0056c1024015b03250056c2284015b0a7b0056c17ac015b0d7f0056c35ec152d00ab81ff802ae07f600ab81fb802ae07e600ab800b802ae009600ab8011802ae0b3200ab8203802ae14f600ab83f4802ae014a00ab815e802ae11ba00ab82b3802ae07ea00ab81fc802ae07fa00ab8327802ae086e00ab81f6802ae0e6a00ab81f5802ae189200ab8004802ae0f1600ab8520802ae188a00ab8085802ae010a00ab8040802ae00fe00ab8204802ae064a00ab8625802ae08fa00ab8450802ae160600ab805c802ae016a00ab815b802ae0aa200ab8033802ae053600ab8055802b603d200ad8056802be04e200af8408802be102a00af8415802be0ab200af8454802be111600af819a816a2015b01a30056c103c015b038d0056c1034015b040b0056c1024015b07590056c04bc015b0d9d0056c1134015b04e10056c015c015b095b0056c1ecc015b01e10056c082c015b01db0056c36bc015b08310056c0d0c0c2d00ab83f4802ae017200ab815b802ae034600ab805e802ae056200ab82b3802ae07ea00ab81fc802ae07fa00ab8203802ae081e00ab8205802ae048200ab8027802ae105600ab82ac802ae015200ab820a802ae0ec200ab830e802ae0c2608c88054c1024015300fd0054c324c015305290437402960ace00a581fa8029607f200a581fe80296189200a58004802960f1600a5852080296188a00a5807d8029608fa00a5853d80296017e00a58052802a601a200a982f4802a601e200a98392828aa014b00090052c1e2c014b00bf0052c159c014b03f50052c0fe4014b03ff0052c0fec014b03f70052c10dc014b03ed0052c2904014b0c450052c01fc014b007d0052c103c014b038d0052c102c014b04090052c29ec014b05510052c027c014b073d0052c013c014b07590052c04bc014b0d9d0052c01e4014b08cd0052c015c014b041f0052c228c014b01e30052c1dac014b01290052c04ac014b08cb0052c1fd4014b019b0052c0714014b04c10052c1384014b054d0052c0d8c014b011f03d94027e0012009f83c58027e017e009f82ea8027e1892009f853d8027e0bf6009f85208027e188a009f80858027e01f6009f806f8027e013e00a5804080296081200a581928029608fa00a585d38029619be00a58415802960ab200a5806a80296125200a5817880296164200a583ad802960c2a00a5867d802960f0600a5821e80296087e00a58369802961a1a00a5828980296097200a5817c8029601ce03c68011c1664004704070011c3124004700090011c1e2c0047064f0011c290400470c450011c042c004700fb0011c021c004700850011c020c0047007f0011c103c0047038d0011c1024004703250011c312c0047047d0011c22ec004708a10011c120c0047040d0011c102c00470a7b0011c364c00470cbb0011c20a4004700f30011c31fc004704150011c362c0047045b0011c1d84004700190011c1e0c004704590011c1a7c004708a50011c1184004700230052c10ec014b0ca10052c0c34014b01e50052c028c014b07350052c013c014b03eb0052c1864014b07b502d54028e086a00a38374810ca009f073d0027c23f40e89004b85208012e188a004b803e8012e002e004b81ff8012e07f6004b81fb8012e0012004b853d8012e0096004f86448013e086e004f82b38013e07da004f81fa8013e07f2004f81fe8013e08aa004f82ce8013e085e004f80278028e017e00a380528028e014e00a38051802a6085200a98600802a611fa00a983a2802a6181e00a982e3802a60ae600a980338107a014f00df0053c022c014f047d0053c29ec014f00990053c1ed4014f0d310053c1cd407d500a5805f802960ace00a581fa8029607f200a581fe8029608aa00a582de80296148200a5862280296021600a5808380296081200a5819280296189600a5845080296081a00a580048029614f600a583f48029619de00a5842c802961a3a00a5804880296059600a5812280296179a00a586558029618b200a5810d82c3a0147004b0051c159c014703f50051c0fe4014703fd0051c11540147042f0051c013c014700bf0051c0ffc014703fb0051c0fdc014704370051c0fb4014700090051c322401470a410051c31140147010b0051c037c014700810051c005c01470a7b0051c028c014b073d0052c0294014f082b0053c1564014f00d50053c1d6c0aad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xab85b883462014b090b0052c019c014b00a50055c068c0157040f0055c0704015707570055c0e3401570a410055c120c015700090055c1cf40157004f0055c04bc01570bbd0055c1134015701630055c0b7c015707bf0055c1534015708d10055c0694032900a58004802960f1600a5852080296188a00a5804380296010200a5820480296064a00a586258029614f600a583c280296003200a582b980296054e00a581f880296177600a581fa8029607fa03f88025c290400970c450025c042c009700fb0025c0224009704090025c0c940097047d0025c22840097040d0025c005c009703ff0025c0fec009703f70025c0fcc009700090025c012c014b064f0052c1664014b078b0052c101c014b) (ReplayFast.packedGroup 2 0x1570a410055c29ec015700190055c3114015706350055c00240157078b0055c041c015708a10055c21ac01570bad0055c17fc080900a5852080296188a00a5804380296010a00a580048029600ce00a58052802ae07da00ab821a802ae07e200ab81fa802ae07f200ab81fe802ae08aa))))
def a14 : List (Nat × Nat) := [(17,0x7032fd07101fc0c004e810405e011), (37,0x6b00e203f81c80e006002b8082011), (39,0x5d00e2027403c018), (79,0xe065540e203000fe061027010403e011), (81,0x5fa2e883d01780b70590250058028), (82,0x5fa2aa07101fe0fd072034019a0ae04e82000e0061027010405e011), (83,0xd5e5d02aa87102820800308140082012), (84,0xd5e1c40bf05e01c008003f81e40e206002d015807c038), (85,0x1abc3880fc07002000e006102080bc03e011), (86,0x7032aa07101f20e4070030015c09904001800a004101700b403e011), (98,0x2fc15503880fd070033c1800ae04e81c40c005002080b8032011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b0030c290400c30c450030c041c00c300df0030c021c00c300850030c312c00c3040b0030c005c00c303ff0030c0fec00c303f70030c0fcc00c30a7b0030c029400c300d50030c036c00c303ed0030c00d400c30b290030c10cc00c303f10030c101400c303f50030c0fe400c303fd0030c115400c30b710030c347400c30d190030c105400c304350030c06d400c300e30030c011c00c304290030c018401cf06cf0073c039c14c10061852080186188a0061803e8018614f60061800e8018609e60061808380186010e0061820480186064a0061845080186081e00618206801860b8a00618680801860a46006182c68018600c205fe8073c290401cf0c450073c01f401cf0a7b0073c007401cf04f30073c078401cf04f50073c077401cf03f90073c0ff401cf040b0073c0dec01cf002f0073c002401cf078b0073c103c01cf03fb0073c0fdc01cf03f30073c0fbc01cf00e70077c196c01df03650077c177c01df08e90077c1f5401df012702594039e14f600e785208039e188a00e7803e8039e003a00e7827a8039e03ba00e782cf8039e07f200e781fe8039e081600e781bd8039e01be00e780438039e081e00e781c68039e08fa00e780978039e101200e78073803be083200ef82c3803be0b4600ef82c6803be07d200ef867c803be0412044c8073c0dac01cf040b0073c0dec01cf0a630073c19ac01cf01df06d14038e081e00e381c68038e090600e382058038e06d200e381e18028a01b700d5006dc29ec01b70a41006dc311401b7002f006dc01f401b70009006dc2c0c01b7073d006dc013c01b708fd006dc036c01c703fd0071c0fe401c703f50071c0fc401c700e10071c15bc01c7001d0071c303c01c705c70071c188401c704f50071c15cc01c70a610071c159401c70a150071c178c01c701df05314038607f200e181fa8038607e200e1853d80386148200e1862280386005e00e1839e8038611fa00e180278038600fe00e1803e80386081200e1819280386081600e1800480386160600e1846880386178200e1852480386034a00e183b48038609ea00e1826d8038611de00e182b2803860d1e0a14806dc29ec01b70a41006dc311401b7002f006dc013c01b70003006dc078401b70bbd006dc103c01b7073d006dc04bc01b700d5006dc002401b7078b006dc041c01b700df006dc021c01b70085006dc01fc01b7038d006dc120c01b7040d006dc102c01b70409006dc115401b7086b006dc2dc401b70405006dc105401b70d19006dc1b3c01b705c1006dc0dfc01b701b5006dc036c01c303f50070c0fc401c305730070c33a401c305710070c202401c3036b0070c037401c307b30070c0d9c01c304e10070c1ba401c302090070c086c01c305250070c1a0c0aad00dd80ef80376028a00dd82f180376093e00dd82ad80376042a0684806dc29ec01b70a41006dc311401b7002f006dc013c01b7073d006dc035401b7007f006dc01f401b70409006dc0c9401b703ff006dc002401b703f9006dc10a401b70bc1006dc1da401b705cf006dc106401b700d905304035614f600d5852080356188a00d5801780356001200d583c580356080200d583ab8035601be00d5804380356010a00d5820780356071a00d5820480356064a00d586258035608fa00d5845080356090600d582058035607fe00d581fd8035607ee00d581f980356121600d580e080356015e00d581f680356006a00d5859480356086600d581f880356082a00d581bd8035607ea00d585de8035607f200d581fe8035608aa00d585b8803561a3200d5821a8035600ce00d581b58035614c200d586a280356085200d5845a80356179600d581bb80356047e00d581b480162015f0a7b0057c2904015f0c450057c00bc015f00df0057c022c015f00870057c01fc015f007d0057c103c015f038d0057c11f4015f04830057c1024015f00090057c1cf4015f004f0057c04bc015f0bbd0057c000c015f01630057c1054015f01f50057c21ac015f086d0057c1234015f00370057c0ff4015f05c50057c1574015f03f90057c2984015f05e30057c0fd4015f00670057c3244015f03f102b940296001200a583c580296009600a5852080296188a00a5808380296010e00a5804280296189600a5800b8029607fe00a581fd8029607ee00a581f98029614f600a580ff80296016600a5805b80296017600a5853080296014a00af80578035607da00d5801a80356165200d582198035607e200d582028035607ea00d581fc80356083200d581fe80356085200d5806c8035616e200d58055803561a3a00d5802380356004a027c8057c0024015f0a7b0057c02dc015f0a610057c02ec015f00b30057c2904015f047d0057c1024015f00af006ac07a401ab00d5006dc0ff401b7056f006dc159401b700d9006dc1cf401b7087305324036611a200d9820780366081600d9852480366034a00d9826d8036614e200d98339803660b4e08ca806ac290401ab00b3006ac02ec01ab00af006ac2ef401ab0009006ac29ec01ab00b7006ac298401ab078b006ac311401ab0107006ac021c01ab0085006ac01fc01ab040f006ac0e3401ab040d006ac102401ab0b03006ac115401ab086b006ac2dc401ab00ab006ac101401ab0415006ac346401ab073d006ac04bc01ab00c7006ac0fd401ab03f1006ac15cc01ab0ce9006ac048c01ab0571006ac304c01ab036b006ac011c01ab079b006ac298c01ab01df006ac051401ab05e3006ac127c01ab055b006ac08540d0900c782058031e06fe00c7805d8031e016600c781ff8031e07f200c7820c8031e004a00c782148031e119a00c7833982882015f07570057c2904015f0c450057c021c015f00830057c11f4015f040f0057c102c015f04090057c0024015f0a7b0057c013c015f07450057c2eac015f07850057c2084015f02ef0057c082c015f08330057c02ac015f03fd0057c15bc015f03f90057c1594015f08d10057c0fd4015f0a510057c0fc4015f01c70057c15cc015f05710057c23841665) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdb81a4815f201ab0009006ac1e2c01ab042f006ac115401ab03fd006ac0fe401ab03f5006ac0fc401ab03ed006ac290401ab0c45006ac021c01ab0083006ac1ffc01ab0d1f006ac0a5401ab040f006ac0e3401ab0483006ac102c01ab024d006ac013c01ab0365006ac1e1401ab02a5006ac22d40dd100a5852080296188a00a5804380296010a00a5803e8029608fa00a5845080296081a00a5820580296081200a5800480296160600a5853d80296166a00a585258029608aa00a581fe8029607f200a581fa8029607e200a582f88029607da00a582b980296091a00a58523802960a8600a582368029606f600a5831e802960d2200a585278029603e200a580ee8299a00c300090030c1e2c00c3) (ReplayFast.packedGroup 2 0xdb80048036e0f1600db82178036e08aa00db81fe8036e07f200db81fa8036e07e200db81f68036e0ffe00db80528036e148200db86228036e010e00db80428036e081200db81928036e08fa00db84508036e081a00db81528036e0be200db85d78036e0d6a00db82a18036e0dca00db85728036e007a))))
def a15 : List (Nat × Nat) := [(48,0x6b02aa07101c80e006002b8100070030810405e011), (82,0x5540e203801800ae040810405e011), (87,0x2e815503880fd07d03e01800be04e82000e0061028010405e011), (99,0x1ac0cba1c407f83e41c809f04e81840a2011), (106,0x5540e203fc1fa0e006782740e006002080bc030011), (108,0xe203fc1f80f0072038019e0cd064830013e09d), (109,0x2aa07101c00c005702b00e006002080bc02200e), (110,0x1c08d5e5540be04601780bb056829011808b04001f40c203b01b8080032011), (112,0x3431740aa81c407f83f01c80e0067830013a061028010405e011), (113,0x2fd17443880f906a8274058028)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3650008c332c0023095b0008c078c00230011000ac005400c3041b0030c339400c3011b0030c0664182d000f80258003e002e000f80048003e001e006185bb801860fde00618030802c6022600b1849e802c6121606528030c002400c307ef0030c2ddc00c3078b0030c1d5c00c30a410030c311400c301070030c037c00c30c4b0030c228400c3040b0030c0ffc00c303fb0030c0fdc00c303f30030c0fbc00c30a7b0030c0184016306530058c02c4019b03ed0066c0fc4019b03f50066c0fe4019b03fd0066c1154019b059b0066c2dc4019b00ab0066c3474019b05bf0066c1fcc019b07fb0066c23f4019b00c70066c1f1c019b06cf0066c10a4019b08d10066c0694019b08ef0066c2944019b020f0066c0884019b00d50066c10d4019b00e70066c2984019b00cd0072c183c01cb04c30072c039408f500e782078039e025e00e781f68039e07e200e781fa8039e188a00e780418039e00fe00e781c68039e07f600e781fb8039e07e600e780048039e14f600e7806c8039e024600e7820c8039e182600e783088039e008e0432806ac290401ab0c45006ac041c01ab0087006ac021401ab007d006ac228401ab040d006ac29ec01ab0787006ac010c01ab0681006ac1ab401ab0543006ac324411cd00b18004802c60fde00b183ab802c6148200b18622802c601be00b18045802c600fe00b18207802c6071a00b18204802c6064a00b1823e802c6114200b18241802c6081600b18581802c614f600b18585802c6159600b185d5802c607fa00b1839e802c6009e00b181fc802c611fa00b18097802c607ea00b181f8802c6016200d5804c80356163e00d584d580356047200d582dd8035613a600d580ee80356142a00d582b28035606d600d5829c80356119200d580e380356028e01628058c0ff4016300090058c29ec016300b30058c02dc016300bb0058c15bc01630a610058c03640ac900618004801860fde006183c5801860eae0061852080186081e006181ff8018607f6006181fb8018607e6006181f7801861216006180e0801860ff600618030802c607da00b181f8802c607ea00b181fc802c607fa00b180588035601aa00e782148039e15a200e785e28039e0fe600e7847e81f1a01ab0757006ac002401ab07ef006ac103c01ab01c1006ac242c01ab07fb006ac018401ab03ed006ac0fc401ab03f5006ac0fe401ab03fd006ac2ddc01ab078b006ac100401ab0a41006ac311401ab00df006ac021401ab0083006ac01fc01ab038d006ac102401ab0325006ac312c01ab08a1006ac120c01ab040d006ac102c01ab03ef006ac29ec01ab0ac9006ac2eb401ab07f3006ac23f401ab012f006ac016401ab07c7006ac01bc01ab0961006ac25a4086500b183ab802c6001200b183f7802c6081e00b180e0802c6121600b183fd802c600c200b181f6802c607e200b181fa802c607f200b181fe802c616ee00b183c5802c6189600b18204802c614f600b180ff802c6016600b1805b802c6085200b18530802c611a200b18564802c6034600b185d6802c60fe600b180d2834ea00c30a410030c311400c300830030c01fc00c3040f0030c0e3400c30c4b0030c11f400c304830030c102c00c304090030c002400c30a7b0030c2c2c00c30acb0030c2f2400c30bab0030c0ff400c3073d0030c013c00c303f90030c04bc00c307e10030c258400c306af0030c301400c303f50030c058c00c302110030c25a400c301dd0030c159400c303f10030c15c400c305730030c0dec00c306f10030c051c1129000f80048003e0f16000f80258003e1482000f86228003e010e000f80418003e00fa000f82078003e002e000f853d8003e014a000f80308003e085e000f83ff8003e08aa000f868f8003e07fa000f814a8003e07f2000f81fa8003e07e2000f81f68003e001e00b18017802c60e7a00b18027802c6025e00b18001802c6016200d5806a8039e05b200e7800e8039e0b8e00e783108039e09ea00e7806d8039e14c200e781688039e0bc600e780ef8298a016300a50058c1d5c01630a410058c3114016300870058c02140163040f0058c0e340163047d0058c2284016304830058c1024016300090058c29ec016301c10058c058c016301f50058c1234016305c50058c2984016300670058c0a94016300db0058c150c0b55000f82058003e0012000f85208003e188a000f80438003e0106000f83ff8003e1a3e000f814a8003e06f6000f80528003e0eae000f80838003e00fe000f82078003e071a000f82048003e064a000f84508003e0906000f853d8003e001e00b18171802c601aa00b1816c802c6191e00b1800e802c6016200e7806d8039e14c200e781b58039e024600e785318039e026600e780a28039e093e00e780b18039e042a00e780d68039e11be00e781108039e11c200e786418039e037600e7828b8039e165e00e780ee8039e02b600e781918039e049a00e780f3813ba01ab0009006ac1e2c01ab042f006ac115401ab03fd006ac0fe401ab03f5006ac0fc401ab03ed006ac290401ab0c45006ac021c01ab0083006ac1ffc01ab0d1f006ac0a5401ab007f006ac103c01ab038d006ac102401ab0325006ac120c01ab040b006ac29ec01ab08d1006ac2f0401ab0047006ac036c01ab0369006ac1ba401ab03c3006ac136c01ab0a49006ac325c01ab0279006ac082c1041000f80528003e0012000f853d8003e001e00d5816c80356003a00d580588035601b600d5803382982001f01ff0007c0024001f078b0007c10bc001f04550007c0ff4001f03f90007c0fd4001f03f10007c0fb4001f040b0007c2904001f0c450007c021c001f00830007c1ffc001f0d1f0007c0a54001f037b0007c0294001f05d50007c0204001f007f0007c01f4001f040f0007c0e34001f04090007c0c94001f047d0007c120c001f0a7b0007c2344001f0bc10007c0354001f00db0007c019c001f036b0007c22d4001f0a610007c0ddc001f000f0073c0d9c01cf03690073c21d401cf0ced0073c204c04f1) (ReplayFast.packedGroup 3 0x1580e0800560ace001581fa8005607f2001581fe8005607da001583c5800560802001583ab800561482001586228005601be0015803f80056081200158192800561896001582058005614f60015813980056009e001580978005600b2001586ce801e2002300090008c242c002302c30008c159c002303f50008c0fe4002303fd0008c1154002305bd0008c0ffc002303fb0008c0fdc002304370008c0fb4002307c50008c1e2c00230a410008c3114002300850008c02040023007f0008c103c0023038d0008c312c0023040b0008c1024002301ff0008c02cc002300b70008c02ec002305510008c0ae4002302b30008c2b24002301a30008c019c0023029d0008c3624002302430008c013c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x78b000ac1004002b0757000ac2904002b0c45000ac037c002b0081000ac01fc002b007d000ac312c002b047d000ac2284002b040b000ac1024002b0a7b000ac2b24002b0015002cc356400b30c09002cc19bc00b30243002cc142c00b30d29002cc0d9400b30205002cc030400b302b3002cc2c5c15a9001580048005612160015816180056081e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f50008c0fe4002303fd0008c115400230b350008c0044002b090b000ac0b0c002b040f000ac0704002b05bd000ac0ffc002b03fb000ac0fdc002b07c5000ac10dc002b) (ReplayFast.packedGroup 0 0x2300170008c012c0023000f0008c0024002302bb0008c159c0023))))))
def a16 : List (Nat × Nat) := [(7,0xd601c407203801800ae038010405e011), (8,0x1ac03880fd072038019e0c005701c0082011), (115,0x6882e887101fe0fc072038019e0cd06002b413e09d0308104060019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f50000c0fe4000303fd0000c242c000300bf0000c046400030a410000c3114000300fb0000c021c000300830000c103c0003038d0000c11f40003040d0000c1024000303ef0000c29ec00030b470000c1974000304150000c0d94000300bb0000c016400030b3b0000c00ec000308050000c293400030c5d0000c206c0003069b0000c166c000308c50000c18f4000300010473402ee148200bb8622802ee01be00bb8045802ee08fa00bb8206802ee14f600bb84d5802ee008600bb83da802ee006e00bb81f5802ee1a620730805bc2344016f03ed005bc0fc4016f03f5005bc0fe4016f03fd005bc103c016f01c1005bc242c016f0757005bc3114016f0085005bc020c016f08a1005bc120c016f040d005bc102c016f0409005bc0fcc016f03ef005bc23f4016f0015005bc0694016f09d5005bc10cc016f05f5005bc12fc016f0415005bc087419850021805f8008602320021852080086188a0021806f800860116002180438008600fe0021820780086071a0021820480086064a002186258008608fa0021845d800861142002182418008614f6002185858008615be0021804d800860132002185d580086082a0021839e80086009e002180978008612c200218065800861a16002180b1800860d1600218664800860b86002181e5800860882002180fa800860a92051c8008c02fc00230a410008c31140023007d0008c29ec0023002f0008c02cc002300110010c0ff4004303f90010c0fd4004303f10010c0fb4004305730010c013c004300670010c000c0043000d02ba40046017e0011805980046081e001180e0800461216001183ab8004614820011862280046010e0011803e8004607fe001181fd8004607ee001181f98004614f60011800880086004200b781f6802de086a00b781f8802de00ce00b781fa802de07f200b78214802de083e00b7800e802de01ea00b781f3802de0fce05c48010c02fc004300b30010c29ec00430a410010c31140043002f0010c0464004300df0010c022c004300870010c01fc0043007d0010c103c0043038d0010c11f4004304830010c10240043073d0010c013c0043012f0010c2ef4004300030010c058c004304150010c0034004301f50010c1664004300370010c156c00430021005bc18dc016f00f5005bc0b54016f0067015140046017e001180598004614f60011852080046188a001180178004612ce001183ab80046010a0011803e80046081e001181c68004611420011824180046081a001182058004607fe001181fd8004607ee001181f98004607de00118008802de07da00b7801a802de07e200b78219802de07ea00b781fc802de002a00b78398802de086a00b7802c802de00ce00b781b2802de083e00b78238802de001a00028059c290401670c450059c021c016700850059c01f4016708a10059c103401670a7b0059c1e1c016700430059c32440167054302364016609060059820580166086a0059845a8028a002b08d1000ac0704002b038d000ac04bc002b01a5000ac01bc002b04bf000ac06f4002b01bb000ac232c002b08c9000ac066c002b019302604004614f60011852080046188a0011805f80046005e00118485800460232001183ab80046010e001180428004600fe0011803e80046081e001181c68004608120011819280046090600118205800460e7a0011802780046178200118097800461492001180d280046177a0011800180046114600118377800461b3a0011820a8004603c20011802b80046176e0011827080046053e0011814780046039a06e88007c012c001f0a410007c3114001f01070007c037c001f00810007c01fc001f0c4b0007c005c001f03ff0007c0fec001f03f70007c0024001f0a7b0007c1e2c001f000f0008c10dc002305670008c1944002307c50008c0aec002303ed0008c0fd4002303f90008c0ff4002304550008c2cd400230011000ac0b14002b0d1d000ac0b0c002b0015002cc0164016704290059c3004016706cf0059c23f404850059820580166001200598328801660ace005981fa8016607f2005981fe801660f16005986258016614820059862280166020e0059868e801660586005981bf801660eae005980408016600fe0059803e8016600b200b386ac802ce04e600b380d2802ce11de00b381d9802ce016600b78159802de0ce60a208059c290401670c450059c020c0167007f0059c002401670a7b0059c1844016700c90059c001c0167028b0059c137c016701e70479401660a5a00598004801660ca2005982b38016607ea005981fc8016607fa005983c58016618960059852080166188a00598083801661a3a005981618016600fa005982078016608160059812180166009e005981b28016600b200b3814e802ce016200b38159802ce0bb200b38145802ce181a00b3815c802ce024600b38334802ce0bbe00b380308232201630a410058c3114016300df0058c11f401630a7b0058c161c0163066f0058c33e40163059304af4018611d2006181b28018611a2006180cb801860b4e00618580801860bc20061846a801861a360ce4802cc002400b30651002cc159c00b303f5002cc0fe400b303fd002cc1e2c00b30c4b002cc290400b30c45002cc041c00b30d1d002cc0b0c00b30455002cc021400b3007d002cc103400b30a7b002cc1a0400b305eb002cc1ab400b306b3002cc0acc00b3047b002cc0ae400b3020f002cc169c00b308d50477400560816001581bf800560ace001581fa8005607f2001581fe8005610d6001581ff8005607f6001581fb800560f8a001583c58005601660015805d80056018e00158012800560aa2001581598005604e60015846a800561442001586aa80056143a02428008c003c002305670008c0fd4002303f90008c0ff4002304550008c2cd4002303ff0008c0fec002303f70008c10dc002303ed0008c0024002302bb0008c1e2c0023004b0008c2904002300170008c242c002302c30008c0044002b0429000ac3004002b0bc5000ac23f40485) (ReplayFast.packedGroup 3 0x181f88000607ea000181fc8000607fa0001817580006081e000180e08000612160001805f800060232000183ab800061482000186228000601f60001806f80006010e000180408000600fa000181c6800060812000181928000618960001823e80006081a000182058000607f6000181fb8000607e6000181f78000614f60001805b800060002003b800c800ee1266003b8458800ee1042003b827a800ee09e6003b82c4800ee0f6a003b8399800ee0416003b8067800ee03ba003b80f0800ee084a003b825f800ee06ca003b81be800ee037a003b80a9800ee0856003b8259800ee040a003b84ac800ee0412003b8270800ee026a003b8442800ee0842003b856181062000303ed0000c0fc40003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x40f0000c10340003040b0000c1024000303fb0000c0fdc000303f30000c0fbc00030a7b0000c00040183003b0060c10cc018300150060c02dc018304150060c166401830b470060c19b4175900b78622802de01be00b7853d802de15b200b78065820d20077040b001dc102400770805001dc1a6c0077092b001dc00140c81000184688000607da) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f50000c0fe4000303fd0000c242c000300bf0000c0464000307570000c290400030c450000c03ec000300870000c0214000300830000c01fc000308a10000c120c0003) (ReplayFast.packedGroup 0 0x303ed0000c0fc40003))))))
def a17 : List (Nat × Nat) := [(0,0x3441744aaa1c407f83f41c80e006782b813a071030810405e011), (7,0x6b00e203901c00c005701c0082011), (8,0x6b02aa07101fe0fd072030013a071030810405e011), (10,0xbf45d109603fc1fa0e406782f81760b705902a413e09d01e00ec06002f), (16,0xba05550e203e81f00c005f02740fc071030810405e011), (29,0x35787102e012e09404601f0080038814006002f0148080032011), (44,0xbf45d10e203fc1fa0cf05e0250058028), (48,0x7f83e41ce0e406d033c19a0c905b827413204e), (88,0x3811abc3880c004001f40c2050024810403e011), (89,0x155038805002080bc05a011), (91,0x1abc3880e003c81c40c205002080c005e019), (93,0x6af2e9155438809e04001840a004101780b403c011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf006ec046401bb0a41006ec311401bb0107006ec03ec01bb00df006ec020c01bb0409006ec0c9401bb0c4b006ec103c01bb040d006ec102c01bb03f3006ec0fbc01bb0009006ec29ec01bb07cf006ec02ec01bb074d006ec196c01bb0365006ec037401cb00e10072c10cc01cb05f50072c1a6401cb069b0072c151c01cb0b190072c1f2401cb00610072c296c01cb08250072c16bc01cb05f90072c19ec01cb03330072c220c0aad006181b2801860cd200618091801860bbe006180308232201c301f30070c038c008d00dd81f68037607e200dd81fa8037607f200dd81fe8037607de00dd85a3803760f9e00dd808c803760eae00dd862280376020e00dd820780376071a00dd820480376064a00dd820680376081600dd80048037614f600dd826d80376082a00dd83de80376069a00dd856b80376100600dd862f80376073200dd81cd80376040200dd824b80376104a00dd83e480376143200dd82ab8037614b600dd844c80376167600dd8531810ca01ab08d1006ac0fb401ab03f1006ac0fd401ab03f9006ac0ff401ab0757006ac103c01ab038d006ac103401ab040b006ac102401ab03fb006ac0fdc01ab03f3006ac0fbc01ab08fd006ac04bc01ab01a5006ac275401ab0a51006ac101401ab0221006ac18fc01ab067b006ac10d401ab0a59006ac048c01ab00d9006ac304c01ab0419006ac011c01ab0699021940326017e00c9808c80326148200c986228032601f600c9806f80326011600c980438032600fa00c9823e80326081a00c985d38032614f600c9858580326160a00c9856f80326013600c985d580326080a00c9802780326019200d58066803560ade00d5800e8035615c600d582958035607ae00d5867f803561a0600d58279803560c6600d5819f8035601d200d582228143a019b0a7b0066c11f4019b0c450066c022c019b00df0066c0464019b00990066c2284019b040d0066c02dc163500c9853d8032608fa00c9852080326188a00c9858580326175600c98027803260e7a00c980458032601be00c9808c80326017e00c9804d80326080a00c9804c803260eae00c9808380326010600c9803f80326114200c9820680326081600c9820480326001200c9846880326149200c980d28032609b600c984778032614a200c9810f80326076600c9811080326163600c9833d8032607fa00c982ba8032607f200c9806c8032607ea00c982b28032607e200c9834c80326019200cd8003803360ae200cd826f8033603ce08f28008c00040023000f0008c02fc002301190008c012c00230a410008c3114002300870008c01f4002304090008c0c940023047d0008c22840023040d0008c005c00230a7b0008c0044019b03ed0066c0fc4019b03f50066c0fe4019b00cd006ac10a401ab001d006ac03d401ab04f5006ac13cc01ab0b45006ac192c01ab004502f94033607da00cd81f88033607ea00cd81fc8033607fa00cd81ff8033607f600cd81fb8033607e600cd805f80336016600cd821a80336006a00cd82198033606d600cd82058033606f600cd853d80336148200cd862280336005e00cd84b380336023200cd83ab8033601f600cd806f8033600fa00cd820780336071a00cd820480336064a00cd862580336090600cd81f780336001200cd846880336008e00cd81b48033601c600cd839580336014600cd826d80336043600cd81d180336149200cd864b80336113200cd839880336041600cd859080336019a00d5820c8035614c600d5801080356083e00d5823880356001a00028066c1a24019b0ac30066c164c019b095f014040086023a0021829c8008618e6002184648008602a6002180e3812ea0023000f0008c02fc002300b30008c29ec00230a410008c31140023002f0008c0004002301190008c012c002301070008c03ec002300df0008c021c002300830008c01fc0023007d0008c005c0023040f0008c0e34002304090008c0c940023047d0008c22840023040d0008c1cf40023004f0008c04bc00230bbd0008c000c0023000d0008c0784002300110010c00ec004304290010c157c004303f90010c304c004303f50010c23ec004303f10010c15cc00430ce90010c15c4004300c70010c00840add00c782078031e025e00c783ab8031e148200c786228031e010e00c781c68031e08fa00c782418031e081600c780048031e036a00c780608031e02c600c785288031e113600c780fa8031e042e00c780ec8031e0b5606368060c1d5c0183040f0060c102c018301c90060c071c018308cb0060c04ac11e5003b805f800ee0232003b853d800ee003a003b807a800ee09ea003b8325800ee008a05e28010c1154004305bd0010c22e4004300bf0010c103c0043038d0010c120c0043040d0010c102c004304090010c105c004304150010c00ec004305990010c1b3c004304290010c0b54004302930010c0a8c00430c130010c0dec0043036b0010c14bc004300dd0010c0ddc00430a630010c07940043046b02b240046001e0011805f80046002e0011853d8004614820011862280046005e00118027800460006001180f08004600fa0011800680046081e0011839e80046025e00118000800460096001180438004600fe001181c6800460812001181928004608fa001182068004607fe001180048004601c2001185e080046083e0011827a800460d820011806c800461826001182f180046083200118023800460c7a001181fa817da0003000f0000c02fc000301190000c012c000307570000c089400030a410000c3114000300fb0000c021c0003007d0000c1024000303250000c11f4000308a10000c103c0003040d0000c102c000300170000c0ffc000303fb0000c0fdc000303f30000c29ec0003090b0000c0704000300110000c0084000303ed0000c0fc4000303f50000c0fe4000300010060c10a40183001d0060c14ac018300f50060c13d401830b450060c08440183064b0060c0774018301f10060c17d4018300430060c0dec018304350060c0dac09a1) (ReplayFast.packedGroup 3 0x19805f800660232001983ab8006614820019862280066020e0019804380066010a001980418006601020019803e8006608fa0019820780066081a00198205800660812001981fd8006607ee001981f98006607de001980048006614f60019806a8006601ba0019841f80066003200cf84998033e116200cf84108033e09ea00cf82798033e0b1200cf83da8033e0e6600cf81058033e019e00e580ee8039603c200e5821280396192e00e585288039606ca00e581be8039609b600e580e48039602c200e58474803960ada00e584ae80396096600e580f380396024e00e5835280396119600e5850c803960dae00e2806ec14b401bb00c9006ec0fb401bb03f1006ec0fd401bb03f9006ec0ff401bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa490067c136c019f03ed0067c0fc4019f03f50067c0fe4019f00bf0067c0464019f0a410067c3114019f01070067c03ec019f00870067c020c019f04090067c0c94019f03ff0067c0fec019f03f70067c0fcc019f04350067c0384019f00e70067c2cf4019f041f0067c19ec080900198468800660192001981f68006607e2001981fa8006607f2) (ReplayFast.packedGroup 0 0x67c102c019f00090067c1d5c019f08d10067c0694019f0a510067c0884019f))))
def a18 : List (Nat × Nat) := [(0,0x1ac03880fd07203801800ae030810405e011), (8,0x1ac0aa81c407203801800ae030810405e011), (12,0x6882aa87101fe0fc072038019e0c005702740e206102080bc030011), (16,0x2000ff07703901b00c905f02ec16e0a90520274132037), (29,0x15502200c0038818409e04101f00f007603801800bc032011), (48,0x7f83e41c80cf06683241760b7056827413204e), (96,0xe203fc1f60f9072035015209f), (99,0x5540e203fc1f80f907203801bc0d406002b415209f04e810405e011), (100,0xba05550e203fc1f80e4070030013a071030810405e011), (102,0x3579740aaa1c407001c40c205002080c005e019), (103,0xd605d10e203fc1f80e4070033c18009f04e81c40c204101780b0032011), (112,0xbf45d10e203fc1f80f907803901c00cf06002a413a02c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e88022c29ec008b047d0022c2904008b0c450022c2c2c008b0bab0022c1d1c008b0adf0022c2374008b09e90022c2604008b0b050022c1d5c008b00870022c1024008b03250022c312c008b04830022c103c008b040b0022c242c008b01c10022c2774008b01630022c0454008b01f50022c1a9c008b00190022c15bc008b08d10022c0694008b04bf0022c0874008b01bb0022c054c008b099f0022c14a4008b08c90022c147c008b042f0022c084c008b01e30022c22cc008b09310225400460002001180078004600960011852080046188a0011807d80046010e001186258004608fa0011820680046002e001181ff8004607f6001181fb8004607e60011800480046014a001180088011607da0045801a8011607e2004582198011607ea004581fc8011607fa0045822a80116085e004582cc8011600860045821a80116008a005582028015600aa00cf82148033e003a00cf807a8033e016a00cf86818033e0e4a0b10802ac0fb400ab03f1002ac0fd400ab03f9002ac0ff400ab0455002ac10bc00ab0599002ac101400ab0491002ac1fb400ab08dd002ac041c00ab040d002ac102400ab0009002ac011c00ab00e1002ac080400ab0a45002ac364400ab034d002ac041400ab048f06874011607fa0045822a80116085e00458248801160fda0045846e801161216004585228011600ce0045820f801160df6004580768011608ce0045822b8118a00870a410021c3114008700870021c02140087047d0021c22840087040d0021c0024008700430022c1ad4008b08010022c150c008b05ab058840046014a0011863e8004614820011862280046010e0011803e800460812001181928004608fa0011820780046081a0011853d800460e7a0011802780046025e001180028004600220045802a801160166004580018011603c20045800680116019e004582b780116003a0045800c80116168a0045827a80116008a05f28067c03ec019f00870067c020c019f040f0067c0e34019f08bb0067c2284019f040d0067c1024019f04550067c1fb4019f042f0067c2374019f05990067c2c94019f04050067c0324019f033d0067c340c019f06a70067c108c019f02a10067c0a44019f036b0067c113c05a500c980838032601f600c98301803260c0200c981048032609f200c981e48032609c200c9847b8032603ca061a802ac004400ab0005002ac31f400ab004f002ac1cf400ab0a41002ac311400ab0087002ac021400ab0083002ac312c00ab047d002ac103400ab0009002ac2c0c00ab00b5002ac21dc00ab079b002ac15bc00ab02db002ac0b7400ab0455002ac237400ab042f002ac124400ab0b25002ac0a4400ab003d002ac291400ab05a7002ac23ec00ab00c7002ac0a8400ab0baf002ac20041015003d8622800f6020e003d8206800f60812003d81a6800f6091e003d856c800f61a1e003d819c8180a002300050008c31f40023004f0008c1cf4002307570008c290400230c450008c041c002300870008c01fc0023007d0008c1024002303250008c11f4002308a10008c10340023040b0008c002400230a7b0008c234400230bc10008c2924002301a50008c228c002306c10008c136c00230a510008c23bc002302210008c083c00230011001ec0ff4007b0575001ec03640ac90011822a800461622001182178004608ba0011820281662000b040f0002c31f4000b073d0002c04bc000b004f0002c1d5c000b0a410002c3114000b00870002c01fc000b007d0002c0e34000b04090002c0c94000b0c4b0002c11f4000b04830002c29ec000b01c10002c058c000b01f50002c1234000b06a70002c001400230011001ec02cc007b0003001ec1714007b0019001ec0b4c007b006701504006601ea08868008c290400230c450008c021c002300850008c0024002300b50008c21dc0023056f0008c019c002302a10008c2ebc002306b506c7400160812000583ab80016081e0005863e800160e7a0005809780016071a00058241800160382000580b18001603ea000583538001612160005802780016081a00058205800161782000586ce80016034a00058319800161146000583d08001600ae0005802a8001605ae00058294811920003000f0000c012c00030a410000c3114000300fb0000c021c000300850000c01f40003047d0000c10340003040b0000c1024000300170000c0ffc000303fb0000c0fdc000303f30000c29ec000301190000c02fc000300010002c0044000b00c90002c0fb4000b03f10002c0fd4000b03f90002c0ff4000b0005000cc10a40033001d000cc14ac003303d7000cc13d400330633000cc2d1400330211000cc0cfc003301dd000cc07c40033003d000cc17d4003305b1000cc0dec00330405000cc010409a10005800b8001600960005800780016000200058008800160192000581f68001607e2000581fa8001607f2000581fe80016017e0005852080016188a000580438001601060005803f8001600fa0005820780016071a0005820480016064a0005824180016081a000582058001607fe000581fd8001607ee000581f98001607de000580048001614f60005800c80016019e0005806a8001606fe0005800280376086600dd80238037601c200dd81b480376078600dd840080376101600dd81bb8037603de0cb88002c31d4000b06ef0002c001401bb076d006ec1724171500d5852080356017e00d5805b8035616ee00d5845c80356023200d586228035601be00d5820a80356082e00d582cc80356168e00d5866382eb2019f08d10067c0fb4019f03f10067c0fd4019f03f90067c0ff4019f00bf0067c0464019f07570067c2904019f0c450067c037c019f008b0067c021c019f00850067c01f4019f047d0067c2284019f040d0067c102c019f00090067c2e9c019f0a7b0067c07b4019f0a490067c0694019f04db0067c2944019f08ef0067c0884019f020f0067c033c01ab0787006ac010c01ab0c91006ac202c01ab0543006ac00dc01ab03e1006ac14f40b59) (ReplayFast.packedGroup 3 0x870022c0214008b00830022c01fc008b007d0022c103c008b038d0022c1024008b03250022c11f4008b040d0022c0024008b0ba70022c29ec008b0b0b0022c2c14008b0adf0022c27a4008b0bab0022c0ff4008b07470022c0fe4008b08fd0022c04bc008b03f50022c011401bb07d3006ec044401bb00cf006ec035401bb056f006ec007401bb0ae3006ec03d401bb00b5006ec340c01bb0cff006ec18cc01bb04f3006ec1c9401bb05d7006ec11140a1d00d583e9803560eae00d5820680356081600d5846880356149200d580d28035609b600d585288035600aa00d58110803560c7e07c08067c0fc4019f05f7052140156081e005581c68015609060055820580156008e005581b4801560786))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15859a800560eae0015852080056188a0015804380056010a0015804180056071a001586258005608fa0015845080056090600158206800560816001582048005607fe001581fd8005607ee001581f9800561216001580e080056148a001580b18005614f2001580fa80056002a00dd800c810a2008b0a410022c3114008b01070022c03ec008b) (ReplayFast.packedGroup 1 0x15820780056025e001581f68005607e2001581fa8005607f2001581fe8005608aa00158217800560922))))
def a19 : List (Nat × Nat) := [(0,0xd601c407203801800ae030810405e011), (2,0xba05540e203fc1fa0e00600274100071030010405e011), (8,0xd605540e203901c00c0057010405e011), (10,0x1ac0ba21c407f83f41c80e0057027c13a071030010405e011), (12,0x9701c409e03701800bc054011), (30,0xeac70335787102f00e004001f40f207102080c005e019), (33,0xd5e5540e203800e206002080bc05a011), (34,0xba05550e203fc1c80e006002b813a071030010405e011), (42,0xe203fc1f80f907803901c00cf06002b415209d), (100,0x75638185041c00ce05e02b813a09a04602000fa07103301800a003c01d80e0064030), (103,0x6342e804a02300ae0540260070037018008002200a), (106,0xaaa1c40be04b01fe0fc07803901c00cf06002a413e09d04001c40c002f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadf002fc260400bf00a7002fc026400bf08dd002fc0c3400bf02f3002fc167400bf09ab002fc269c00bf0237002fc2c6c00bf0d0d002fc1cd400bf06bb002fc087c00bf0ad7002fc2c5400bf03eb002fc0ecc00bf0419002fc1f4400bf0d35002fc238400bf0b3303a140056001e0015805f800560002001582b38005607ea001581fc8005607fa0015822a80056166a001581ff8005607f6001581fb80056086e001581f6800560096001583ab800561482001586228005601060015803f8005600fa0015800b80056081e001581c6800560906001582058005614f60015800a8017e00be00e782a88039e178e00e780f68039e025e00e780278039e181e00e782e38039e0ae600e7820f8039e024600e786098039e11f600e780098039e0ae200e78073803a6036a00e98060803a602c600e9844d803a6028e00e98627803a611e600e980958232a01cf00bf0073c0fe401cf03fd0073c115401cf0b350073c1d5c01cf0a410073c311401cf007f0073c102401cf03250073c11f401cf08a10073c103c01cf00090073c136c01cf052f0073c26dc01cf00e70074c085c01d3021503244004e1a4a0013800981bba01cf01230073c103c01cf038d0073c120c01cf040b0073c0dac01cf06e90073c127c01cf01e50073c051401cf046b0073c298c0831005f800b8017e0096005f80078017e0002005f82b38017e07ea005f81fc8017e07fa005f822a8017e166a005f800a8017e017e005f81ff8017e07f6005f81fb8017e086e005f81f68017e1482005f86228017e0102005f803f8017e00fa005f82078017e0816005f80048017e14f6005f84688017e01ce005f839e8017e1ab2005f83a28017e06fa005f80748017e0ae6005f82f58017e0832005f80058017e0416005f864b8017e09b6005f80df8017e180e0a208005c290400170c450005c0214001700810005c01f4001704090005c0c940017047d0005c22840017040f0005c103400170a7b0005c2ea40017059f0005c002c00bf0543002fc34e400bf005f0077c0f3407a100e981ff803a607f600e981fb803a6000200e9821b803a607da00e98520803a6001e00e9805f803a6188a00e9803e803a6010200e9803f803a6002e00e98025803a60ace00e981fa803a607f200e981fe803a608aa00e9859a803a6002a00e98073803a60e7a00e986ac803a60e8a00e98296803a60eae00e98041803a6081200e98192803a6081e00e98206803a6081600e98004803a614f600e98074803be0ae200ef8606803be1a2200ef820f803be03c200ef8334803be119200ef80dd803be01da00ef826d803be00c200ef820c803be0d4200ef818d8277a01db08d10076c0e3401db07bd0076c12ec01db01610609403a6081600e981be803a606ca00e98468803a6017e00e982b3803a607ea00e981fc803a607fa00e9822a803a6166a00e983ab803a6148200e98622803a601f600e98207803a6071a00e98204803a6064a00e98625803a6090600e98004803a600aa00e98023803a606d600e98374803a609b600e98395803a6043600e98010803a6083200e98344803a6158600e9805880b1a01cf08d10073c115401cf0b350073c0fb401cf0a410073c311401cf00fb0073c021401cf00830073c01fc01cf040d0073c002401cf0b030073c29ec01cf01ed0073c23f401cf0a490073c069401cf004f0073c136c01cf01bf0073c23bc01cf020f0073c037401cf04cd0073c15cc01cf080b0073c1f7c01cf02110073c039401cf05710073c31841a4900e581d980396081600e581bf80396101200e5833e803960bfa00e586518039606da04ae806ec103401bb040f006ec102c01bb0009006ec1d5c01bb08d1006ec069401bb0a51006ec057c01bb0a49006ec136c01bb08ef006ec0ecc01bb01bf006ec0fb401bb01ed006ec013c01bb038d006ec290401bb0c45006ec2c0c01bb0a7b006ec015401bb04d3006ec15c401bb0553006ec0dcc11790015805f800560ace001581fa8005607f2001581fe8005607fe001581fd8005607ee0015821b8005607da0015852080056188a0015803e8005614f60015800a803760aa200dd85e38037603da00dd802780376181e00dd82e3803760ae600dd80338107a002b040f000ac0704002b00bf000ac0fe4002b03ed000ac1d5c002b0a41000ac3114002b0085000ac0204002b007f000ac01f4002b038d000ac11f4002b08a1000ac120c002b040d000ac102c002b0409000ac0ffc002b0a7b000ac2344002b0011000ac1cf4002b0d59000ac1d14002b0365000ac005401bb0573006ec17ac01bb0419006ec011401bb01eb006ec04cc01bb0135006ec122401bb00d5006ec15c401bb0c61006ec344401bb000b023640356110a00d5808e80356160200d5860b80356078a00d5833b81eca008b00bf0022c0e34008b01630022c07d4008b05430022c1264008b06390022c1e04008b01e10022c21a4083d0015852080056188a0015803e80056081e001581c6800560906001582058005600ce0015845a80056083e0015837480056181a05708008c103c002301c10008c1d5c0023040b0008c1024002301ed0008c04bc002301a50008c013c00230d9d0008c12fc002300570008c054c0023041f0008c147c002301e3045140006001e000180258000614820001862280006020e0001807d80006010e000180428000601060001820480006064a000186258000608fa0001820680006002e000181ff8000607f6000181fb80006001200018000800460022001580228005607da001581f88005607ea001581fc8005607fa0015822a800560fda0015859a80056085e0015846e8005618fa00158248800560e8e0015847e800560cb20015800a803560fa600d5801e80356148a00d5806a80376085200dd800e8037601ea00dd805a803761a0600dd839282c4201ab0c7d006ac1d1c01ab03ed006ac0fc401ab03f5006ac0fe401ab03fd006ac102401ab03f3006ac069401ab00d5006ec23bc01bb0433006ec17d401bb020f006ec201414dd) (ReplayFast.packedGroup 3 0xb90044c02f4011302b70044c0ac4011301a30044c26a40113099f0044c23fc0113039b0044c0f14160d005f83e18017e1482005f86228017e00fa005f82078017e071a005f82418017e0816005f853d8017e00ce005f845a8017e056e005f805c8017e018a005f81208017e06ca005f83748017e0512005f86058017e09320c1e800ac0004002b0567000ac0fd4002b03f9000ac0ff4002b0455000ac2cd4002b03ff000ac0fec002b03f7000ac10dc002b03ed000ac003c002b0a41000ac3114002b00fb000ac037c002b008b000ac0224002b0083000ac01fc002b0409000ac0c94002b0c4b000ac11f4002b08a1000ac1034002b040b000ac29ec002b00bf000ac005400bf0b0b002fc2c1400bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89820480226064a008986258022608160089853d802260112008b82f58022e0016008b81588022e0416008b825f8022e02a6008b84cf8022e0916008b83f18022e040a008b863980a220113090b0044c0afc0113040f0044c0704011302bd0044c2374011305670044c0fd4011303f90044c0ff4011304550044c10bc011307570044c102c0113) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8980e080226057a0089846e802260ace008981fa8022607f2008981fe8022608aa00898217802260f860089859a802260eae0089852080226188a008980418022600fa) (ReplayFast.packedGroup 0 0x8984688022612160089815f80226081e))))))
def a20 : List (Nat × Nat) := [(0,0x6b00e203901c00c0057010405e011), (5,0x5540e203000bc05002080b403e011), (8,0x6b03439740aa81c408c04401fe0fd077033c13e09d03880c0040011), (9,0x5540e204a0230110038814009e0300148080032011), (10,0x6b00e203901c00c00570184082011), (34,0x6b0343955025811007e83e817c0bb05902741340990388184078030016808003e011), (47,0x2fc07101fe0fd070033c1800ae05682740e206002080b803e011), (68,0x1c407f83f41c80e0067830015c09d04c81c40c004101700b403e011), (106,0x1fa0da06482f016e0b2054826412808a), (110,0xbf01c407f83f01c80e0067830015c0ad04f8274082011), (114,0x1c407c83d81dc0e8073839019e0b0054827c130090), (118,0x8003fc1ec0e4067833417c0bb05b827411803b)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78b0007c1044001f0b490007c29ec001f000f000ac005400670033002fc0fb400bf03f1002fc0fd400bf0c43002fc28d400bf0403002fc01cc0cc900338208800ce003a00338029800ce0012003383c5800ce0452003381ff800ce07f6003381fb800ce0036003381fa800ce07e2003380198017e00fa005f80258017e18aa005f810f8017e03f6005f80398017e198a005f85558017e0f22005f866e8017e1362005f82038017e17d6005f843581c22006704110019c0074006700530019c29ec006704f50019c00cc00bf0c9102f14012e00a6004b80048012e14f6004b803e8012e01ae004b862a8012e0da2004b80398012e10ba004b81748012e019609768019c1044006700090019c31ac0067001d0019c014c0067078b0019c104c006702290019c29ec00670bd10019c1dfc006705c70019c23340067086b0019c2f84006704070019c2a9c1459001b80298006e0826001b82088006e0452001b853d8006e154a001b836f8006e0dea001b851a8006e01ae001b84668006e1092001b82e382f82002b0411000ac0024002b0c6b000ac1e2c002b0745000ac0944002b03ed000ac01cc002b03f1000ac00a407e9000f81ca8003e00a6000f80048003e0822000f85a48003e0826000f81158003e0452000f83fc8003e19b2000f8007800560dbe001580c180056030a0015855582aca001f07f90007c04ec001f04110007c0074001f00530007c104c001f02290007c0024001f0a7b0007c2f8c001f08cb0007c341c001f0d090007c3154001f01250007c2174001f01dd0007c037c001f07b10007c081412ed0001800b8000607fe000181fd8000607ee0001853d8000608120001820580006081a00018207800061482000186228000600fa0001803f8000601020001807d80006020e0001802580006001e0001800080056086e001582b38005607da001581fa8005607f2001581fe8005608aa0015859a80056002a001b83e18006e057a001b82178006e11ba001b80198006e0582001b802f8006e0aa2001b805a8006e00c2001b81388006e1806001b800d802261ab2008981008022606a2008982cf8022609ea00898279802260482008982a2802261752008980ee8022603c2008981b28022604160089804180226057e00898042802260392008982ef802260a760089815b80226042e05d68042c0df4010b08e90042c232c010b012702594020e16f20d7c8030c02d400c302bd0030c237400c305670030c0fd400c303f90030c0ff400c304550030c10bc00c307c30030c2cd400c30a410030c311400c300830030c01fc00c3007d0030c103c00c3038d0030c102400c303250030c22ec00c308a10030c103400c30a7b0030c07b400c3012f0030c013c00c30c0f0030c171c00c300130030c0a6c00c302b70030c0a2400c301230030c0dac00c300c90030c083c00c308c90030c237c00c30147024f4017e0582005f83e18017e0ace005f81fa8017e07f2005f81fe8017e08aa005f859a8017e07da005f85208017e188a005f80838017e010a005f80408017e00fe005f803e8017e081e005f81c68017e0812005f81928017e08fa005f82068017e1606005f853d8017e00be006181388018600c2008981208022609aa00898439802261156008986ac80226102a00898631802260ee200898323802260172008986b68022605360089809180ada00c300090030c102400c3040d0030c228400c30c4b0030c0c9400c30a410030c311400c301070030c1d5c00c305670030c0fd400c303f90030c0ff400c304550030c2cd400c308d10030c022c00c302c10030c10bc00c307c30030c021400c300810030c11f400c3040f0030c29ec00c300610044c0a6c011300ad0044c191c011300eb0044c02f4011304890044c231c01130d7f0044c318408d900618004801860812006182068018611420061862580186064a0061852080186188a00618083801860eae006182b38018607ea006181fc8018607fa0061822a80186166a0061846880186011600618296801860f86006180418018600fa006182078018608160061853d8018601120061802a8018605120061805f8018605620061803080316056e00c5860f8031618160498805fc1a84017f031b04ef4022e0582008b815e8022e11ba008b82b38022e07ea008b81fc8022e07fa008b822a8022e085e008b815f8022e09b6008b81a68022e0c8a008b82478022e0eaa008b810e8022e044204ba8044c02e4011300bd0044c0adc011302b10044c19a4011301230044c0184011308c90044c136c011301bb00764017e0582005f815e8017e11ba005f82b38017e07ea005f81fc8017e07fa005f822a8017e085e005f859a8017e1482005f86228017e0012005f85248017e034a005f806e8017e09b6005f814d8017e11de005f810781ac2006700150019c0004006705670019c0fd4006703f90019c0ff4006704550019c2cd4006703ff0019c0fec006703f70019c10dc006703ed0019c003c0067004b0019c290400670c450019c02040067007d0019c005c0067040f0019c0e3400670c4b0019c11f40067040d0019c102c006704090019c29ec0067090b0019c0afc00670033002fc154400bf00b5002fc017c011302410044c013c011308fd0044c0d94011308af0044c006c01130c030044c357c011304f50044c13cc011302010044c0ac4011301dd0044c078401130b010044c066c0113013502704017e0f86005f82b38017e07ea005f81fc8017e07fa005f822a8017e166a005f85208017e188a005f803e8017e14f6005f86078017e0b8e005f814d8017e00ce02b68019c0054006700010019c012c0067090b0019c0afc006707c30019c159c006703f50019c0fe4006703fd0019c0ffc006703fb0019c0fdc006704370019c0fb40067000f0019c290400670c450019c02040067007f0019c01f40067047d0019c1034006704090019c005c00670a7b0019c2344006700110019c09c40067005f0019c0a6c006700890019c0904006708ab0019c00cc15b9) (ReplayFast.packedGroup 3 0xf800e8003e00a6000f82098003e002e000f81ff8003e07f6000f81fb8003e0012000f853d8003e001e00158113800561406001584a0800561582001583328005608aa001583b0800560806001585ba800560dc200158384800560b060015862180056140200158238800560652001583bf8005600fa0015802680056002a00338154800ce065a0033863d800ce03f600338036800ce00d600338662800ce1556003383c8800ce0f5a003383388232a002b08cd000ac08ac002b0009000ac1c6c002b0397000ac005400670cc50019c2aac0067012f0578400560cca001586358005604560015855b800560a220015814b8005603e2001581b5800560a82001580c7819aa001f00530007c0024001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0019c00cc009b0a030026c2504009b027f0026c1154009b00710026c034c009b06e10026c35c4009b05b30026c28f409e900338029800ce0012003383c5800ce082600338208800ce04520033853d800ce002a003381f6800ce07e2003381fa800ce18860033851a800ce08060033803981992002b0bf9000ac01c40e79000f80008003e0822) (ReplayFast.packedGroup 1 0x7c0004001f04110007c0024001f0c6b0007c0074001f00530007c2d24001f02290007c29ec001f))))
def a21 : List (Nat × Nat) := [(0,0x35807101c80e006002b8082011), (7,0x6b02aa03f81fa0e4070030015c070030810405e011), (10,0x174019e0c004f020009e04502080c005e011), (13,0x7023581974ba05540e2830015c09f04e82000c205002080bc032011), (37,0x2220fe07c0300100070030814009e04502080bc032011), (65,0x3ab1c0c2e00e404001f40f2071035014009e030), (66,0x3e41b40d405b8264128088), (69,0x5f02f00ff07e03e01e00ee070030017c0ae04001c40c003c01d80e006e02e), (95,0x2aa04a02200710280124070030014808003e011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1b81ff8006e07f6001b81fb8006e14f6001b800d8017e002a005f81f68017e07e2005f81fa8017e0dbe005f80198017e146a005f862a8017e157e07f28019c0e54006701fb0019c276400670c5b0019c0dbc006701c10019c25ec006708ff0019c04d4006701bd04654006e0002001b82098006e001e001b84688006e0012001b83c58006e0822001b85a48006e07fe001b81fd8006e07ee001b81f98006e07de001b853d8006e034a001b800d800ce141600338502800ce0066005f83e38017e000e005f80fd8017e00c2005f84178017e120a005f85528017e1526005f80e58017e0ff6005f80808017e0642005f847f8017e043a08228003c1044000f001d0003c014c000f04130003c08a4000f00090003c2c0c000f0a7b0003c3424000f0c550003c0774000f0007002fc01f400bf00df002fc13cc00bf0aa3002fc0fd400bf03f1002fc0fb400bf0a15002fc2b2c00bf0a07002fc176c00bf0889002fc027400bf0573002fc0f3c00bf0507002fc0dac00bf00a1002fc032c00bf0cfd002fc1fec00bf01f10335400ce002e003381ca800ce000200338208800ce003a00338029800ce0012003385a4800ce082600338115800ce14f6003385f1800ce17ae0033862a800ce072e0033803e800ce034600338279800ce03c2071e800dc003c00370001000dc104c003701a5000dc234400370009000dc1e2c00370411000dc2d2400370017000dc0ffc003703fb000dc0fdc003703f3000dc00cc0037005f000dc07ec00370061000dc1bd400370a93000dc006c00d7096f0035c0cb400d703ed0035c10d400d701390035c1bcc00d70af106284018603f6006180048018607ea0061855580186155206cc802fc07a400bf0413002fc069400bf0395002fc104400bf001d002fc014c00bf0009002fc1e2c00bf0401002fc2d2400bf022b002fc08a400bf0b03002fc29ec00bf0d09002fc28d400bf0c55002fc178c00bf03f5002fc01f400bf0087002fc037c00bf03f1002fc16cc00bf0bd1002fc1dfc00bf03ed002fc285400bf0305002fc115400bf086b002fc2dc400bf0aa7002fc2f4c00bf087f002fc25dc00bf0415002fc03e400bf00f7002fc030c00bf0cbd002fc1f7408f500338007800ce0012003383c5800ce00020033800b800ce0066005f80fd8017e00da005f80358017e009a005f81238017e155202488026c07ec009b04130026c2f8c009b0bdd037b400ce072a00338208800ce003a00338029800ce0012003385a4800ce04520033853d800ce146a0033862a800ce07ea0033803e800ce01be003381f8800ce0b66003381f6800ce03c2003383a2800ce17be0033838f800ce17aa00338104800ce154e03ce8007c0004001f04110007c0074001f00530007c0024001f078b0007c2d24001f02290007c29ec001f0c6b0007c003c00670a090019c01cc00670a030019c034400670d090019c315400670cf90019c28b40067007d0019c037c006704f30019c25dc0067009d0019c02540bb5) (ReplayFast.packedGroup 4 0x5f81fd8017e07ee005f85818017e1b6a005f80d28017e00d6005f802f801b61416006d85a1801b60ff6006d8657801b60782006d86a9801b60c4a006d8507801b6101a006d821c801b6059a006d8465801b61096006d865e8285200d702270035c002400d701fb0035c359c105d005f80078017e0002005f82098017e034a005f800d8017e11a2005f86da8017e022e005f81138017e0822005f800e8017e00a6005f80048017e1692005f81158017e002e005f85818017e14f6005f802f801ae00d6006d8194801b600da007181fa801c60ad6007181f8801c60656007185be801c60ece00718425801c61ae60071849e801c600fa0071850a801c60782007185e8801c6197a0071840681f5200db02270036c104c00db08d10036c104400db00090036c0fe400db06df0036c1bfc00db0c430036c1be400db0a7d0036c0ff400db0caf0036c100c00db04550036c21ac00db0b710036c24f400db0a0f0036c0b3400db07670036c021c1521006b808b801ae044e006b8209801ae11a2006b8004801ae08e2006b83a2801ae049e006b85ba801ae07da006b84cc801ae07e2006b81fa801ae0dbe006b8657801ae141e0246802fc104c00bf0411002fc08ac00bf0229002fc002400bf0b03002fc2d4400bf0b4f002fc354c00bf056b002fc0b3c00bf032b002fc0c9400bf0c39063d4006e001e001b80008006e0822001b800e8006e00a6001b80048006e0f16001b85a48006e0826001b81148006e002e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf0029c234400a704110029c005c00a700090029c2d4c00a703f50029c0fc400a703ed0029c1cf400a700d30029c01b400a7001d0029c0f0400a703870029c203400a708e90029c232c00a701b3039040076003a00538029801c60012007185a4801c604520071853d801c6082a00718435801c60b0200718370801c60aee0071855e801c61ae2007182d9801c6147a04f48036c089c00db03950036c08ac00db02290036c002400db07090036c0f1400db01a10036c0e7400db01850036c115400db09b50036c278c00db049b043d4017e0036005f808b8017e044e005f80008017e0826005f80078017e11a2005f82088017e003a005f80298017e0012005f85a48017e0456005f800b8017e07fe) (ReplayFast.packedGroup 0 0x29c089c00a700010029c104c00a7))))
def a22 : List (Nat × Nat) := [(3,0x5550e2830013008003801840a004101f00bc032011), (7,0x35803f81fa0e4070030015c070030810405e011), (13,0x35803f41c80e006002b8100070030810405e011), (14,0x155038a0f80720380102078038017809e04101f00bc03e011), (25,0x31b07141fe0fd072035019e0ae04f027408203f), (38,0xd601c507e830015c09f04e826408203f), (41,0x6b02aa03f41c80e006002b813c09904081e00e006102080f805e011), (47,0x35803f41c80e006002b813e070030810405e011), (48,0xcb81c507f83901c00c0057027c08203f), (53,0xd600ff07e83b81c80de05d020408203f), (54,0x38a0ff07e83801aa0ae04e8264102041)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1777 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1777 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1777 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1777 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1777 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1777 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1777 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1777 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1777 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1777 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1777 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1777 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1777 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1777 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1777 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1777 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1777 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1777 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1777 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1777 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1777 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1777 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1777 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1777 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1777 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1777 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1777 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1777 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1777 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1777 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1777 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1777 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1777 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1777 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1777 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1777 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1777 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1777 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1777 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1777 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1777 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1777 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1777 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1777 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1777 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1777 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1777 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1777 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1777 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1777 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1777 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1777 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1777 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1777 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1777 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1777 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1777 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1777 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1777 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1777 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1777 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1777 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1777 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1777 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1777 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1777 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1777 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1777 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1777 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1777 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1777 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1777 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1777 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1777 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1777 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1777 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1777 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1777 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1777 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1777 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1777 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1777 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1777 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1777 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1777 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1777 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1777 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1777 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1777 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1777 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1777 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1777 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1777 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1777 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1777 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1777 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1777 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1777 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1777 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1777 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1777 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1777 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1777 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1777 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1777 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1777 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1777 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1777 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1777 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1777 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1777 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1777 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1777 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1777 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1777 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1777 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1777 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1777 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1777 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1777 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1777 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1777 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1777 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1777 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1777 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1777 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1777 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1777 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1777 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1777 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1777 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1777 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1777 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1777 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1777 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1777 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1777 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1777 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1777 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1777 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1777 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1777 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1777 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1777 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1777 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1777 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1777 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1777 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1777 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1777 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1777 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1777 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1777 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1777 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1777 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1777 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1777 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1777 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1777 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1777 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1777 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1777 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1777 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1777 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1777 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1777 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 10, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1777 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10634) : outRef i%2≠0 → outRef i/2<1777 ∧ newAt (outRef i/2)=i := by
  by_cases he0_83 : i<5312
  · by_cases he0_41 : i<2624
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
    · by_cases he41_62 : i<3968
      · by_cases he41_51 : i<3264
        · by_cases he41_46 : i<2944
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
        · by_cases he51_56 : i<3584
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
      · by_cases he62_72 : i<4608
        · by_cases he62_67 : i<4288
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
        · by_cases he72_77 : i<4928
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
  · by_cases he83_125 : i<8000
    · by_cases he83_104 : i<6656
      · by_cases he83_93 : i<5952
        · by_cases he83_88 : i<5632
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
        · by_cases he93_98 : i<6272
          · by_cases he93_95 : i<6080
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
      · by_cases he104_114 : i<7296
        · by_cases he104_109 : i<6976
          · by_cases he104_106 : i<6784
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
        · by_cases he114_119 : i<7616
          · by_cases he114_116 : i<7424
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
            · by_cases he116_117 : i<7488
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
          · by_cases he119_122 : i<7808
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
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
    · by_cases he125_146 : i<9344
      · by_cases he125_135 : i<8640
        · by_cases he125_130 : i<8320
          · by_cases he125_127 : i<8128
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
            · by_cases he127_128 : i<8192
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
          · by_cases he140_143 : i<9152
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
      · by_cases he146_156 : i<9984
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
        · by_cases he156_161 : i<10304
          · by_cases he156_158 : i<10112
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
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
          · by_cases he161_164 : i<10496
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10634 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10634 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10634 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10634 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10634 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10634 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10634 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10634 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10634 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10634 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10634 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10634 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10634 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10634 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10634 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10634 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10634 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10634 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10634 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10634 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10634 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10634 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10634 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10634 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10634 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10634 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10634 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 49, newAt (1728+i.val)<10634 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1777) : newAt i<10634 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
