import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x9b166ba9aae67f461a6b99aaa67e46103550d4c352460a67d07c81f140b902507b41ec40886ba1c547611a3c6e29a7268d99f09d299ecd0e2fc03452fd83420d04bf12fbcbee0cfa67a27781e107809cd077453714a85220ff44040ffc3fe0c243050c103030af82bf0ae82b906c01af else (if page < 2 then 0x34c9717350182c2e38b9e5b1d7ec5b1580a21988699ac2684145977f59f576a5d8a6c9107441c59503595b656d89ab96c80b502d3591c1fc59f167759d816f05b965d5965657594965038c4e3c4b44e2e390d2d938c142e38e92cd9b466ad54d0bd59b426ac26649b31fcc7ff20890dd else 0x9c066e69b826d99b3e6c39ad66a89a666899c367089b966df9b626ce9b0a6b49a9e68855495435545830555983363be7079bd66e49b7a6d79ace6875189471603d47560458d94bc12ed5e352ee9bbd24048fa6ee45156cf9bf66f39b8a6dc9b566cb9afe6b19a926959a14e5634ccd41)) else (if page < 4 then 0x599d67259c5670588963558a9623876e1e48e961d787a63ad876641e8e8550b90d93fd7f49f2e8b462e68d7236d8ce5d1c7461d178bfe29a6ffdbfe6ff5bfb8a41bfa805ded879bdea77ff5fcb78220ea83cdd0483b1d0081d1fc36f89fc86f81fc56f7de107365cd87221bb79c3e70e else (if page < 5 then 0x5b4d5dc56653a64c5d252466915a40fcf4b3020ba327bc41f0d742d705ca633999a50499aa4b5930661893024c4911a44f996a37f8e423148c821fc972e18f86760b582ce0c19605f5e970e57b968ddfa5e697aa768654d767e548748dd2274825919641c95951e53d701255e9575668 else 0x30d0c102a38a8d2a30a8b2a24a882a1ca8629f0a712990a592920a27280c8ee23b48ec23ac8e823908e1236c8d2184c6121844610183c60e183460c182c60117c85e3174c5c5169058915bc55694e96456609968659194964c18f763c18e5636989c614583e60d182560497f65c816e7))) else (if page < 9 then (if page < 7 then 0x473d1ce47351cc472d1ca47251c8471d1c046dd1a142990a542910a342890a1428109f426508f41e10513e14f843e0cf823e00f7f3df8f7c3de4f703da8f6436b4dac36acdaa36a4da8369cda63690d9a3644d7835a8d583538c7531d0c7331c8c7131c0c6f31b8c6d3198c5e3140c42 else (if page < 8 then 0xd101e40788123046274b583960d583160b58296095815604580d60157f95fd57f15fb57e55f057bd5ee57b55eb57a95e957a15e757915e357895e1577d5de57754ce53354cc532d4ca53254c84f653d84f5d3d64f553d44f4d3d24ef927649d527449cd27249c527049bd26e499925a else 0x7e6df9a89be47889ba404900a2667e3dd0873adce87371c006f91bc66eedb616cd5b146c1db096be594064d993446616e646596e463b168163516633018c0330109ee259965c596d7ee0404d2e48e0d2454592322e2113b50a895f565c964258d4c425893b74ed93b53f5cf622574957)) else (if page < 11 then (if page < 10 then 0x5d5598d65f67449cf673c9cee7399cda7359cd27339cc00325621de79671de85898e0595e4eec578161b28049f22924a4736950ac2a296345af25f2966e599995e2a39932598840a6149655fdf98025fc9599f9d955655497f65ec97a1aef8dd6166922e1708dbe086824a3017df9f97 else 0x6f1c60056708ce289a47e953a3842f250a715054cf49dd1548c6171a2f16741906647f2a3daf73294ac557fd60f77c4f1000b06578d9223250bcebc56118a4228a73f58a57884758f0a6f2a2fa004141e4ab51f5434563a62197d83290ac463458b35fa57e85c198e901656b658f55f1) else (if page < 12 then 0x89e3d80dac252240039a57dc5cb410db527099c2e7dc9d3986a21ad7ef622e975c2567881fe8942a1ac7f81b838a2232c8421e3d60d5fee95c1c24605a10f9675dbf77923e30f91c2588a222c8f99c2a78ba4f893e9dc576f1dd3665dc408abe34d75a1b785df924a9d20fbf5231615 else 0x2714bea45e238207293b8831e2895521b446fb9141584962c58b60fb8579b9c6abe41092164826e51a4c979a4ba4e255f31b5557327a81568da962f584ddbe2800d75495cd8f0a814b5610d590561c4dd5ed03cf0f614b152f83f408305de173160257e15bd570047d121c4a213584f0)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2090786023038c62848fe02d802f1eed78b01d97ce8051cca04ac8f864e41cf9d2466629bd3b05f4c41980f577081a02142e71e2357082bb03257dc499163b5add70747dd0d3621582b58f14204abd7d941a582653414d15f495892f5d49d07e562574e9be855f4b06097d4a4406501e else (if page < 15 then 0x515d979582059418545af80d207f49e55ec2a88c923e5c06909152510d804913ac4ea650f423439355a98bd4fad12c8459197153a585c284587513a0ca92362e154736821a0b5dc58a25c6c2a69d08f9423e560031d91933d395fa62102a35dcc0b81c182a287ad6a14120f959d19cf7 else 0x631087705d5b7d53f25f56df17163b1d4980ee17f96314b9d6504b127fc65f4394961659240940f84ec34106574629c7b30dbc4b31a504223ab442b4044e3208ac7411e7478233b06960c7c7f90eec65b58c4ced58c14680899553199d45e550230234edbec744dd0d58ce5cf8dc1bea)) else (if page < 18 then (if page < 17 then 0x5c189e83a562b062a44c124d6321f71401121843e5fe830c5f6a56d5484a154bb04b4938416819115e557d10a82b18de43298c7736b8f5f696cf603518d481f3993b1130257574d61a58a022a11d4e71118c5397fd16273b70e511fed6111120d3455d047052ba56c778a2dd4028229 else 0x1a64e1c4479c4375957c43cd161e3d09bf15865621588162466c5f6a54aa0d753d5a6469ad2782a41b89680e42e00048bd681599a05d9c34739d76756796c1527961f54ac21b137c22458b84e8632cfe961507e874f55f620d94463cfd49f600478c173c5f119916103a0544d8f956d0) else (if page < 19 then 0x403d7144eb05013a0044703b8b0f156d48d0dc06c702d479719815190a64b7a0dba429676cb2b2dd53f62e889242e9e36e93ac6d01f7d2d011488032e6e25673f25a95c5469b38f523b0748af7895dba53cc5460581d86a865c0e002f55a6549849f4fe04ee1f5db8b4e888604e803b7 else 0x755e35d67ca401889d9ed6b865c58a4a2d59749932971a1f9978663a2810f401740e291d8d61c1d6957912f154b5819be558dd1316714c5c17c0a0227a58003e05e5858e034c2594f4127e40136b549613b791c65655d709d0185b01b855100e40680d9c0df2f605031ab40cb3ab9432))) else (if page < 23 then (if page < 21 then 0x8d1d5d258d9b7b59824005e293f308b1a07392d7fd0f9cb3e7fc14f121d15f212c02a507fe0de727012a2190f9257d5d4a7004e5d630977525d9b6d8d2e41370a45ff8a36332157ce429cb97d712589b162fa3fe4ea009119045453cc9a9b6b225758d9a2d267d60446a51ad86ac619b else (if page < 22 then 0x803a0116b35ffb692df6b80a5bed7de206381b60696f69a0c50b221668b9bd83f0d54a5159f6208b4f485860f3d3d24f3c4ec41738f685df43d8669158003d1540eba4e382d8961d63916e06161091513791e08711584c8892d8828afdac355560671728e933289fc28401a5369e53fb else 0x569da5978a9ac012b0cfe2b0e3568bc21c852d80d51bde4ee546a3a90d7e2b370adc28908576583680e856762ad6b500de6b8ceef00c0e0612f4c0168e8100039e56f7fb21aa51100d23b3146d7a28056396cdff6b459385f580e503984ca6a654f23938cb612604f239600d46201e8f)) else (if page < 25 then (if page < 24 then 0x8f88b34503e1d08799614651832c350cd3e7db461456615e69c406d2524c78b8ba1a8b8581b688eb93c76a35a7b1d5d05d116dd6a59b6095205c0d96a1569c69782a9108c4308011abb75702a83b8c0af1d608722bb248c12701941c2406a34b40a469c96966af569e109e1b537ddb45 else 0x1bfd42d13d86ab388d3ab56840426af15a2773db97011610680c9aaa449045839d4a851b397e713f404710d1ae85a69a661105dec676966b5e89e6857624208f586d17bb6008939480451619a168663aa1b2635f54e605319559f66cee00353d1b712894e2a38ec6ee8b7242320b06f1) else (if page < 26 then 0x1ec07c41d647c944d405e018083e56fd5bb4e75e25021044611687b911b9beb1de163e3009a5f053159f1305ca3541079f80c443c847049502e63b06bada1b11913c803740d6017da630195a14117406669399e7804093855e00fa20ecaee4f34ea367662c050f90f96e8d459033d797 else 0x9d3ce894b850f14c452e63a284ed4c41e3a01ada1a118879847e116687a999211e10e71d807de3aacb41625daa922280b011bda6811a4467222542b6b3d98e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x69e07f29e687d06b0c07067be79a9e69ab23ad875f6a2e79a68cda656ad116f110ca4c1ba9a6757cc47a9e6a79a9e695591dd47c40299a9511ec7f9582e79a1dd8d4013404d92ef07d33d7cf606a3561e9e68a4d68780006899a991df47d64d38774170879a1fe08bc224d46c3de5974 else (if page < 2 then 0x88e9a369e6a79a9e6a79a6a8540a9e6876e9e6a79a9e6946e9e687d8118679a51bcf619e69a819e6a79a9e68a3d9e6a79a9e684c99e6888f1ed1a779e6a79a017a79a9e680989e687f39e687236bf87f49e6a1e19e69aed9e680b04aa279a9e69a8a20885291bd06f21bcd46911bc7d4 else 0x9e6a79a9e6a79a9e689169e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a11e279a134a79a9e694039e6a79a9e6a79a119279a9e684969e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a88ee79a9e6a79a11da79a9e6a79a9e69a82828e79a9e69a851dbe79a9e69a35)) else (if page < 4 then 0x9e6a79a9e6a79a42fe40e8908aa19e6a79a9e6a79a9e687d59e6a79a9e688079e6a79a9e692e79e6a79a9e68faf90d279a9e68f579e6a79a9e6a79a583679a9e6a79a9e693237c0ceeb9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a227279a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a else (if page < 5 then 0x9e6a79a9e6a79a039279a9e6a79a9e6a79a9e6a79a9e68db69e6a79a9e6a79a9e6a79a9e6a79a9e6a79a2080eed9e6a79a02d279a41f679a9e6a79a9e6a79a9e6a79a9e6a79a9e692e59e6a79a9e6a79a033e79a9e6a79a479a79a9e6a79a9e6a79a9e68c8d9e6a79a9e6a79a9e6a79a else 0x31bcc502bb8aec2ba0ae12b68ad12b28ac22ad8aab3e9ca952a18a6729189262494923248491a4b38914243c906193464c1928647190463a18c862c1898619182c5fd17b05d916f45a0161c5689e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a))) else (if page < 9 then (if page < 7 then 0x48b122a489d224488521b484d20e481d20047e52e1441d105616110043d991f65ad0e343610d043a50ed3f28fc93f1cfc63f00fbb3ee8fb73ed910359f0fa13840e0e3828e07380cdfc37b8de8377cdd537305db3698d96360cccf3334cca9e68cc432e8cb132b0ca5327cc964284c80 else (if page < 8 then 0x9e6a79a177279a04ce79a643d85b88f640d660d95f6515919644d94461d987161b186761819415c897215c817175bc16f25bb96e95a7569b5a656945a316875b896d56439526547d519544150c50b152350a542650954205059411503d2e354952df4b712d550ad2c04ae12b14a9d29b else 0x9e6a79a4a4679a9e6a79a9e6a79a9e6a79a9e68ef69e6a79a9e69af39e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a370a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e685ee9e6a79a9e6a79a3d6279a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a)) else (if page < 11 then (if page < 10 then 0x5f5a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a88fa79a9e6a79a5a4221428e8a352a20a833795b6c2b70a239e68da89e6a79a9e6a79a9e6a79a9e6a79a4ace79a1f9679a9e6a79a9e6a79a9e6a79a9e6a79a02b679a9e6a79a9e6a79a9e6a79a9e6a79a else 0x9e6a79a9e688ff299679a9e6a0799e69109154d54d4ba279a9e6a79a9e6a79a9e6a79a2bc279a9e6847061fd98f9e6a39c9e687e6830e79a9e6a79a9e6a79a9e6a79a890679a9e6a3289e6a3299e6a79a9e6a79a9e6a5569e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a983d755) else (if page < 12 then 0x9e6a1989e6a21e9e6a79a9030ea0399e79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a955e79a9e6a79a9e6a5589e6a79a9e6954e9e6a79a9e6a79a9e6a79a553e79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a6a1279a9e6a79a9e6a79a9e6a79a9e6a79a9e6a157 else 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a63e4cd264a679a9e6a79a9e6a79a9e6a79a9e6a79a9e6864f9e699909e6a79a9e6a79a5a7d9285f5e79a44292e961992ea9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e687e29e696f6334ce152bce40a8fca79a9e6a79a9e6a79a)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x9e6a79a9e6a79a9e6a40b9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e688659e6a79a9e6a79a9e6a79a9e6a79a9e685df9e6a79a9e6a79a9e6a79a05ea79a9e6a79a182a79a877e0529e6a79a9e6a79a890223f9e6a79a9e6a79a9e6a79a9e6a195 else (if page < 15 then 0x9e68c8f885679a28a8a4b9e6a79a26485e19e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a877a79a9e6a79a9e6a79a9e6a79a88da79a88e279a88f279a9e6a79a9e6a79a9e6a79a9e6a2399e6a79a9e6a32a88de79a9e6856b9e6a79a612279a9e6a79a9e6a79a9e6a79a890e79a else 0x9e6a79a9e6a79a9e6a79a9e6a79a480679a9e6a79a9e6a79a953a79a9e6a79a9e68fc19e6916d9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e686079e6a4119e6a79a9e6a79a9e6a79a9e6a79a649e79a266a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a290279a9e6a79a)) else (if page < 18 then (if page < 17 then 0x9e6a79a9e685f09e6a79a9e685ca9e6a79a9e6a79a9e68f369e6a79a9e6a79a9e6a79a9e6a1dd9e6a0c6176a40f9e6a79a9e6855d2aea79a9e6a79a9e6a79a9e6a79a9e6a79a9e697c015ba79a9e698439e6a79a9e688ba9e68a5c9e6864e9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a else 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a5559e6a79a9e6a79a017e79a9e6a79a9e6a79a9e693df15ca79a9e6a79a9e6a79a21b54af9e6855f9e6a79a195279a) else (if page < 19 then 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a else 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a))) else (if page < 23 then (if page < 21 then 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a else (if page < 22 then 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a else 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a)) else (if page < 25 then (if page < 24 then 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a else 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a) else (if page < 26 then 0x9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a else 0x279a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a9e6a79a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x25e12d9784a65e11f978447f01880bc0572d094cb423f2d088ed01880b4057ac07602b005f602f015802f580b405600bec05e02d015ca42239c06e027003e7017809c00f9c06e02f013e701b80a404fb80a404e007bc052027003ee02f014809f08084032011c202100e80470808403e0118403e019008c201f00e80463e11d8f84663e1118403e01b00bc74223840ba02100edd01080740376c07601b005db01d807c0376c03e01b005f601f00d802ed80ec03a01bb601f00e806fb00f8074037f00e806c01719088d701b807c02f5c03e017003ee01f00b801f700f806402ff00c805c00ff80bc03e00f9e02f008803e7807c02200f8403a011006cd016804401b3403a011006da01d00880366807401a00b9a011006802ed0088034017d0088034017880a402200992029008802648064022009a4032011004c9008802400f48044012007,0xa2e0a180a0209ec09d609a90993097d09670939090b08de08b00883086d083f081107e307b50788075b072e070006d206a40677064a0634061e060805db05c505970569053b050d04df04b204840456042903fd03e703b9038b035e0331030502d802aa027c024f022101f301c60198016a013d011100e400b60088005b002d0000) else (if page < 2 then (0x6102e813403bf40c205d026fd02e816c03bf40c205d02df902c8124033e40c205900cf90308164093e40c205902af902c815c093e40c205902bd102781240234409e04d008d3c23f4f088d380dc05e028013c0940460076781bc0be04fcf02f813c08f9e06f028813f3c0be051027d3425bb409a045006dd026811401bb409a04b022cf026812c017ac09e04d025db02781340974908ff90348164093a4092045004d90248114013a4092047022d7027811c00f9c0ae04f023e7027812408f5c09e049023e2819408a005c502a811400b8a06502a8117140ca04d022e2815409a045c5032812408b8a0550248117f80fc05e01ffe03f01b807ff80fc06e02ffc06e02f00fff01f80ec03ffc07e03b017fe03b017807ff80fc076037fc07603700ffe03b01b80be7612f9d847ff81ec07e03b9d02e80f403e01e00ec06401a9b84be6e11f9b02d807c03801b80c804c0169b02d80ec03e01c00dc064016c405a029008e202f0148047101780b4023880bc05a029,0xb9b0b6d0b3f0b110ae30ab50a870a590a2b09fd09cf09a10973095d094708e308b4088508560827081107e307b507870759072b06fd06e706b9068b065d062f060105d305a505770548051904ea04bb048c045d042e040003d203a403770349031b02ee02c0029302660250023a020c01a80192017c011800b40087005a002d0000) else (0xbf853efe13bbf84defe12fbf84b6fe129bf847efe11dbf8466fe111be85e6fa161be84eefa137be84befa12dbe84a6fa11fbe8476fa111fe07b03580efe81ec0b603bfa07b03580efe81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2161bc8526f213bbc84def212fbc847ef2111f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067fe06f02780bf7819c09e02ffe06f033813f781ac09e02fb68517e81b409a02dda06b02680b6d2145f206902480a7c81a40ce049b0853ec2149b084eec2137b084bec212db084a6c211fb08476c2119b08447f817c09e01ffa05d0268077e81840ba01d,0x7c007aa0794077e07680752073c0726071006fa06e406ce06b806a2068c06760660064a0634061e060805da05ac057e0550052204f404c604b0049a0484046e04580442042c03fe03d003a203740346031802ea02bc028e0260024a021c01ee01d801aa017c01660150013a0124010e00f800e200cc00b600a0008a005c002e0000))) else (if page < 4 then (0x66831410a045d5066831408baa0c90628117341920c5022e082f81780b805802800810006082f81780b80580102000c105f02f01700a00204001820bc05c02c0140040ff05f82bc13ffe0bf05b827ffc17e0b7057df82dc15e09fff05f82ec13ffe0bf05d82befc1760af04fff82fc1760b7bf05d82dc15ff40be05e02ec1640aa01d7f83dc17e0b7be05c02dc1640a604b00dafc16e0a704bf882c415a091f105882b4153e20b105782a7c41620af056f883b41620adbf05d82bc157d60bb055822eec15a0ab045d782b415608bf107482c41537e0b7057829f9c16e0a7043f382bc14e087b7057829c10f6e0a9053821f9c15e0a9053d782a414e087e10508274133c20a104f82468413e099048d0827c13a091a104f82741337e09f04d825e8413e097047d0827c13a09bdb05d827c137b609f04d822f6c13e09d04dcf827413608be106c82841334209f04c825edc13e097043eb82dc132097b704c825c10fae09f04c825e7c132097043e782bc13e08fcd04e82341175a09d046822f24152099044d48264112087bf85f6fe179,0xc7b0c4c0c1d0bee0bbf0b690b120abb0a640a350a0609d709a80979094a091b08ec08bd0867083807e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301a401750146011700e800b9008a005b002c00160000) else (if page < 5 then (0x3240937e03fbd01ed880c6bc05f5a02dab015d480a69c04f420219b00dcc80665c02f1a00d8b005c480261400b0107f83c41c30107f83f41e30107f83dc17f0107f83ec1effe0fb06d82effc1f60eb05dff83ec1d60dbfd07d83ac177fe0fd07d82effc1ee0d705bff83dc1ce0b78083f41e20edf1076833415bfa0f107682b7c41d20c9054f883a41ce0a9ff06f833c13ffe0e106f833f841ba0cd04ef083741b609de106c8324133b20d70648267841b20d704cf083641ae0c9f1068833c123e20e1068833fc41a20cf064f8834419e0cdee06f034019e0ca063023b3c18e08f027ef833c18e04fdd066831411bda0dd0668317341960c5046ee83341960c5eb067832c117b60cf065822f3c19a0cb045f5833c19a0cbdb0678334197d20c90628227a41b20c9062ec832418e0c5d7067831c10fce0cf064831f5c19e0c9063ea831410a045,0xa320a1d0a0809f309de09c909b4099f098a09750960094b09360921090c08f708e208cd089d086d083d080d07de07af07800751072206f306c4069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x30015009c02000a00398009e04e010003c01cfe06002600fc04000c7e030013007c0200063e018009803c0100031e00c004c01c0080018e006002600c004000c67030013004e0200063301800980260100031900c004c0120080018c005d026008003a00c6002d813004001b00630015c09802000b8031800ac04c0100058018c0054026008002800c60027813004000f0063001380980200070031fc0c003f0100027f00c003c0100027e00c00380100027c00c00300100027800b602000d8027800ae02000b8027800ac02000b0027800a802000a00278009e0200078027fc0c004801f8080010fc06002400f80400087c03001200780200043001200730200043c01800900380100021c00c00480180080010ce060024009c04000866030012004c0200043201800900240100021800ba0480100074010c0057024008002e0086002b012004001600430015009002000a002180090020008c0218009e048010003c010c004e024008001c00860026012004000c00430012004000980438a0c4e28113f40fbf607bf903cfb81dfc40e3da06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702bea81573409b9604b,0xd960d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09e10998094f090608bd08810845080907cd07910755071906dd06a10658060f05c6058a054104f804af0466041d03d4038b034202f902bd0274022b01e201a60190017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x7f030015807e02000b3f01800ac03e0100059f00c005601e008002cc005601cc08002cf006002b00e004001670030015806002000b3381800ac0270100059980c0056013008002cc806002b00900400166002e815804001d00b30016c0ac02000d8059800ae056010005c02cfe06002a00fc0400147e030015007c02000a3e01800a803c0100051800a80398100051c00c00540180080028ce06002a009c04001466030015004c02000a3201800a80240100051800ba0540100074028c005b02a00800360146002b815004001700a3001580a802000b0051fc0c003f0100047f80c003e0100047f00c003c0100047e00c00380100047c00c00300100047980c00260100047900c00240100047800ba02000e8047800b602000d8047800ae02000b8047800ac02000b0047800a802000a0047fc0c004f01f808001efc06002780f804000f7c030013c078020007b0013c073020007bc018009e038010003dc00c004f018008001ece060027809c04000f66030013c04c020007b2018009e024010003d800ba04f010007401ec005b027808003600f6002b813c040017007b0015809e02000b003d800a804f010005001ec004f010004601efe06002700fc04000e7e030013807c0200073e018009c03c01000398009c0398100039e00c004e01c008001ce006002700c004000e67030013804e02000733018009c0260100039900c004e012008001cc005d027008003a00e6002d813804001b00730015c09c02000b8039800ac04e010005801c,0x1163111a10d11088104c10030fba0f710f280edf0e960e4d0e040dbb0d720d290ced0ca40c5b0c120bc90b800b370aee0aa50a690a2d09f109b50979093d090108c50889084d081107d5078c074306fa06be0675062c05e3059a0551050804bf0476042d03e403a8035f031602cd0291024801ff01b6016d012400db009200490000) else (if page < 8 then (0x2b00d802e3805c00f3805c00f1401a0058a009002f40396ff03f018007e03e0103f81f00c003f01e0081f80f806001f00f0040fe06001f80e6040fc06001f00e6040f806001e00e6040fe07803000fc0700207e03c018007c0380103e01e00c003c01c0081e00c003981c0081fc0e006001f80c0040fc07003000f80600207c03801800780300103801800730300103c01c00c00380180081fc0ce06001f809c040fc06703000f804e0207c033818007802701038019c0c00300138081fc0cc06001f8098040fc06603000f804c0207c03301800780260103c01980c00380130081c00cc0600180098040fe06403000fc0480207e032018007c0240103e01900c003c0120081e00c806001c0090040e006403000c004802067032018004e0240103301900c00260120081fc0c005d01f808003afc06002e80f804001d7c030017407802000ebc01800ba0380100075c00c005d018008003acc06002e809804001d64030017404802000ebf81800b603f010006df80c005b01f0080036f806002d80f004001b6002d80e604001b78030016c07002000db801800b6030010006d980c005b0130080036c806002d809004001b6002e816c04001d00dbf81800ae03f010005df80c005701f008002ef806002b80f00400176002b80e604001778030015c07002000bb801800ae030010005d9c0c0057013808002ecc06002b809804001764030015c04802000bb001740ae02000e805d800b6057010006c02e,0x10ea10ca10a9108910681047102f0fe60f9d0f540f180edc0ea00e570e0e0dc50d890d400cf70cae0c720c290be00b970b4e0b050abc0a730a2a09e10998094f090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0483043a03f103a8035f031602cd0284023b01ff01b6016d012400db009200490000) else (0x5e8256e412b720a5bd05cd98296e4167760b7059d682a414b3a09904ae5826c1175608f045cd823c1179608d045e3829c10f4e097043cb823c10f8e089043e2829410b8a095042e2823410b8a089042c582161c10bf40f2075f6073ee073f606b015fb035812f681ac057b40d604bf606d035e9033811fb81a40cfb40ca045f605b00ddb025806ee816c037dc0ae017aa04500add02a8116c815408b6c0ab4403201500980480228013e80f403bf407a02df405a01dfa03d01dfa03b016f901c8067c80e4053e40720379402bd407be8057900afa039cc02be80cf9019f6037019da029012ce023aa01d00af4032015,0x77b07660751073c0727071206fd06db06b90697067506530631060f05ed05cb05a9058705650543052104ff04ea04d504b404a0048c046b044a0429040803e703c603a50384036303420321030002df02be029d02890232021101f001d001af018f016e014d012c0119010500f200df00cc00b900a60093007300530040001f0000))) else (if page < 11 then (if page < 10 then (0x38a0c002776b07f01fbb583f00f9c08db7ac0d13ab8d0fa20cbfa18cbb8d8bf78d0bf37e8ba77e0ba3698aff55010c0840030012f807f03e81e80f205c01e7702ec1600af053023a000fc07083781b40d806a0340199dc0be05802bc14c08e80030417c0bc05b82800816004001840b804f026808003fc50668326c008003081780b805001078036418009903c01c00900408003841820be05e02e013e040fc050827c0f804000e00628413c0600200078038018b905b8100050018f8054028413e07802000a0031c20dd06002780f804c020007ad007003481980c80480147c83641920c00300100031c20c105f02f01700b002071409a049fd07a8357ec1d60cbed075832fec1da0ebe9073829fdc1d20e7fb06d832f741b609bfb06e836f741b60cbf706b825fdc1be0d7f706c835f641ae0c7d50628257d41aa0c5dd06a83176c1afb60d5d706af203501980c80628213f417a0adbd0568277f417a0bbbd05d8276f41760adb90548266e416e099b905b82a7d01780b805902901294a095,0xbfe0bdb0bb60b910b790b610b490b310b190b010ae90ad10ab90aa10a620a0b09c20951090808b1084d082a07d30770070c06b60660062405c1055e050704b1045b0438041603f403d203b0038e036c034a0328030602e402c202a0027e025c023a021801f601e101cc01b7016e014c012a010800e600c400a20080005e00150000) else (0x1700a004e826411e087b604800d80210007f03e81b80d805e02d813407d620a904f010005c01e009f141980c0054827811204000f0063fc1dc0e706f035c17c0ba8003fc1c20d5068033c18b0007e83d01e20dc056ce817407a01f00ec05401ae283301900c005401000518009e048013c08002f007e603201800ba02000eb8a0cc064030015c04001775638183900f206a03480a6000f107703b01a00a9e2819409b3a05d00f8076039015006b811ac7fc1dc0e706f036817c0ba05bff83d81dc0e706f036817c0bae283001300850200063c41c80d4068833c18a084b4c09c00e5a604c00638a0e006603201800600207141f80cc06403000f8040ee05f02c015e0aa0477003781800be04f827013409804b0082aa002800c0048c018409203800c8050023e20ec074034019e0af056f883841bc0dc06c0283f81f40f204f02680ec06f6004001840bc05c02481140417c04001f40e806c02e00f3ab1c0c0d40660327203001740b405602a0130038012dd86aff106082f81780b80500103ab1c0c1c807f037819009f6c03801b40d406402600b3801a00c005802781380910470230041700b0054829011e087f1076039c1a00cf05802a7901680ac05401100480140060026362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a8300081c08dda0e00306da35783581a805602a5a82bf82700396a0afe09800c72c38b83980cdcb0e060e40326da35883500a9b60d5e0d402a6b03438330099d58e5a0ea0355540450210014004d1065d06401238a0ce02071409c040,0x11f111a81179110910b310420fec0f950f4b0ef40e9d0e470dfe0da70d4e0d040ce10c8a0c720c0f0bac0b620b0c0ae70ac20a6b0a1409cb094e091c08c5086f082607d1076d071606d70668065005fa05a1054a04cd0484042e03bf038d035b032902f702c502930247021501e301b1017f014d011b00e900b70078004600230000)) else (if page < 12 then (0x88014006002000880380110007e83c41dc0cf06682c220050018008002200e0064600b003801000640280088c016007002000c80580291c02e00f004001d00a00330008103f01e00e00600204c008003101700b00500109801c008003101700b0051b80c505e0274134085e105c026412c0940445b828013a09904b0223701780a004e8268129b80bc04e826812808cc005f82e816c0ae04f7f030017e0ba05b027bd81bc0d806b831812d0007083781b80d00504001c20de06e03601a11802c008003201600470030014209c04c0243e01800b905b02a01310107f03f01f00e00607f030017e0ba057027b801800a104f02701315c09e048023c114086f607703a01ce0c60537d03b81d80eb06502abf01800bd05d02b0139800b105702b0150090be02000fa07a0360173e01b20d606a0320131f00e006c83581a80c8b8050026412c0940445e010007903b01a00b1f80dd06d035019809cfc07003741b40d40666f02f813e09a04b023bb81600af055029811de20ee07603a01a00b09601b006002d01500336017009904b0250111c20de06e03601a00a08003841bc0d80680282000f107703a01a00b0d805c028013209404470030014209e04e0242000ff07b03b81bc0be8003fc1f40ee06f02fb7817c0a004f825811dbc0a004f826812c08ede05f028013e09a0476402a01200890430212e01600a90530290111f00e907303901900a8fc07683a81c80cc0567602f01600ad05202338a0c9042eb106a81840be04feac70303e81b40cc02de807038003e81d00d603b01800b4049c505b80df0417c0b8058027c13a040,0x126c121511be1167111010b91062100b0fb40f5d0f140ecb0e820e390df00da70d5e0d150ccb0c810c370bee0ba50b5b0b120ac90a800a3709ee09a5095c091208c90880083707ed07a4075b071206c90680063605ed05a4055a051004c7047e043403ea03a10358030f02c6027d023401eb01a2017f014000f400dc007900560000) else (0x17f03b01780b0057023005afa07a02f01700b604a00d5840f406e03601ac09402a8003c41dc0e806802b63005800f8064022007be02000fa07a02e00cf5418a0bc0500274135ec0f1073833c1920a6be01fc0fa07902e00ef6018a0b8050026410b6e0b00548290132087bc01f40f206102480a6000c105d827c132040e106082ec15e0a90204001820bb05782a4081f80fb07502e8137e20cd05682a413b6c0ae054029c10dc80ac0540294109f00f7073035816dfc0fc07d8368175f80fb0750368175ac0b604f025c10da809c04c0254109f80f807a83901a90007f83f41e80dc05dc001e20ee07403401800ae05402400610207e03e01e00ea06403001500811e03f813c07c02000f80680237c04001f40f405502280f2f008003c81d00ae03800bc700fa061022808003a005ff07e83c41dc0d005802b7841820be05c02bc15a0408003841820be05d8264081fe0cf05f027c13409604770028413e06002000700313e02000fc074036017007a7c07e02000fc0740360174f80fc04001f80e806c01ea401a00b005002481180117804001e40ec07402c00e2fc08003f81e80ec06e02f5f010007d03d01d00d803cbe02000fa07a03a01700792e03700f806002f013003ac008003081780b80580284b007803001680a804800c9601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c5300d805c028013409400c880140040011007003001130038010006202e01600426007002000c405802800860010207e03e01e00e0040c002040fc07c03801800817e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260074b80dc03e01800bc05400e,0x144d13f6139f134812fe12b4126a122111d8118e114510fc10b21068101f0fd50f990f5d0f210ee50ea90e6d0e310df50db90d7d0d330cb50c450be10b8a0b330adc0a860a3009d90983092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0xbe04b010007d030813405e02d008d54088014009a02f014808002355009e0110078012aa04400a004f02280c004001100676a35781a80cc0648003081780b005001c008003201600a554088013c09a04501800a4040011002554088013c09a045018008002200600258010007d030816009a020008f4037681fc0de064027f56381955025c06e03200f806002f0168038009abc1c006002d01580a9b60cd05d828013a099bb050027412808c045c400a0030010004401c005e046af009f0235781ce2005002780c0052020008801fb51c0e3c05e02780f804001f00b0046e802b813002e00c4e817407f02e816c07c03c01d80cb5881680ac054be02000fa074026811407800de106f03701b00d004e8267811abc0c205f02a013f841bc0dc067832414009988013c0600200088030011c08d5e07902d01640330007083781b00d00600278130090bf02000fe07302f00fafc03c41b00d00648318032011004eb12aa03500a801f00e806c02e004d620d702d01531b02d815c03601763706001032f8320091a2419804cbf00ac0165f805400a36d83800c1b6c1b405acb80c002063405b00db1a02b805dac41ac0d402b0152fd02b015002c0146d907003680c005ac6a0c005d01000759781800ba02000eb811abc0b405602a5f010007d03d01e40b803ce284e80f403e01e00ec06e01abc02000f207602a81140713605b01d807c03801b80c800f0006082f81600a00207082f013a09a04a0233b81bc0d0067832812e087be02000fa06c0308154079f40f2061024811403a0198c016006e02000f80640117804001e40ec07402480e27607603701a00ce0460135fc0ec06e034019c08c026,0x133412c3125d121e11ab116c10ef106f0fef0f8b0f3f0ea50e590e100dc70d700d4b0d260cc20caa0c460c070b960b640b000aaa0a5e0a0809b1096508f408aa083707c407920753072e070906e406bf069a06750650062b060605e105a20563052404e504a60467041003ac035502f102a7025e020801b1015c010500ae00570000) else (if page < 15 then (0xbc01fc0fa07902480df9f83f81f807e03e74107803000e0040ba409c04800700219781800900200042e9027812001e00870836c17609d04cf8832415a0a904cda706002b808002eaaa0cc06001300817401980980260062e8038013806000e703011eb12aa04781a805e02a00f804001f00e8038009550220084028013c08a0300100044011d58e5a17c07f83ec17608003e81d005b40078030010007403401400880380196c05e02c00f806e026010007c03200e8003e81e80e806102e01600a003c0104001e40e806803081780b005001c0083f81f40f407902e013c07c03c01bde02c013c07c01f00c8058022008e006682f81700ae04e018008001fbf02000fe07d035817809e03ee283fc1d00e705f02dc1600a98003e81e40ce03701800a40491e02f00f807602000f807401d100278124060029010004401d0006102c013407801d00a0046f808003f81f40e804d01dfc83841820be05d82740812803c81240600290120023e41c20c105f02f013e040bc02000fa07903380dc0532c01d80c005a024008802ef808003e81d00d603b016de010007d03c815c06e019bc02000fe07903a01a006fb00c805c02a014009904a0240109b80cc05e02b014009d04a0240109ac40c205f02a013f5881a80cc064d6207d036819809b5500520190050027ab9ac758808f58804f5803301800ac03e81b40819783880c004e01000398d015c0ac01d80af901c00da06a033019009802c0116350e202c00e60600206b10700182aa00a402200a004eaf07001fc0be054027d540a7044010806e02f013c09a0450180080022004aa8110027812406002000e8046aa006402200a004fd03781b80db06502ec13fac0cba1c502601231a03b017602e01600a3a01bb4047cf8ddb760ad050027412808b,0x1468141e13df13a01361132212e312a7126b122c11ed11ae116f115710bd103d0fbd0f410ec40e470dca0d5b0cec0c7c0c180bb40b510aed0a890a2609cf0979092208cc0875081e07c70770071906a9063905fa05c80589054a0532051a050204a9045d041e03af0363033e02ff02b3020c01a60167011100d20086006100490000) else (0x358197438a065d6065d0e2814409e011d6065d0e280172f871410bf40be05d82a813403acbe1c506aeb032e871410bd58e5a17c07f83ec17608003e817009bac42c008003c81840a804f0248082fc17804001fc0f2074033817807c0388e017004001d00d003358197438a055cbe1c5032eb103c81680b2019ed610007d03b017607903ac600f205501b808003e019f80700364190098d6065d0e2835758817c0a804f00fc001c20c105f02e013a040cbe0c5026012008b55009e02f00780125806c01e00c005a02900658010006102a814008a020c680b605702a004f0007f83f01c20da06c035019e0cc064f5638183981c80660324001f40f4074030816009a03c0100046f017007c03c010007c03a01a0070032000fe07d03b013c07602000f807401d6c07602f013c07c037014807c032011fa05002680c004001d00a004401d0007d03a01840bc05b02800ec041780b003e01b80a403e019008803a000f207603701a00ce058023009b8019a0be05c02700c0040017807ef016007c02000f806402c00e00444009e04901800a404001f008d54088013c092030016808002355022005002780b4052020008df023808003e816c07602000ec4009e049018007c0320118e00f003e01d00a00440172c036013407802d01480463805c01d808003e01d0064700fa04d0100074028011ff07883041780b705801023e08003e816c07602000efc83c41820be05e02bc0817804001fc0f207402c00de20050016808002200e0045f010007f03e81d00d803b8f018409e03e00f80580237804001f40f205802b80def808003e81d00c205b01dfb03b81ce0cf06482dc1537c04001f40d805500eec032416e0a004c821fac19a0b00568290117760b0056829013a08bff07e830416e0b00207f83c41d80e8070833ffc1d60cf06682ec15b6e0a90500274132087,0x1532150014b41482145d141413ef13bd133d12ca124c120211d011ab116c111310bc1080104e100f0fb80f790f3a0ee30e8c0e4d0dcf0d830d060c8a0c0d0b900b210ab10a4209d2096208f3088f082907c3075f070806b1065a060305ac055604ff04a9045203fb03a4034d02f6029f024901ff01b6016d012400db009200490000))) else (if page < 18 then (if page < 17 then (0x1c502680178181c80d40660326582e813809bfd070830417c0b80500102aa011403a011006801a000ff07d03b81bc0b78f017806e02f010007c03200e8003fc1820bc05b82c00812c03581340780300168090023ec0be05b829812c036d5e11e07003500a804f01f008003e0160074400c2049018006402200ecbe1c502ace817403e01e00ec06400d005eb107c01840b405902a65f0e2833019174013c09c04801840b805802780f80777401bc0be05d827c12c01c00c75638181bc0c804f017eb108f01580a804f01f008003e01d0077f83f01f40f807b03801bc0cf06002fb8a0e5060010000b740120010aaa0c806001200815541c00c003001500815541800a802000a2e8026003174013c01eba009c00e555060027008001caaa0c004f010003d740b4e022de06782ec14009f04d8264109748b52022ba45a704f008803d74013c02200f5d004e0260042011d6207388013c09a030010007402200e8c01e40c202000c80580118d016c0ae03f80fffc1fa0c105c028013e040ff07e830416e0a00205e01f00e004001f00c805802800e0045e02e00f807602000f807402800eb004b010006102f013408a03c01800b405202088018409a030016808002200ec6c0b6057024006c01f007f0837017809d04d0266000ff06082f016e0a002058010006102e016009e020e046af02f815009e01ffa079030812405a029008c001820b004e8264081f409e04d01800b404001d008803af808003e81d00d804d00edf010007d032817008a03c8f00f804001f009803af008003e81e40d005701c6b032e87141980c8f107702f815e0a9053023bc41dc0eb074034015a0a99b02d80ec03e01d80e006e02688013c09a030016804401c008,0x13b913961357132812d21286123c11d81181111d10d410470ff00fcb0f670f1b0ee90e690e030db70d370cba0c7d0c580c190bcd0b8e0b690b440b1f0ae00aa10a7c0a1909f409b509830944092c08c80871083207dc0793071706a8061005ac0553050a04b3045c041003bb0371030202ab0254020a01b30174011e00c800640000) else (0x1e40bc04f02480f806e01f00c80465c06e02780f805e02a013007ef012804001e40ce03701800a7c41700a90530290111760b005782b414808cd6065d0e283000c2051ba009e04801840430007883041780a90500102e80278130090010f403601a00cf064826410fe20c105d82e014009f0204001820bc05c02bc1400408003c41820b80568280081fa0e106082e01600a00207203301900c505c02801320880426c03241520a004c82532f87142fc08003f813c07c03be283ac1b60bc05d82c815409aeb06d82f817608b01d6e02ec16e0a90500274132084de06782f81760a004f82641095541800ae02000baaa830013004000c56824411a086cf04f823c1090007f83901a80cf05f02df3c12208f04257e2aa804b3c15e08f04245021810997c38a005d8050026412c088bc050027412808f045e5f0e281840a204fd6217e072035010007f03c81900a804f01f6b10bc03581a808003f81e40d0054024de0100079032816008a038c105f02e015e0ad05001031a04001fe0ee06f02d813c09c04c024009e03e01dd802800e006002000c805002200e0044b80dc03e01780a805200e88014005e029010004401c00880030417c0bc05782a40812e033813c07c03001780a401d97c38a06a0335fa2e882b0150025d5e0e003501980c80609701b807c02f0150098023b60bc050027412808ce0067030013c07f02f8103801900c0057014408002e008df810007f03d01e409e03e01bdd204f0270130090010de010007903b019408a038cbe1c502d015b581974aa81c5088013c0600290100046c415007002000b8050010cbc0b1054824008002e0085b01d80bc04f01f00dc04c02000f80580235541f80c003e0103e81e40c205e027813405a0208003f81e40e806e034017807c037fd07883b81d00d00586b103c81a80d2049,0x14e11472140e13aa1361131812cc128d123611f711a1114b10f4109d10470fd70f8e0f280ec40e7b0e180db50d760d370d080cd90c820c530c2e0bff0bdd0bb80b7c0b330af40a6709e70990093a0893081707c0075c070506a1066f063005e4058d054404ee048b042703db0384035202d2027c02230199015a00f80088003f0000)) else (if page < 19 then (0x5e026c0b604001e40e805701f00dc04dd58e0617c07202000fa066032016c09b7809b02d810007d03c819c07c03701963405b02b015006801d80e006002f0076b106a01f40f206102a013c09a02d0106e02800f807602f016808003a0110076342aa02d813208904200bc04e0048003f81e409e037017808003e019ba40c105c02c014209f0200054021fc0fa07903b01b80d003e01d80e2f017007c03b010007c03a00e0064001840bc04f02480c005e019008d54088014009202f0148080022004aa8110042014009202f01680800232808c00c0052026010006402c011fe07d03c81b80bc04d01f00eec208003c81600920300148023e81e40c205e028013405a019f807802000f807402600e0066b108003fc1dc0e406f02ec16fbc0db066827c13a0990470212000f204901800a404802000cde010007d03c8124052019be05b82c815209904380daf008003c81d80e806100cc700fa06101000740340148e01840aa03c0100074035c507f83ac17c0bb05902b6000ff07e83901a80cf05f4700fa06101680740340119601f409a0300168090023c509d01f40d603b01b80be2006102680c003a0110074b80fe04f01b80bc052011d5e0e003c81680b2019ec05d82c015e0ad0526d833414009d04c822ffc1fa0f1074033c19b7c04001f40d605b026c600ae04900f8064023fc0c005700fc06e01fbe01f40f206102680b65006801780a40220078c018409202900e8067f41d60b005782b4149e20cd05d82c015a086c004f0260120061010de00fa079030815c06f5541e00c003801035783800e60608003841bc0d80680277ab1c0caa817e08f039010808003f81900ae04f01f008003e004eac7032aa04b80dc06401f00bc0520110027030bf039010007f03e81980c805e02780fbab1c0c2fc08003f81f40c805e02780f80771e02f00dc04001f00d003bd817c0b7053027c10e0369701fc09e03e01800bc05400e9401e40920300148090023fe0d606782f816c09f04d023810d8d015c0a804800c71a02b8150031008df805602a01200318003081780b8050010007403400c,0x17f7177916f9167b15fb157b14ff148c141c13a9133a12cb125b11e81175110410a2103e0fdc0f7b0f150eb20e4f0df80da20d4b0cf40c9d0c460bef0b980b410aea0a930a3c09f009a7095e091508cb0881083807ee07a4075a071106c8067f063505f605c4057a04ac041f0392030502ae025801f4019d012d00ee00af00700000) else (0x7083581760a004e8233c419a0bb05b82bc15be20e405f02bc15208e0425d02d8167c507883841b80d806a0340141dc0e405f02bc1520a70470213901bc0d0067832818c0af04270837c1a80cfea07202dc1520a7f1072033c19a0bb05682a7c41de0e4067f570397f837c1a80cfdf06a033c13fb40d606a7503981c95fcaaa1c4080038413004000e00638018009e04c0240043c406002b815a04001700a00213a03e816c07c03b015007e5c03e01800bc04601f008fe83841820be05c027c0811e02d813c07c03b010007c0237c04001f40f407902680f35884780a804f01d80dc04001f00770303e81ec0cc06401df1025c0ff07e83bc19e0c00380103a01600a904b821ffc1f20c105f02f0160040fc078030015c07c02000c4053bc0cf05f02dc13e09a04502130015c09c04801c408003100e7101800ae03c010005c010cb80dc0460100038018ba009e04c00dc02fc08cba1c502d015b880c00408184080023e1064826412c091aaa1c506a83000811e02d813c06e02000f802f880f0070830013e07002000572f030013c09804800872f15fc1420400110070031ec0da066032008802400a00300139019e0be05b82c015e084c005702701300400170056c00cf04001bc0c20580278083f81800b605702b008003f0167e03201800ac024010007bd80b005682a8119da8e826afcba1c507001a80cc060aa811e02f00ec06e02000f80380096a0aaa0900090042aa033413a08d02800ec06002d012004401c00800274008f01c80bc05401f00dc04001f00e80380090007d03a01ac0a0030016808002200e0066b12aa047810805402780f806e02000f8012740ee07603ac1940ba01f00f007603700d63405b02b015004902280f8076030017803aaa0440108050027811406002d010006402355029c06e02b814009e04900f806c02e004fa07a03c81840bc0500268114078020d6065d0e281fc0fa079037013c076037,0x160b15c2157915231501149d143a13d713a8136c131612e712cf12a01271124f122d11ba1171110d10b6105f10090fa50f4e0edb0e8f0e1e0de20d8c0d290cc60c630c0c0bc00b810b420af80abc0a7d0a2609c20976091d08ae08580802079e073b06e506a90684063805c5058604df044503bb032e02a30216018900fc00800000)))) else (if page < 23 then (if page < 21 then (0xf107703a81d00e406803301600acc680b604f01fc07ffa0f106082f81700b00207141aa085cba0cc06403140aa045e2837c1ac0d405f02f01760b2d6207f037819009fc80d406783341960be05b821006d780b005701f008003e0190070023601900b7054028013209404802132f030016c07f01f807f58197438a07203501980b40569601b007603001780b40197e015008003c812406002000cfc03dc1b20d40640262f81780bb05902b413a08b01d65d0e283800a204f008f140de0510206af08f03800a804f01f00ec04001f00e803aaa011402e00a004dd02aa801f8a0fa05f02f01760b204d660314158090046822a20045018008002200e002f6a37684041820bc05b82c00fc0780380100023550047fc0d506002780c205f0206e02ec14009d04c82338a0f607382f81700b7059021ec008003081700b005000fe5d0e28330190065d6207f02f815009f1802a811407002000c805b141780ba05802b815a0858003fc1f80f807703b41c80de06d8330159f00f7074836416df00e006a03201700a004c8250111ec0be05d82e012c09001b00431c16c0a8053e582e81580abe2030015c0400170070030010be81f40d606102d80f807601fd625d02aaeb1070836419205602a4001fc0f207402b813c07c02000f806401ddac1fc0f805b02000dc05e01f00e006e03200b65d0e282140cbe80e406a03301900c505e02e0165ac426c0b602d016408a03e01c00dc06555009e01f0078013589748aaa0900087140a2040007dd204f0270120061010f703501a00cf05f028013e084e406782f81600af0568212000fc07083781b40d406803301930007883b01c80d005782b7c41c80bb05b82b4153dc0e405f02dc1600af04702130017c0b7050027c133a80cf05f02dc14009f04272033c17c0bb05802bc109c80cf05f02bc1540a60427083741ac09d,0x153414c41485142f140c13c0135c131d12ad123e11ce1182111c10c5105f10160fb30f670f370eaa0e6b0e460def0da60d4f0cb50c9d0c470bfe0b9a0b430b040ac50a6e0a18098d095108e1087e084f082007bc0758073306e7065d05c30591052104a10462042303f303a7034402ee027d022601dd017a013100db0085002f0000) else (if page < 22 then (0x1e20d0067831416e0af054828013a099d6065d0e2838419e0b7057828013a0998003fc1e20e406a033c18a0af0568213c41920b605782a414009e04e8267c41c80cf06682bc15a0a004f0274128084e106482a414009904a70833415a09d04ced03501920a004c821f7019a0ad0500274129e20e106482c01520a004ceb032e87142000e106f033c1400998003841bc0cf0668280133b40c9050026412c087e284001fa0f4078835414009d04a02401090007f03e81e40b004f01f00ec06fe20e106f035418a0a0f1072035019e0c50548280122084a9050027c132094043cb00f606b01e00c005a024e0617c07e02000f207203601980c803bdda0f807803000ee0700350190080037e106d02dc14009904b0253701a007c03001780a404c00e00471415a091010e082f016e0b0050027c08174013c09c0308086e80278138098010dd004f02600c20219d02e80da06b01f00f0076032cba1c5066032000bfe0f107603a01a00cd05865e0e2030008002e0160042000fa07403580ec06002d014eb032e955038a11002780c004001b00b80472f071018004000e006002155026c0e806c034019e0c905b02100ec03e01b80240095543880c002000700300120087101fc0fc07c03000f004001076a0e2030015c09002000c6fc02a0130090004f083681b20c9ed45550600103f81f80c004802140800200087141fe0e106a8280080010a0030014809804001900a804401d740aaa13a05d01e807c03c01dc001e20ee07603401800ae0560243a01c20d00648318152099d004f02480e0060029012008002200eba011e04f02600ae04f01f008804000ef1075039016e0b00548293579740aaa0e00307883b81ce0d006602c01580a9ff07883b81c20d406803141600a904275639685f01e20ed05682000fa07901dc001c20d40678324140099cbc1c406002b008002b0140042e8044013c09c048013c09a0300106b12e9155413801cc705b026012fd40cc065826f5019e0cb05702a014e09f04b82135019e0c704f8274136084be05c02dc1640ae054025811e036,0x17ad173016b0163215c2153814ef14b3146a142113cb1358130112b8122d11bd1174110410bb10640fe40f640f0e0e9f0e6f0e190dda0d9b0d5c0cf80cb90c630c0a0ba70b1a0ac10a0d09a7094308ea08ab087c084a07e70790072106bb064a05f4057804f804a2046304000383030302ac024601d301940165013600c600700000) else (0x7030bf039010007f03e81bc0c805e02780fbfc19e0b704f8268132084e283541700a805002641210007883501a00cf06282bc152084ed665d0e283f80fa04f01f00f0076037010007c03a00eb002000fa06102c014004001dd625d22aa8260031ac0cba1c506782f81600af056c001e20e4067833415e0a9f1067831416e0af054827fb585e01e20ee067833415a0a904001f40b0038aa813a078839019e0cd05d02b415208401f00f007603700e8012aa04400a004f02280c005202000e804758197438a10007f83f419e0bed5e65d0e285f81c80e004001fc0f2064030015009e03e01dc001fe0e406f035016e0afba0555005fc03ac1d20c80546d03501920b704c8250111f00e006a032016e0a004c8250111fe0f107203841a80cf05d82df2e8330190061028813f8a0ff07582ec16e0aa04d6b12e8047813c098042015c09e03e01000135785f81c80e004001fc0fa064030015009e03ef807483901900c70547883b41a80c806282b4109ac4cba554066032010808003c81840bc05402780f806e02000f8013f81f00f107703a01c00d4068033c18a0c005802135885801f008003e81840bc0500106af2e803800c005602a007c0360060026b132e85801980c804001e40c205e02a013c04001fd626af0be05e023c0e006a02000fa07902a013c07c03c01c008003e00ed6217c07002000fa07902b015007801bff078838419e0c50548244109da8e2e6af31a04b815c0ac054013c07c004ed46af32e98d8ba01c508f03f815c09e04c015009e03e0100012000ff07c03c41d60e4070834019e0cd0644001f00e106f03581a80d006683201310007b03b81bc0c005f82d815c09ed5e17e07002000fe07903201800bc04f01f00df2e955038a13607f02d80f203e01d80e006e01d00d801358197438a16004001e40c205e027813004197438a0fe03c81dc0b4037f1070833c18a0a904c8246aa04780bc04f01f00dc04001f00500132e87141fc05f027807f2e974038a11e04e021409e03e010007ffc1e20e4070833c18a0b00568212e815540e7b68d5e0ff07d03901a80cf05f02dc0ac054eac7032aa04b80dc06401f00c005e02900f8013ab1c0caa812e037019007c03001780b403e004d625d008f027813005402780f80760200077f835019e0bb050027c1097c0bb05902bc13a08b01d6af070017c0a804f00feaf08f03800a804f01f00ec05e02000f80772e974038a11e04e017807c02000f806401d974aa81c509703800dc06403000f806002f016803b2e87141c005f027807f2e955038a11e042813c07c02000f807400997438a0f1068833c0c1e20e106782b4132091,0x1e071d7a1d241ccd1c5c1ba81b441b051a9f1a4819f21958188a180a17a416e3168c1667162b15d51565150214b6145f13d2133812ef129911be111a10a710270f800e980e180db50d280c5a0bcf0b510ae00a460992090508ac085607d6078a070a069a067505e8054e04b4042703d1037b032f02a20215016e0122009500490000))) else (if page < 25 then (if page < 24 then (0x32f87142000fd078833c1610007902480c005202000cff835c17c0b7059026406de20cf05b82bc15a09fff07e83c419e0b704ffe83841820be04c8102100fe07d03d81e40ef2c01d80b4052011005df00fa07a03c818403babc1c007d02e815803bae0c905b8280132094aaa0c00480100021f80c0056027007b9c0cc0270130081c58d6065d0e2c700c204d00e8068023ac438a17c0bc03c41c20d406802800fe07d03c81a00c805401e00e32e955038a110042813c0600290100047c419e0c505d82dc15e0a9e283901bc0d4068033c1760b70578274109ac0cba1c507883901c20cf05d82bc15209dc505b82c015e0a9042ff83c41c80e106783141760afe283901bc0d4068033c17c0bb05b82bc13a08401d00dbc41c80e106783141800ba05b02bc15209e0427141e20e406f035019e0b005682a413e09d04265d2bf071423c06102780f8076037010007c0237e81e20e406782f815e08401600a2aa04400a004d01800a40400110077e83c41600ad0520233c419e0c505d82bc15209f022fb03781ae0cf06482dc1332c03e813406002d0150046aa04b823c0cf028813c07c030017808003e004ff07883901c20d4067831414009d04265d078834419e04c0246a033c17c09f04e8264109974ba01c508f038013c04f01f008804000e0068026fc03e01e20e006a03401920c604c025c0a0038018008002801100744009a03001780a4040019008803b0017c0b704f8274133e20ec072035019e0c906282b41520848003f41e20cd050027411955023c05e02280f804001f0070034013c08d6065d0e28580100079030813c04155023c05e01d80dc04001f00880123c05702780f806e02000f80472e87141aa051027804758197438a17c0bc047023008003e81e407802000e8067fc1e20e4070833c18a0be05df02357847823807d02780f804001f00e806801d550220050027811406002000e804400d974aa81c5088021409e0300100074023ac4ba011e06a02780fe05401f008003a00e0026b10be03f01f008003d015808a03c00ed5408f01fc09e03e01b808003e01d0088013c41c80d406783141760ad054826410997438a0850260122000f107703501a00c505682a410997438a0d50260122e8155023803e01d80e004001f00e806402200ed6065d0e283c41dc0cf05f028013fac4cba5540e283901aa08404001fc0bc05402780f806e02000ff141f00e005c0280132085,0x1b961b3d1ae71a911a4819ff19b6196d192318d9188d1844180517c9178d175b1711163615b6156014d5144813ff139c12ea125311bb112110ae103b0ff20f8f0f390ee20e480dcb0d7f0d290c820ba70b360aed0a700a190999091908a6084207f6074206df064505c5054504ab042b039e032102e2027102320198012500570000) else (0x2e805840a004f02280c005a02000e80478185f810007f03701900bc03e01d80ded80f206e03380f806e03201800bc01d5502c2058028012405e02d0100064023ac425c06e032013c07c02f01680a403f7809b02d810007903a015c07c0370196b10bf035010007f03e81900a804f01f55402f00f807001f00c805002200a0024001e20e406a033c18a0ad05482135885f810007f03e81900a804f01f7141fe0d006783341760b704c823b58197438a0e1067832013a09904355409400dc0600290120044014004e106e835c1a00cf066032414009cd6065d0e2838419e0cc05b8274133fe0ee06f03401940c605f827c1097809402000f204902280f4060029d805002680f005a029010004401dac40fa079030815009e0490148083b51974afe1c404e813009004000c5d00f807602f016808003a01a008eb10bc03841b209904001fc0d0054e281f40dc06b01d80dc06002f0075540a401a00b004f0248044014004d005802800c005202000c804401de20ec07403901a80cf06282c01099741e20cf05f02bc15204c02478839016e0ad0548274132084a0030016808c04001d008803bfc1c80be05802bc15a0a90476f02b413e09d04d026411c084e1067832418a0b704e826408b00078838419e0c504e826409fac0cba0f106782dc13a099048e362fc83f81800ba057027807ffe0e7072036c1a80cf05d82df8a10007e83c41a80cf06482c2000c205e028013403a01a008f2035019e0c505802b4140091d6065d06d035019809f04e8266000ff07203781a80cf06382fa5c06e033813c07c02f0148047e81e40c205e02e015c0a0037da06a033c13e09d04c8218109c506a82f01580a004e8240109fe0f107203841a80b7057d200f20670278124032011d6065d078833c17c0af056df010007d03c81ac09a03be283fc1ae0bb05b827c1331803c812404001900a0047fc1c80b705802bc11c084e283f01f009f04e826410bc507f833c15e09f04e8267e817c0bc05d82c811603ae283f01f00bc05c02c810bc20ce060013808001e00c4e80fa05b01f00ec05401f9b02d80f205701d80dc03f1c02e013407601f00e8047c41dc0e7068033415a0a9ff07583901ae0cf05d82de5806b02680ec06002d008c780fe04f01d807c03a011,0x19ce194e18ce185117d1175116d3165315d3156214ef147e140b1398132812b5124511d4116510f2107f100f0f9c0f2b0eb80e490dd90d730d100cae0c4b0be80b850b210abb0a5509f2098e092b08c8086207fe079a073806d50671061b05c4056b051404bd0466041003b90362030c02b5025f020801b1015a010400ae00570000)) else (if page < 26 then (0x1ac4aa81c50a704401800ac05402100fe05e02800c0040011aa81c508803541800ac0540140040011e045540e284781dc0e406002c015e05e01b808003e011e284401fc0f106002c415e07e0100047f81e20c005882bc10007e03e81e40c803b01b80a72f955029c11006282100dc05e028013c08a030010004401c004eac7032fd1744aa81c509703c41c80d404f827410806e03200f805e0110070012fd174438a10007883501a008401880bc0237e04202000fe07d03c81b80bc03ecba1c50bf03f010808003f81e40dc06402f00fb1a07142000f106a034015c09004200c72f87141fa0c005882b814009f04e8264121d58e065fa2e8955025c0f105881b80c803e0178038009974ba01c507c0380100079030817809e030014808003a0110076b032e8714100079030817809e04c01800a40400110075801000790308178092020008d5408802dc14009d04c821c0a004d018004401d920b70500274132087d5e0fe027812407c03801800bc05202601000460df010007d03a016c07801be283901a80be04f82741320848c016008a038010006400bd00e046af0bf035010007f03c81900a804f01f70232e955038a17f03701780a004f01f008003e00eae053827812008f0457f836c17c0bb0590274075ac0cba5540e2844009e0300168080023c20d405d82dc13a099d6065d2aa071422004f01800800320110077f833c18a0bb050027c13bac423c05402780f807602000f806401dda8d5e5d008f027813005402780f80400110024001fe0e406a033c1760afd6065d0e284001fa0f10678330160084e284001f80fb07b03c41c80d006783001740b705882b81580900426b032e974038a11007003781a80a904f827411c08402780c005a020008803bf41e20e406a033c18a0bb05b827c10803a01b55408f017809e03b01b808003e004aa812c09404780bc04f02280f807803801800b4052024010007c009ac4cbc1c509703f41f20cc0640300148094032010007c030017804401c004f807883901c00d4068033c19a0c806002bc1520a004e8264109c0cc6c5d109702b8158072032013c07c037018004801c004fd07203781a80d0067832415e0ac0500274132090042756381955025c110037019008a03e01780b4040011007702357955023c05402780f804001f00c8038009c80e106f034019e0cc064831813a09904b02138a0ff07203501a00cf05d82dc15a09d047021358197438a0f1072033c16e0af056828013a099d625d004c02000c205e02d014006e02000f80538185f01c808003f81f40e8072033019009a03ceac7032aa04b80c804f01f00ec06002f00274131a03901800bb05b824008003101780472e833019007d03c818409e0450100074033fe0d405e02ec1700b7050027413203a01b65f0e282000f207403401840bc04901c00835019e0c705b028013e09d04c0238109e20d406603201780b805802b815a0a9d6217e07202000fe06402a013c07c037be04b010007d03c813408a03001680a75819741e20c805c02dc1600ad054821b811abc2f008003c81d00c205a02a00deaa047810806102780f807601f00c8012000e4070835019e0c504e826410804f,0x241d235c22dc222821aa210620381f361ea91e381d9e1d1e1c911bdd1b0f1a5b19f7195d1914187a1873181c17b8176116c7162015d71581150114b8142b13d5135512bb126411e4110b10160f7f0f0c0e310d3c0c710bb00aff0a4b09b1091a088207e8074e06b40627059a050d048303f6037902fc027c01fe017e00fe007e0000) else (0x76a3581abccba6340e284b82500fc078839019e0c005f02a012208404001f00f206102f013c08003f01780b4052020f107203801800a904001f00f202f0107883901c00c004001f00f203e017f141fe0fc060028013e07c01780b4053fa0f1072030010007c03c80bf8a0ff07e83c41c80c001f80bf5803f41e20e4070030010007c03c80bc04197cbf45d12aa071425c12c09402b0150079037013405e02900778839018009004001f00f202fcbe1c508003fc1fa0f807883901bc0d406002e815c0a804f8243ab1c0c25c0f106002c413c06e03200f805e01e00700138a0ff07e83c41c80d406002e816e0ae04e8240109ac41f0080030817809a030016808002200ed6065d2aa071422004f01780b4040011e284001fa0f106a8300059ac438a0d506603001740b604801e40c203e01e00ec06002f0157f83f41e20e4067831417609fe203c41c80c00406af0be83f80f204f01d80dc04001f00c805801dd58e060e404001f40f206901d80bc05a029d6216007c02000c205a027808003e0118003e81d00c204d01800b4048011d6208003e81d00c205602a014009e03b0106b104001f40f2076030814009e0380100067f81e20e40700300120080030f141fa0ee07203501a00bb05b827c109fc0f107203801800900400184023ac4cbc0e406002d810007f03201780a804f010007c022004cbe5fa2e895502fe0f106282c415e0a803c813c08a03b008803b8a0e406a03401760b70578274132084bf01c508803c41dc0bb05b82bc13009004201400400110076b032e97e038a0f105882bc100079030817809e03b010004401dfc0f1072038018009f04802000c2011d5e17e07e03e010007f032015009e03e01d80df8a10007e83c41c80af0568212fc87142fc0c005d02d810007f,0x145f12e8126b11fb117d111a10b610290f5b0ef80e2a0d760cd10c440bc40b6d0a9f0a3c09ff096508d8085807e8075b06ce066b05ed057d04bc03ee037002af01e1016400ca00660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1700 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10063 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000180000000000000000000200000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000004100000000001002001000008001400001000002001112000002400080018000a20100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10064 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10064 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10064 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10064 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10064 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10064 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10064 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10064 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10064 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10064 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10064 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10064 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10064 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10064 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10064 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10064 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10064 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10064 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10064 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10064 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10064 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10064 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10064 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10064 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10064 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10064 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 36, refAt (1664+i.val)<10064 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1700) : refAt i<10064 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10064, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1700) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10064, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1700
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22d8281808b613ca022d8153808b604b6022d8693808b6128e022d80f7808b60d4e022d869a8147203ab0cd900eac349403ab04ff00eac140c03ab02a700eac1aac03ab04f100eac13d403ab0d1700eac0f7c03ab02c100eac1c5c03ab037500eac0d7c03ab07ff00eac1fcc03ab07e900eac021c03ab084f00eac1c4c03ab089100eac05b403ab0b2f00eac2d8c03ab039d00eac32d4075900ff866c803fe010200ff8692803fe0a0600ff84f5803fe054e00ff807f80756092601d581218075603a601d58238807560b1e01d5822c807560aaa01d58294807560c7e01d584f0807561a2e01d5849380e2a01ff0cd9007fc020401ff029f007fc349401ff04ff007fc140c01ff00ff00eac1c5c03ab0d1700eac096c03ab094700eac07bc03ab06a700eac0adc03ab08d500eac0da403ab051d00eac219c03ab08c300eac2ffc03ab072f00eac1bec03ab027900eac070c03ab0d2f00eac24d4070d00ff866c803fe010200ff8692803fe0a0600ff84f5803fe09fe00ff8153803fe054a00ff8355803fe09e200ff827a803fe09ee00ff83ff803fe0ff600ff83f9803fe0fd200ff8279803fe0aaa00ff828e803fe0eee00ff8276803fe0d4e00ff852f803fe0d6600ff85bc803fe03a200ff85b6803fe178600ff812d803fe110600ff8354803fe0d3a00ff868b803fe07be00ff814a803fe048200ff809a803fe109e00ff85b1803fe077600ff837d803fe02da00ff80c0803fe0f3600ff8062816ea01030cd90040c3494010304ff0040c140c010302a70040c0a94010306ab0040c1fd4010309b30040c29e4010307dd0040c12f4010301fb0040c07f40103049d0040c1474010307770040c233c010307170040c2b14010305670040c2d54010304ed0040c341c010301ef0040c096c0103064d0040c2fdc010309fb0040c15c401030d2b0040c1a74010306a90040c1ac4010309030040c33f4010304070040c0194010300710040c1cec18cd0013866c8004e1a4a0013827f8004e0a06001381538004e0d56001382788004e09ea0013829a8004e0e060013813b8004e1a6e0013869f8004e09f60013836d8004e1336001382ae8004e09ee001383ff8004e0fba001385f18004e0ff6001383f98004e0fd2001382798004e0a3a001382768004e09d2001380098020613e2008180d88020601fe008180408075604da01d585688075615be01d5859c8075602f201d58668807560efa01d5812e80756177601d5857582b2a03630cd900d8c1aac036304fb00d8c1b6c0363055d00d8c1f740363050300d8c27ac036304f100d8c13d40363053500d8c1c0c0363027d00d8c06bc0363033500d8c027c036300a500d8c02ac036303b300d8c0e9403630b5703be406be19b201af8281806be03620b848040c3364010300130040c34fc010304fb0040c1b6c0103055d0040c13dc010304f30040c1474010304ed0040c13a4010306ab0040c3494010307e90040c1fcc010307fb0040c1f74010307ff0040c13c4010304f50040c266c01030d370040c09dc010304ff0040c140c010302a70040c1ae4010300ff0040c0cd4010301ad0040c0204035f01d500d7c2c04035f0b1f00d7c0fcc035f0b3700d7c05cc19a10081866c8020606ca0081820e802060d56008182788020609ea0081827d802060db6008182ae802060fd20081827f8020610320081827b8020609e60081828e802061112008183fd802060faa008185f18020604ee008181528020606fa0081859c80206010201af8203806be00f601af803e806be00fe01af80a0806be0c0e01af8652806be196201af8133806be05f201af862f806be136a099e80d6c3364035b04fb00d6c1b6c035b055d00d6c13dc035b04f300d6c1474035b04ed00d6c13a4035b06ab00d6c1fa4035b07f300d6c1fec035b07dd00d6c1ffc035b04f100d6c13d4035b099b00d6c13fc035b050300d6c0a9c035b06b900d6c2c9c035b0b3b00d6c0fcc035b0b3700d6c05cc19a100ff866c803fe002600ff8692803fe0d5600ff869f803fe09f600ff836d803fe0aba00ff83f9803fe0fba00ff869b803fe0a0600ff8153803fe036200ff856f803fe01fe01ad80ea830ca01ff0cd9007fc0d9401ff04fb007fc1b6c01ff055d007fc13dc01ff04f3007fc147401ff06ab007fc1fa401ff07fb007fc2f8c01ff07dd007fc1ffc01ff04f1007fc13d401ff099b007fc09dc01ff04ff007fc0df401ff0b39007fc350401ff0179007fc334407e50013866c8004e1a7e0013827d8004e0db6001382ae8004e09ee001382798004e0a3a001382768004e09d20013869b8004e1a4a001382818004e13d6001383558004e07ba001386a18004e04fa00138009803fe04da00ff85c2803fe066a00ff8566803fe159200ff8052803fe187a03a48009c336400270d430009c09f400270d370009c3494002705030009c1aac00270d3f0009c13ec002706db0009c1574002707f30009c232c002707dd0009c08b4002702a70009c13c4002704f50009c14d4002707030009c3514002703650009c351c0027037d0009c075400270c330009c004c01ff0335007fc027c01ff00a5007fc02ac01ff03b3007fc0e9401ff077d007fc11cc01ff0ca1007fc252401ff05cf007fc14b401ff09e1007fc121c01ff08d1007fc0924148d0013866c8004e083a001381ee8004e09f60013836d8004e0aba001383558004e09fe001385d38004e0212001382788004e09ea001383f48004e0d9a0013847a8004e0fba001384448004e0a06001384f28004e035a001380d78004e062e0013817c8004e12520013807a8004e0802001383848004e0bf20013837a8004e01fe001383948004e04ce00138009815260a920d498135824021a8f0cd906a3c34fc1a8f0d4506a3c0d941a8f03dd06a3c13ec1a8f06db06a3c15741a8f0d2506a3c1aac1a8f04ff06a3c2e9c1a8f011306a3c043c1a8f0d4306a3c09f41a8f04f106a3c13d41a8f07e906a3c1b341a8f04f706a3c13cc1a8f051d06a3c34dc1a8f050306a3c1fcc1a8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xff0123c0754048f09e50123c09b4048f029f0123c27ac048f04ff0123c0a9c048f02a50123c1aac048f04f10123c13d4048f05350123c345c048f03df0123c2c0c048f07170123c146c048f091d0123c0e2c048f07ff0123c1fcc048f07e90123c1b6c048f09e90123c0634048f0b790123c0744048f0b6d0123c2f0c048f07130123c14c4048f0247020bc2d1c082f039d020bc0eb4082f0529020bc0a54082f0241020bc106c082f0409020bc31f4082f0a25020bc2784082f0885020bc153c082f017d020bc099c082f0211020bc105c0927059b0249c09ac131501d5866c8075604da01d5869280756054e01d58355807560fea01d5853c807560fba01d5825e80756094201d5828e807560eee01d5838b8075609da01d586838075600a601d582748075604b601d585728211a01ff0cd9007fc0a7c01ff0d25007fc13fc01ff0503007fc1aac01ff04f1007fc13d401ff0535007fc020401ff00ff00eac08b403ab0d1700eac0f7c03ab01d50249c2c0c092702c10249c1c5c0927051b0249c24740927038b0249c0d7c092702430249c297c092704f70249c1ffc092707fb0249c1fa4092709e90249c308409270bf90249c150c0927041d0249c13cc0927084f0249c1c4c092705310249c078c0927039d0249c0a540927069d0249c1bec092701350249c102409270c7d0249c22140927016d0249c05ec0927017d0249c105c092708910249c1a4c0927000b0249c151c09270865030b408b619b2) (ReplayFast.packedGroup 0 0x123c3364048f0d250123c140c048f))))
def a0 : List (Nat × Nat) := [(9,0x3c41c80c004001f00f202f), (64,0x3f41e20e4070035418009f048020005c020), (127,0x7e83c41c80e0060027c12008003c80f805c020), (214,0x38a0fc07883841800ae054827812208003e01e407c020), (215,0x6b032e87141e20ee07082f813e091), (216,0x38a0fc07883901c20c004881f007e02f), (234,0x1fa0f107203801aa0c004f8240100021), (278,0xe283fc1fa0f807883901a80c0054027c12002e), (291,0xfe07e83c41c80e006002a413e09004001e407c02e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d0210c00740843041d0210c101c08430d2f0210c1f5c0843011f054f401ce19b20073827f801ce10ce00738397801ce053e00738153801ce054a0073835c801ce09de00738275801ce00e60421850d8108614560421800e8108609d204218290810860a4a0421869781086139e042183eb81086021a0ce08039c336400e704ff0039c219c00e7072f0039c230c00e7029f0039c0a9c00e702a50039c10ec00e704bd0039c0ad400e7057d0039c108400e7098d0039c01cc0a53010d0294c1fbc0a53082503eb412f6092604bd8023812f6020e04bd84e98347a092707b50249c1bcc0fad043b866c810ee09fe043b8461810ee143a043b8433810ee0e5e043b814f810ee054e043b8152810ee0d72043b8277810ee0566043b8351810ee06aa043b8697810ee174a043b83eb810ee021a0ce081fdc336407f704ff01fdc219c07f7072f01fdc22f407f708c301fdc0a7c07f702a701fdc0a9407f706b901fdc13bc07f704eb01fdc1dd407f7084901fdc0c7407f7084301fdc0c7c07f708a501fdc1bec07f707b101fdc34bc07f7006501fdc242c0fad024d866c809360e2e024d83928093609fe024d8355809360a3a024d83bb809360d3a024d8276809360d52024d852f8093609d2024d8358809360d66024d8515809361092024d8420809360f62024d827380936008e0bca80e6c3364039b006d00e6c03fc039b015700e6c0714039b026500e6c1c5c039b0d2500e6c140c039b025b00e6c251c039b09e700e6c0a7c039b09eb00e6c13fc039b02a700e6c1ae4039b06ab00e6c1a9c039b02b700e6c148c039b035300e6c0c84039b051d00e6c13a4039b041d00e6c2c1c039b001d00e6c1fe4039b0bff00e6c1554039b027900e6c1714039b01cd0126c192c049b0ce50126c0a54049b03030126c093407f70d3102f14093619b2024d8692809360d4e024d828e809361186024d8433809360ff2024d81908093611aa024d82ae809360db6024d812d809360a06024d84f58093609fe024d84ac80936049a03fb81c080fee166203fb83f180fee131a03fb814e80fee027e061a8132c336404cb0d250132c140c04cb09e70132c096c04cb09eb0132c13fc04cb02a70132c1aac04cb04f70132c1fec04cb07f30132c1fa404cb04f30132c147404cb07770132c13b404cb06a70132c297c04cb04e90132c1ac404cb0cbd0132c2d8404cb0afb0132c212404cb069d0132c1aa404cb06b30132c2c1c04cb001d0132c072c04cb0d090132c213c04cb0cb30132c011c0f6101cb866c8072e0fe601cb82818072e0bfa0cba80e2c3364038b015700e2c01b4038b0d2500e2c13fc038b050300e2c1aac038b04f100e2c13d4038b0d1700e2c0f7c038b02c100e2c1c5c038b038b00e2c0d7c038b032d00e2c297c038b04f700e2c1ffc038b07fb00e2c1fcc038b07e900e2c0074038b04f300e2c213c038b051d00e2c13b4038b024700e2c2244038b027900e2c002c038b090300e2c2dc4038b061700e2c090c038b026500e2c2674038b01cb00e2c071407f703ad01fdc141c07f70b6301fdc00dc07f7017303234091e0a6a0247828d8091e123a024784f48091e0a62024780828091e008e024780b68091e0c8e0247848c8091e0c160247821d81ba202af0cd900abc03fc02af006d00abc0a7c02af0d2500abc13fc02af050300abc0a9c02af02a500abc1aac02af01570123c096c048f09e70123c0754048f07170123c091c07f701d101fdc32f407f70b6f01fdc2d8407f70c3701fdc2ffc07f7069d01fdc2b1407f70a7701fdc147407f7072f01fdc13b407f706a901fdc13a407f70a2b01fdc212407f70a1d01fdc273c07f7010d05a04091e19b2024786928091e04b6024780ea8091e0e2e0247827f8091e0a06024781538091e0d56024783538091e056e024781908091e0a3a024785838091e003a024783fc8091e17fe024786378091e04f2024780e18091e06d2024786978091e126a038680eac336403ab050300eac0a9c03ab06ab00eac13dc03ab07f300eac13cc03ab055500eac147403ab0b7903534055e19b20157807f8055e00da0157814f8055e1a4a015782818055e13d60157827f8055e054e015783558055e09e20157827a8055e0a6a0157868b8055e07be015785818055e05820157838b8055e0a360157848e8055e0716015781968055e020a0157852f8055e09ee015783ff8055e0ff6015783f98055e0fd2015784f48055e03a2015782798055e109e015782988055e168e0157828e8055e052a0157811f8055e0482015782768055e0f96015781dd8055e09d2015780988055e017a015783068055e02e6015780bf8055e0d02015783238055e0db2015781fd8055e130a0b42807fc336401ff006d007fc349401ff04ff007fc140c01ff02a7007fc0a9401ff06ab007fc0a1401ff07f5007fc26cc01ff0a79007fc1f7401ff01fb007fc07f401ff051d007fc1ddc01ff0717007fc159c01ff0b55007fc2b1401ff04ed007fc345c01ff058b007fc231c01ff04e9007fc096c01ff08f3007fc212401ff0d03007fc2d2401ff0b41007fc1aa401ff0107007fc07ac01ff09fb067e401b619b2006d814f801b61a4a006d8281801b613d6006d827f801b60d56006d8278801b609ea006d829a801b601fe006d8136801b603aa006d84f2801b6082e006d868b801b607be006d8123801b60e2e006d828d801b6123a006d81c5801b606be006d827b801b60ffe006d83fd801b60fd2006d85c2801b60db6006d84f4801b6031a006d820e801b609e6006d8427801b60e26006d80f4801b603c6006d8298801b60d3a006d81ce801b616c6006d809a801b60812006d80bd801b602fa006d8512801b61006006d8349801b604ce006d802e801b60a8e006d82cd801b61332006d80368055e04d6015780ab815ba082f0cd9020bc09b4082f0503020bc1ae4082f025b020bc251c082f01ef020bc1a9c082f02b7020bc148c082f038b020bc1474082f0053020bc0154082f04e9020bc2ffc082f0303020bc33a41095) (ReplayFast.packedGroup 3 0xf80bb8003e0302000f847d8003e18ce000f84858003e1332000f80078048e00d2012383848048e024605ae80abc336402af06ab00abc1c5c02af07f300abc140c02af0b0300abc0a9c02af0aff00abc2be402af0cad02a7401ce19b20073807f801ce00da00738692801ce0a0600738153801ce02ae007380e2801ce04b6007384f3801ce04ca007380e6801ce197a007385b0801ce00e603fb83fc80fee08b203fb822e80fee049a03fb80e782f1200e70cd90039c096c00e70d250039c140c00e709e70039c2d8400e70cbd0039c1c5c00e7029f0039c13fc00e702a70039c0a9400e70afb0039c093400e708670039c2ffc00e7072f0039c09e400e703fb0039c01cc084302b90210c0d5c0843))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ab0007c1fa4001f084f0007c1fcc001f07ff0007c0b04001f04ff0007c13c4001f04f50007c0dd4001f09030007c101c001f000f0091c0e7402470d0d0091c0eb402470b630091c05b4024701750091c05dc0247090b0091c2fc4024707090091c1c541001000f82038003e0e2e000f83fd8003e0ffe000f82788003e09ea000f85978003e02ea) (ReplayFast.packedGroup 0 0x7c3364001f035f0007c1c5c001f04f70007c13cc001f051d0007c13b4001f))))
def a1 : List (Nat × Nat) := [(7,0x7141c80e006a03401800af05602a013a09904802000fe079030017807c00e), (54,0x3f41e20e4070030013e09004001e407c02e), (57,0x3f41e20e4070030012008003c80f805c020), (127,0x3f41e20e4070035418009004001e407c02e), (171,0x38a0f807883901c00d406002bc1520a004f0274132060), (229,0x358197438a10007e83c41dc0b0), (234,0x6b00e284001e20e406a030015202e), (291,0x6af2aa04441c80e004202000fe064030015009e03e010007c022004), (294,0x6b132f07141c00c005d02d81580a804f024007c020), (523,0xe283fc1fa0f107203801a80c004f824005c021), (585,0x32f95502200c50278114060029010007c022004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cf866c80b3a06c30cd901b040db619b2036c81abc336406ad02eb866c80baa05a30cd9016840d7e19b2035e81cbc3364072d0383866c80e0a064b0cd9019240eb619b203ac81cec33640739034f866c80d3a069b0cd901a640d2e19b2034a81a4c336406910347866c80d1a068b0cd901a240d0e19b203428210c33640c2903fb866c8184a07e70cd9030840fc619b2060e81ebc336407ad0359866c80d6207df0cd9034840f6619b203d881f6c3364098101f5866c807d203e70cd900f940b7e19b202de817ec336405f902e1866c80b82063b0cd9018e40b3619b202cc8183c3364060d03e5866c80f9207530cd901d440e6619b2039881c2c336407090327866c80c9a07bb0cd901ee40fae19b203f281efc336407bd03e3866c80f8a07d30cd901f740f6e19b203da8171c336405c5037f866c80dfa06fb0cd901be40dee19b2037a81bcc336406f10377866c80dda06eb0cd901ba40dce19b2037281b8c336406e1036f866c80dba06cf0cd901b340d9619b2036481f3c336407d903e1866c80faa07ab0cd901f440e8619b203a081c7c3364071d0331866c80cc205f70cd9017d40be619b202f8817bc336405ed02f5866c80bd205e70cd9017940bc619b202f08177c336405dd02ed866c80bb207870cd901e140f0619b203c081dfc3364077d03bd866c80ef207770cd901dd40f2e19b203ca8180c336406010389866c80e2206570cd9019540f4e19b203d481e8c336407a503cf866c80f42079b0cd901e740ee619b203b8818cc336406310317866c80c5a062b0cd9018a40c4e19b203128188c33640621030f866c80c3a061b0cd9018640c2e19b2030a8184c3364061102dd866c80b7205b70cd9016d40b6619b202d8816bc336405ad03c9866c80f32078f0cd901e440f1619b203c681dbc3364078903b5866c82f9207670cd901f040eae19b203aa81cdc336407350387866c80e1a06530cd9019440ec619b203b481d3c3364074d0395866c80e52066f0cd9019b40ebe19b203ae81cfc3364073d038d866c80e32065f0cd9019740e9619b203b081d1c336407450391866c80e4206670cd9019940e4e19b203b281c5c336407490369866c80e4a066b0cd9019a40cb619b2032c81b1c33640be5035d866c80f9a06b70cd901f840d4e19b2035a81a8c336406b902ff866c80bfa067b0cd901b140ce619b203388156c3364055902bf866c80afa05730cd9015c40ade19b202b68157c3364055d02bd866c80af205770cd9015d40b0619b202c08161c3364058502c7866c80b1a05930cd9016440ace19b202b28165c3364059502a9866c80aa205570cd9015540b1619b202c48158c33640561033b866c80eda056b0cd9015a40c8619b205f08172c336405c9031f866c80c7a06070cd901a840b9e19b2033a8169c336407150265866c80c8204870cd902f74086e19b203688106c3364060501f7866c80d4a03e30cd901734073619b2033c80bac336405a50123866c807c201ff0cd900fb401a619b200698203801a60d5600698278801a609ea0069829a801a60a3600698692801a60e2e006983ff801a609fe0069848e801a613d200698298801a60fd200698389801a6109e006983f9801a60ff6006983ee801a614be00698281801a616060069813e801a613d6006985c2801a604da006983d8801a602da00698032801a600e20069809e801a6121600698384801a600320069807f801a6075a0069868a801a6073a0069809a801a611f600698633801a60c56006984cc801a600d201238221816ba01ff0093007fc300c01ff062b007fc04c41331006d866c801b60026006d8692801b60a06006d84f5801b609fe006d8355801b609e2006d827a801b600da00ff8164803fe09f600ff8444803fe072600ff81ee803fe0db600ff868b803fe0aba00ff827b803fe0ff600ff83f9803fe0fd200ff8279803fe0df600ff8463803fe0d9a00ff828e803fe09da00ff8274803fe00e600ff819a803fe11e600ff85d3803fe021a00ff8083803fe0f2e00ff8302803fe157a00ff813c803fe183200ff867d80e9200e70cd90039c13ec00e706db0039c157400e704f70039c13cc00e7051d0039c13b400e700130039c0e4c00e70d250039c140c00e706ab0039c1fcc00e708c70039c222400e702c90039c27ac00e704ff0039c07bc00e70b850039c27ec00e70c210039c09b400e7037d0039c240c00e70ba70039c041c1991006d866c801b6053e006d8692801b60a06006d8153801b60d72006d8277801b609d6006d8036801ce01fe007380398048e04da012384ee8048e02460175812d805d613ce017580ba80736038a01cd838b8073611e601cd850b8073609d201cd8276807360a4601cd828e807360ff201cd82aa8073615f601cd865480736092a01cd849a80736175601cd85a680736043609f280e2c3364038b050300e2c279c038b025b00e2c2774038b026d00e2c27ac038b04ff00e2c0a9c038b06ab00e2c13c4038b04f500e2c13dc038b07fb00e2c1fcc038b01cb00e2c13cc038b055500e2c09e4038b051d00e2c1ddc038b04ed00e2c1a9c038b0a5f00e2c13a4038b06b100e2c32f4038b0afb00e2c23cc038b084900e2c2a64038b03ad00e2c0dd4038b004d00e2c0074038b040700e2c0c3c038b0ca900e2c153c038b03bb00e2c2eac038b000904c9405d619b2017584ee805d604da01758281805d6054e0175835c805d60912017580ea805d617020175838b805d60aaa017585bc805d611e601758291813a202470cd90091c01b4024700730091c27740247026d0091c03fc0247029f0091c3494024705030091c27ac024704ff0091c0a9c024706ab0091c345c024703df0091c2c0c024702c10091c1c5c0247038b0091c0cb4024701050091c1fcc0247004d0091c0074024708c70091c0c3c0247046f0091c055c0247000f0091c090c024701cf0091c150c02470c210091c327c02470af70091c17840247054f0091c24e4024707010091c13840247020d0091c11ec024708c50091c118c0b79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcd902b3415b619b2056c82a7c33640a9d054d866c815320be30cd903a9417be19b207b88299c33640a650503866c8140a0b9f0cd9035c4147619b2051c82e2c33640d550501866c814020b7b0cd9034f416be19b2069c826dc336409b504d3866c8134a0ae30cd903334134619b204d082a4c33640c790543866c818ea0a5b0cd90332414a619b206628264c3364099104c7866c8131a09970cd90265413fe19b206488261c3364098504cf866c8133a099b0cd9031b4130619b204cc81a0c3364068102d5866c80b5206370cd9018d412f619b20634823dc33640c65043b866c818c206ab0cd901aa40c1619b2030481b5c336406d502e9866c80ba207030cd901c040c8e19b20322819fc3364067d) (ReplayFast.packedGroup 2 0xc630cd903b74185619b2076c8309c336410890611866c8210a0c1f0cd904694183619b207a28305c33640f3d05fd866c81d0a0bf30cd9039f4160619b2058082f9c33640f0d0579866c815e20ad70cd902b54155e19b2055682b4c33640ad10577866c815da0acf))))
def a2 : List (Nat × Nat) := [(52,0x3f41e20e4070030013e08003f81e40c003f01800b4052011), (54,0xf1072038018009004001f00f203e), (57,0x3fc1f80f1072030013e09004001f00f2061), (127,0x1820be05e02e01600a0), (145,0x2000c105e02e01600a0), (186,0x6002b805c013), (226,0xd601c507f83f41e20e407003501800a804f024005c021), (230,0x6002b805c023), (248,0xc0057026005c018), (249,0x2000c105f02f01700a0), (250,0x2000c105f02f01700b0), (251,0xc005702a005c028), (262,0xc0057027005c01c), (269,0xc005702b005c02c), (289,0x26007001880b8058028), (306,0xc0057027805c01e), (340,0x600240026010), (341,0xc004c0240030010), (342,0xc004e0240038010), (343,0xc004f024003c010), (344,0x600240046010), (345,0xc00540240050010), (346,0xc00560240058010), (347,0xc0057024005c010), (348,0xc005d0240074010), (349,0xc80600240090010), (350,0xcc0600240098010), (351,0xce060024009c010), (352,0xe006002400c0010), (353,0xf006002400e0010), (354,0x6002400e6010), (355,0xf806002400f0010), (356,0xfc06002400f8010), (357,0xfe06002400fc010), (358,0x60027803c013), (359,0x6002a0050013), (360,0x6002b0058013), (361,0xe006002b80c002e), (362,0x6002d806c013), (363,0x7003000c0013), (364,0x7803000e0013), (365,0x7c03000f0013), (366,0x7f03000fc013), (367,0xc004e0260038018), (368,0xc004f026003c018), (369,0xc00540260050018), (370,0xc00560260058018), (371,0x6002b0058023), (372,0xc005b026006c018), (373,0xc005d0260074018), (374,0xc80600260090018), (375,0xcc0600260098018), (376,0xce060026009c018), (377,0xe006002600c0018), (378,0xf006002600e0018), (379,0xf806002600f0018), (380,0xfc06002600f8018), (381,0xfe06002600fc018), (382,0xc004f027003c01c), (383,0xc0054027005001c), (384,0xc0056027005801c), (385,0xc005602a0058028), (386,0xc005b027006c01c), (387,0xc005d027007401c), (388,0xc8060027009001c), (389,0xcc060027009801c), (390,0xce060027009c01c), (391,0xe006002700c001c), (392,0xf006002700e001c), (393,0x6002700e601c), (394,0xf806002700f001c), (395,0xfc06002700f801c), (396,0xfe06002700fc01c), (397,0x60027804601e), (398,0xc0054027805001e), (399,0xc0056027805801e), (400,0x26003101700b0050010), (401,0xc005b027806c01e), (402,0xc005d027807401e), (403,0xc8060027809001e), (404,0xcc060027809801e), (405,0xce060027809c01e), (406,0xe006002780c001e), (407,0xf006002780e001e), (408,0x6002780e601e), (409,0xf806002780f001e), (410,0xfc06002780f801e), (411,0xfe06002780fc01e), (412,0x6002a0050023), (413,0xcc0640300098048), (414,0xf806002a00f0028), (415,0x6002d806c023), (416,0x6002e8074023), (417,0x640300090023), (418,0x660300098023), (419,0x7003000c0023), (420,0x7803000e0023), (421,0x7c03000f0023), (422,0x7e03000f8023), (423,0x7f03000fc023), (424,0xce06002a009c028), (425,0xcc06002a0098028), (426,0xc005b02a006c028), (427,0xc005d02a0074028), (428,0xc806002a0090028), (429,0xfe07c03000fc078), (430,0xfe07803000fc070), (431,0xe006002a00c0028), (432,0x6002a00e6028), (433,0x30008103f01e00e0060), (434,0xfc06002a00f8028), (435,0xfe06002a00fc028), (436,0xfc06002b80f802e), (437,0xc005b02b006c02c), (438,0xc005d02b007402c), (439,0xc806002b009002c), (440,0xcc06002b009802c), (441,0xce06002b009c02c), (442,0xe006002b00c002c), (443,0xf006002b00e002c), (444,0x6002b00e602c), (445,0xf806002b00f002c), (446,0xfc06002b00f802c), (447,0xfe06002b00fc02c), (448,0xc005b02b806c02e), (449,0xc005d02b807402e), (450,0xc806002b809002e), (451,0xcc06002b809802e), (452,0xce06002b809c02e), (453,0xfc06002d80f8036), (454,0xf006002b80e002e), (455,0x6002b80e602e), (456,0xf806002b80f002e), (457,0xfc06002e80f803a), (458,0xfe06002b80fc02e), (459,0xc005d02d8074036), (460,0xc806002d8090036), (461,0xcc06002d8098036), (462,0xe006002d80c0036), (463,0xf006002d80e0036), (464,0x6002d80e6036), (465,0xf806002d80f0036), (466,0xf806002e80f003a), (467,0xfe06002d80fc036), (468,0xc806002e809003a), (469,0xcc06002e809803a), (470,0xe006002e80c003a), (471,0xf006002e80e003a), (472,0xfe06002e80fc03a), (473,0x7803000e6070), (474,0x67033009c04c), (475,0xe006603000c004c), (476,0xce064030009c048), (477,0xe006403000c0048), (478,0xf006403000e0048), (479,0xf806403000f0048), (480,0xfc06403000f8048), (481,0xfe06403000fc048), (482,0xf006603000e004c), (483,0xf806603000f004c), (484,0xfe06603000fc04c), (485,0xfc06603000f804c), (486,0xe006703000c004e), (487,0xf806703000f004e), (488,0xfc06703000f804e), (489,0xfe06703000fc04e), (490,0x7c03000f0073), (491,0xf007003000e0060), (492,0x7003000e6060), (493,0xf807003000f0060), (494,0xfc07003000f8060), (495,0xfe07003000fc060), (496,0x7e03000f8073), (497,0xf807803000f0070), (498,0xfc07803000f8070), (499,0x7f03000fc073), (500,0xfc07c03000f8078), (501,0xfe07e03000fc07c), (502,0x1c20c105f02f01700b0), (503,0x10006082f81600a0), (504,0x30008103f01f00e0060), (505,0x30008103f01f00f0070), (509,0x26007001880b0050010), (528,0x26007001880b8058010), (541,0x27c07e01f80e806c01e), (573,0x27c07e01f80e806c02e), (606,0x27c03f01d00d805c01e), (608,0x14209e0300078038018), (609,0x1f20d906483000c0018), (611,0x3841ba0c004f01f009801e), (612,0x3e01500a104f81e0050018), (613,0x5c82dc050018), (614,0x1c00a104f8180038018), (615,0x1f80a104f81f0038018), (616,0x4001c20c105f02f017009f), (617,0x3c01b20c004c81e00e0048), (621,0x2000c105f02f016e0a0), (639,0x4081f80f807803a81900c0054), (640,0x38a04e), (641,0x38a0ce), (654,0x1978c6a0c0), (660,0x10006082ec15e0a9), (662,0xe106082ec15e0a9), (665,0x1e20c105f02f01700a0), (673,0x2000e106082f8176099), (676,0x1c20c105f02e015e0ad), (678,0x38a0fc066032018007c), (679,0x38a0e00660320180060), (683,0x1c5060026010a018), (691,0x38a0cc064030015c02e), (692,0xcc064030017403a), (693,0x18009e048013c05e00f), (694,0x38a0cc0640300150028), (696,0x10006082ec13e099), (699,0xe283301800a904f022403c018), (700,0x1620a904f00b803c013), (704,0x1820be05c02c013e09d), (727,0x32f030017403a), (734,0x31a830017403a), (738,0xcb80c0), (743,0xc6e0c0), (759,0x70033417c0b804e018005e01f), (760,0x70033417c0b805702700c001f), (761,0xff07e830416e0b0), (764,0x1f20e106082f817809f), (766,0x1f20e106082f817609d), (773,0x1f20f106082f81780af), (774,0x1fe0f106082f016e0b0), (775,0x2aa8300130018), (776,0x2aa830013c01e), (777,0x2aa830013801c), (778,0x2aa833018004c), (792,0x2d3830015c02e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7fb006cc028401b3027d006cc0a7c01b30535006cc308401b308c7006cc27ec01b306b3006cc240c01b306b1006cc101c01b30201006cc09b401b30051006cc013401b308ef006cc0f6401b3051b006cc0f7401b3063b006cc1da401b3046f006cc27a401b30427006cc093c01b30001006cc0e7401b3009b006cc1d3401b303ad006cc14e401b30589006cc123401b30425006cc0a0c01b30019006cc250c01b300cf006cc1cc401b300d90247c0a340c3104258228810960b8a042582788109609ea042583f4810960fba0425828681096076e04258384810960dce04258485810960d42042580af8109602a206288000c11bc000305010000c09d40003050b0000c337c000308010000c000409c9027582c1809d60a0602758153809d6054a027580fc809d614e2027585ac809d613e60275822f8165a049f04070127c0a94049f00650127c01c4049f01590127c242c049f0c8903844080609ee02018279808060a3a02018276808061a4a020182e2808060fe60201828180806118e020184fd808060d620201861080806120602018359808060c9a0201828080806037e020186718080610460201844380806020e0201827d808060db60ba680dfc088407b900a180348028604fa00a18692802860a0600a1828080286054e00a18152802860b8a00a1812d802861a7a00a184a38028616ca00a1869580286050a00a180fd8028603fa00a18100802860fea00a183f1802860e2e00a1813a802860e5e00a182b38028616aa00a1828e802860c9a00a184638028613f600a182768028609d200a184248028611e600a185a080286020e0cfc8034c09f400d3029f0034c349400d305030034c27ac00d305010034c0a9c00d305c50034c13c400d304f50034c14d400d30d170034c0b0400d303df0034c0f6400d3051b0034c1c5c00d30b030034c27a400d304f70034c1f7400d307f30034c1ffc00d307e90034c13cc00d3050d0034c144400d3063b0034c147400d301bb0034c279400d308cf0034c285400d3026d0034c01a4014303dd0050c174c014304510050c0884014302d30050c20bc014300a100dfc029c037f03ad00dfc06fc049f05630127c31bc049f02990127c0dd4049f04270127c34b4049f01590127c18a4049f053b0127c0a84049f014b0127c0534049f028d0127c1424049f06a10127c12e40e1501bf8692806fe0e2e01bf827b806fe09e601bf828e806fe0b8a01bf83f9806fe0fba01bf8281806fe160601bf8675806fe05a601bf84f5806fe142a01bf8136806fe0fd201bf831d806fe0ffe01bf83fd806fe07b201bf84f4806fe09e201bf827a806fe0a6a01bf828d806fe058201bf8280806fe06be01bf8325806fe083a01bf8448806fe052a01bf8032806fe027a01bf830d806fe125601bf814e806fe026201bf8272806fe0f9601bf80df8243a044307170110c13dc044304f30110c1474044304ed0110c171404430d250110c1fa40443063b0110c1fcc044302c10110c140c044305010110c0a9404430c210110c27ec044303750110c240c0443035f0110c2244044304070110c0194044300710110c05640443090b0110c32240e1100698692801a60b8a0069868b801a60e2e006983ee801a604fa00698281801a613d6006983f9801a61606006981ef801a603760069850a801a604da00698467801a609ee00698279801a60a3a00698276801a6058200698151801a61a7600698169801a61842006984fd801a606ea00698481801a600d2035e80ddc1c5c037704f700ddc13cc0377051d00ddc13b4037704e900ddc1714037707e900ddc18ec037707f300ddc1f740377050100ddc0b04037707fd00ddc140c03770b0300ddc09f4037702a700ddc212403770a7d00ddc028c037700a900ddc02ac037703ad00ddc0b4c03770a0500ddc2f6c03770c2100ddc09e40377035f00ddc0dd40377040700ddc0884037707b100ddc06ec049f00650127c01c4049f03dd0127c242c049f09430384408861092022180268088611de0221868681da2037703ad00ddc123c037702a700ddc140c03770bdb00ddc0d7c0377041d00ddc1c5c037705c500ddc30840377037500ddc101c037707f300ddc28140377027900ddc11cc037704f700ddc13cc0377051d00ddc13b4037704e900ddc1fec0377050100ddc1fa40377063b00ddc1bec037704f100ddc13d40377053500ddc146c037707ff00ddc1444037707dd00ddc0f64037709e900ddc1ff403770b0300ddc0a7c037707b100ddc01940377007100ddc242c0377070900ddc0eec037701dd00ddc10540377042500ddc1da403770b1100ddc2f4403770d0d00ddc23140377022100ddc29d403770bb300ddc06ec049f04a7043640776003201dd8247807760c4201dd84378077604e601dd828480776049e01dc845ac3364155908ab866c832ba113b0cd905594226e19b20aba8447c3364192d088d866c82b5a11130cd9055b4220e19b20aa8843cc336415810871866c82aaa10cb0cd9055a4215619b20ace8428c336417e9084f866c82a3a109b0cd9053d4211619b20a188421c336418b1082d866c8297210570cd905174209619b20a4a840ec3364149d0819866c8303a102b0cd905f441fbe19b209a083f1c3364136507d9866c826da0fab0cd904e241ee619b209be83dac3364138d07a3866c8272a0f3f0cd904d741e1e19b209bc83bec33641381077b866c827520eef0cd904d541dd619b209de83b7c33641349076d866c8276a0ea70cd9047541d0e19b208f0839fc336411cd073b866c823920e530cd9047441c8619b208aa838fc336411690719866c825ba0e270cd9044e41c0e19b20878837ac336410e106cd866c8226a0d730cd9044741aae19b208548351c33641119069f866c820b20d3b0cd9040a41a4e19b2082a8348c336410390681866c81f620ccf0cd903904199619b2071e8331c33640ef5064d866c81dda0c930cd90444418fe19b20850831ec3364123d063b866c8213a0c6f0cd90426418d619b208d48319c33640e31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe5835380396014a00e5835480396013e00e582d78039608e600e5869b8039608a200e58692803960a0200e582e2803960fd200e582788039609ea00e58587803960c9a00e5800e803960ffa00e582768039600d200e58281803960fba00e584f3803960ffe00e583fd803960fe600e5813e80396053e00e5829a8039607b200e58357803960a3600e5831d8039613d200e582c3803960a2200e5842d80396111e00e582478039606be00e5824280396141a00e58359803961a5a00e580728129e02b204a783b08129e10ae04a7858d8129e049204a781258129e13c204a783e58129e13c604a7805f8129e11b604a786658129e01c604a782838129e0be204a780688142a091f03d90247c27a4091f05c50247c1fa4091f063b0247c13c4091f04f50247c14d4091f051b0247c13dc091f04f30247c1474091f06a90247c11cc091f07dd0247c1434091f07ff0247c140c091f05010247c2244091f01590247c093c091f03750247c2524091f09e10247c0a4c091f0c390247c278c091f06a10247c2fec091f097d0247c0bcc091f0bfd0384410961092042581368109600a2042580268109611de042583b481096090e042582468324a01b30d25006cc140401b305c5006cc1fa401b304f1006cc13d401b304f7006cc13cc01b3051d006cc13b401b304e9006cc212401b30b0f006cc193401b3001d006cc1ff401b302a7006cc140c01b307dd006cc1fcc01b30555006cc01a401b309e7006cc1ffc01b3) (ReplayFast.packedGroup 0 0x39609ee00e58279803960a3a))))
def a3 : List (Nat × Nat) := [(0,0x1ac0d0e5540e284401f00e407003781a80d005f02dc15e0a80500274132090042014006002d014804401c004), (52,0xfe07883901c00c004802000f203f), (80,0x1fa0f1072038018009e04802000f203f), (108,0x1ac01e20e4070030015e09e04802000f203f), (114,0xd600fc07883901c00c0057024010007903000fc04001f), (221,0x7141e20e4070030013c09003f81e40c003f), (223,0xfc07883901c00c005f02bc12008e04001e40c0020), (238,0xeac72d09603f417c0bb059013407803a01800b4048011), (256,0xd600fc07883901c00c005f02bc12008003c817804000e), (272,0xf107203801800be057824011c08003e81e40c0020), (295,0x1ac0cba1c508882000fa07901800b4052011), (314,0x1c507c03901c00de06a034019a0be05b82bc1500a004c8250120084), (530,0x2e803fc1c00d405d82dc13c09001d00d8042011), (793,0x6350e202c00e6060), (794,0x2aa830015c02e), (795,0x2aa8300150028), (797,0x55507003000c0054), (798,0x2aa83c0180070), (799,0x2aa8320180048), (804,0x2aa83f018007c), (806,0x32f0300120010), (817,0x3a083c0180070), (818,0x65e0e2030013801c), (819,0xd600cc06002b00fa06d), (832,0x2000e106082f817009d), (840,0x2000ff06082f016e0a0), (841,0xff07e830416e0a0), (846,0x10006082c013a099), (847,0x1fe0fd06082e014009f), (849,0xcbc0b1054824005c010), (853,0xe28394180005), (860,0x1620a803800b8050010), (870,0x3801900c0057014405c011), (890,0x2000ff06082f016e0b0), (897,0x1fa0e106082f81700a0), (905,0x1c00ce06002780fe05f), (908,0x2e903041700b0050827c02a010), (911,0x1820be05c02bc15a0a0), (912,0x2000c105f02f015e0a9), (916,0x2000c105e02e015e0a0), (925,0x1fa0e106082e01600a0), (927,0x2000f106082e015a0a0), (929,0x2000f106082f01520a0), (937,0x1e20c105d82e014009f), (950,0x7101800ae05680b8050010), (951,0x1800ae04e026005c015), (954,0x2bf95543881000708260038018), (955,0xcbc57f0508088038018), (957,0x1fa0e106082f817009f), (958,0x30015c09c04801c406201c), (963,0x65c06e0230038018), (975,0x7101e00e1060027c0e0015), (977,0xe204b81fe0fd077833c180070), (986,0x1fe0f906082f81780b0), (988,0x3880c005701e005c010), (1002,0x3f01e00c005701f0062029), (1004,0x1c406002040c2023), (1009,0x2aa87141aa0c0), (1015,0x3f81800b605702b007e02c), (1034,0x2aa8300120010), (1036,0x1c20ce060013803c018), (1038,0x1da8dda10106082f016e0b003f01e00e0011), (1042,0x1fc0d506002780c205f), (1045,0x7101800ae0170070030010), (1046,0x7140de051), (1057,0x3b51974afe1c404e8130090018), (1058,0x7140a200f), (1062,0x1fa0f106082f81700b0), (1063,0x19783880c005600ac050010), (1064,0xfd070830417c099), (1066,0x1820bc05b82c014009f), (1074,0x7101fc0fc07c03000f0020), (1080,0x3f81f80c00480214040010), (1084,0xcbc1c406000b8058010), (1089,0x38a0ff0708354140010), (1092,0x15543880c000e0060024010), (1094,0x6ed07c03c018007703801a80c8037), (1095,0xe8263407203001760b704800c405e011), (1101,0xcbc1c40600070030010), (1102,0xed41c406002b8120031), (1109,0xd6265e0e284b81fa0f906603201800a404a019007c030017804401c004), (1114,0x1da8aaa0c0)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x621804181886010a0302830cc1c5c0c330501030cc0a9c0c3302a5030cc173c0c3304ef030cc13ac0c33026d030cc248c0c3308f3030cc285c0c3304e9030cc11bc0c3304ed030cc148c0c33051d030cc1fd40c3307f9030cc219c0c3308bd030cc1cbc0c33050f030cc18840c330051030cc18640dcf064b0373c0a0c0dcf00fd0373c21840dcf08e10373c0a240dcf07710373c188c0dcf05210373c05a41259064b82448192e0a3a064b82378192e08a2064b814f8192e0652064b83eb8192e03f2064b80798192e146e064b80c28192e118a064b80c58192e126e064b83728192e0d5a064b82de8192e01f2064b83c98192e02d206228310c173c0c4302af0310c027c0c4300a50310c0ae40c4305250310c12340c4304870649418660b9e06198277818660a3e061982808186609d206198276818660a3a06198433818660e5e0619845e818660ff2061983fa8186608de0619813681866054e061981528186600a20619824781866010a061982b28186605060619807e8186610c2061982cb8186606460619804c81866185606198192818660d4a0619838081866093606198578823120b2f049102cbc11bc0b2f0cdd02cbc2fac0b2f08c502cbc278c0b2f0189044f415960652056583eb8159615de05658079815960012056581468159612be06228102c0284040b00d90102c1574040b06db0102c13ec040b07170102c0a7c040b0d250102c1404040b02a70102c0a94040b05c50102c08140acb056502cbc097c0b2f045902cbc07fc0b2f045d02cbc16340b2f07f902cbc29dc0b2f0b5502cbc14740b2f064d02cbc1cbc0b2f04ed02cbc2d140b2f04e902cbc04340b2f014902cbc05a40b2f0a2b02cbc21240b2f06fb02cbc073c0b2f01d102cbc2f540b2f06a902cbc026c0b2f091102cbc24840b2f05af02cbc2cf40b2f08f702cbc109c0d6501cf812f8073e0a0201cf83fc8073e0a3a01cf82768073e09d201cf85158073e0df601cf814f8073e0b8a01cf82c68073e054e01cf81528073e03fe01cf85aa8073e14ee01cf83978073e168a01cf80b48073e020e01cf822e8073e08b201cf82288073e0ada01cf82538073e18b601cf85ee8073e039e059785c68165e00160597847b8165e0c2e059782b48165e084606d082b2c08140acb00a102b2c03640acb055d02b2c1b6c0acb04fb02b2c1c5c0acb006902b2c09f40acb0d2502b2c140c0acb050102b2c0a9c0acb02a502b2c17140acb08c702b2c11840acb09fb02b2c13740acb02b502b2c0acc0acb02af02b2c19340acb0b0702b2c219c0acb088702b2c316c0fad04dd8692813760a0604dd84638137613f604dd8230813760e2e04dd839281376054e04dd81528137609ba05658072820e209bb0d25026ec171409bb0501026ec297c09bb0503026ec231c09bb09fb026ec118409bb0717026ec0a7c09bb05cf026ec13bc09bb0b07026ec2d1409bb0107026ec052409bb04dd02b2c18dc0acb0a2b02b2c19a40acb052102b2c18fc0acb088702b2c135c0c2904dd8692813760a0204dd800e813760a0604dd84638137613f604dd82308137613d604dd815381376054a04dd82e78137619fa04dd84f3813760aaa04dd82538137609da04dd828e81376118604dd825581376060604dd82498137604f204dd826e815960a96056585028159614160565851981596146209f28255c140c095708c70255c1144095705010255c0a9c095702a50255c221c0957079b0255c1f5c095700c70255c1ecc09570c910255c09e40957041b0255c282c0a4904a783598129e0f6206b08102c0284040b00d90102c1574040b06db0102c13ec040b07170102c01a4040b027d0102c3494040b05030102c27ac040b02a70102c0a94040b05cf0102c13bc040b04eb0102c09b4040b09230102c23cc040b0a170102c13a4040b04ed0102c1474040b07f50102c1fe4040b09e70102c1554040b08c70102c27ec040b051f0102c1184040b05210102c2294040b048f0102c0abc040b02050253c09e4094f04dd0253c152c094f0a050253c282c094f0a330253c28c413e502058280808160e2e02058276808160a3a02058433808160e5e020583fa808160a1e0205845e808160ff2020583f38081608de020582ae808160db60205827d808160e4e0205813e808160a060205815380816054a020582e780816094e02058292808160136020583a6808160572020583e580816091a0205825c80816050602058430808160e6202058102812ae0b6e04ab8255827ca097302bd025cc1f5c097306e7025cc03cc09730669025cc1ab409730149025cc03e40c4504a7820e8129e0a3a04a784338129e0ff204a783fa8129e09e604a782378129e08a204a7838b8129e0e4e04a782ae8129e053e04a782818129e17b204a7813a8129e0b7a04a784308129e0d6a04a7855f8129e17d604a784968129e0aca04a783528129e02d6080a8247c014401c9046180e78284a01cb05cf0072c13bc01cb051f0072c13a401cb04ed0072c147401cb04510072c0c7c01cb08a50072c205c01cb00870072c34740fad00d980508036600d200d9813e803661a4a00d98281803660a0200d9815380366054a00d982e28036609e200d9827a8036609ee00d983ee803660fe600d983f48036609e600d982aa803660a3a00d983268036609da00d983fe8036609d200d9842480366161e00d9806c803960d4e00e5804f80396014a00e5869b803960b5e00e583548039608e600e582128039601ca046182308123e141a048f83598123e0106048f84438123e0e12048f85958123e12d2048f863f8123e1096048f84238123e17f6048f86658278a08c307dd0230c13b408c304e90230c1aa408c304250230c11cc08c305010230c1fa408c304f10230c13d408c308490230c2c3c08c3001d0230c1fcc08c3029f0230c140c08c306b10230c241408c30ce30230c339408c308870230c211c08c306b30230c123408c30ccb0230c298408c30ca10230c278c08c308c50230c1184091f0ccd0247c092c10d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6e3805281b8e19ca06e383a481b8e178e06e3837181b9e0bfe06e7836e81b9e0b5e06e7835481b9e108e06e785c481b9e177206e7855881b9e09ca06e7823981b9e194206e7824381b9e03260a808310c1c5c0c43029f0310c14040c4302a70310c0a940c4305cf0310c13bc0c4305c50310c18840dcf04e90373c147c0dcf05210373c03940dcf04ed0373c148c0dcf00850373c205c0dcf001d0373c2c1c0dcf051d0373c34bc0fad062182e2818860a020621852f818860e2e06218393818860aba0621815381886054a062182e78188614560621842481886003a0621858381886168a06218083818860236062182538188609da06218291818860a3a062183f38188611860621842d8188619ea) (ReplayFast.packedGroup 2 0x1b8e1a4a06e3803481b8e01b206e3805081b8e0aba06e3836d81b8e09f606e3810281b8e0c3206e3814f81b8e0b8a06e3828081b8e14be06e3838b81b8e109206e3858381b8e168a06e3808381b8e003a06e3851581b8e0c4206e3813e81b8e0a0606e3828e81b8e09da06e3835381b8e120e06e3835881b8e013e))))
def a4 : List (Nat × Nat) := [(108,0xd600f1072038018009e04802000f203f), (114,0x5d106283001580a804f02000fa079030811403c011), (231,0x6b10e283c41800af054021410007d03c8184040011), (258,0x1e20e4070030015e09e04802000f203f), (560,0x3c41c80cf05f02bc15a084), (583,0x5d106283001580a804f02000fa0790308114042011), (595,0x5f82aa04401580a8028013c040011), (597,0x65f31b17e4aa81c508803b81c80be057821010007d03c81840bc050016808002200e), (604,0x1b6ccbe0c506002ec14009d04c824010007d03c81840bc0500260114052010), (622,0x1ac41fe0f107203801800be057827810808003e81e4040011), (690,0x197c18a0c0056828013c09d04a02000f206102f014009804501800a403c011), (715,0x6a032416e0ad0500274132084), (780,0xd621c507f83c41c00c0057027812008003e81e407e021), (784,0xd621c5070030015c0ac054027810808003e81e4040011), (805,0x6db31a83801a80c506002a414009e04e826410808003e81e40c205e028013008a01e), (881,0xcbc5d007883901c00c0054027812008404001e407e011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ed012ac301c04ab00f3012ac313404ab0325012ac1f2c04ab0295012ac346c04ab013702dd4043e0a02010f82748043e09da010f828e8043e10ce010f83978043e0e4e010f82ae8043e0fce010f842d8043e054e010f82818043e0ff2010f83fa8043e0aaa010f84618043e09e6010f813e8043e054a010f82e78043e09de010f82758043e013e010f80528043e0b7a010f82928043e141a010f82908043e110e010f83cd8043e0106010f83eb8043e0d6a010f80038043e19ea010f80a882dca00070d250001c1714000705010001c297c000700210001c01a4000700d90001c02840007055d0001c1b6c000704fb0001c0814000706190001c161c000707170001c0a7c000702a70001c0a9400070a2b0001c212400070b070001c2d14000701070001c000c021f01ff0087c1634021f07f90087c159c021f051d0087c027c021f00a50087c16bc021f06a90087c11cc021f088f0087c1214021f0c110087c2e5c021f048d04234000e1a4a000380348000e01b2000380508000e0aba0003836d8000e09f6000381028000e0c320003814f8000e0b8a000382808000e14be0003838b8000e1092000385838000e168a000380b48000e02920003808c8000e0216000383928000e1082000385158000e0042000382288000e04fa000382818000e054e000381528000e021e000383fa8000e1186000384f38000e0006025581038095605060255807e8095610c2025583b880956175a025582a8809560532025584a7809560b860255814e80956054208568103c074c040f04f30103c27ac040f07d70103c1ad4040f00f30103c0914040f065f0103c2dac040f0c4d0103c154c040f04110103c104c040f02950103c1eac18a1000382e78000e1a4a0003813e8000e0e2e000382ae8000e0db60003827d8000e0b8a000382808000e14be000385158000e003a000385838000e053e000385a28000e020e000380018081e0fce020782888081e054e020782818081e0fea020782aa8081e13ce020784618081e02d2020780a48081e0236020780848081e08a2020783938081e13d6020781528081e0436020783598081e013e020780528081e10b6020782768081e0b7a020782928081e19ea020782398081e04f2020781038095605060255807e809560fe20255854b8095610ae025584f080956053a0255812580956129e025584f18095610960255846d8095612a208c48103c1acc040f05cf0103c1494040f04ed0103c16f4040f05030103c1fd4040f09e70103c230c040f08670103c1c5c040f029f0103c0a9c040f02a50103c0dc4040f07d70103c07e4040f00f30103c0544040f02e50103c1f7c040f00070103c24c4040f094f0103c20c4040f06770103c1a94040f029d0103c099c040f04e50103c081c0bbd01518239805460a06015185fd8054612a2015186358054613c6015184628054608d2015182358054604aa07f68001c230c000704510001c1404000702a70001c0a94000708870001c1e6c000707d70001c001c0007000300a8c031c02a307b300a8c259402a306d700a8c139402a30c9100a8c09e402a3041b00a8c1aec02a3095100a8c11dc0cd5010f80838043e1a4a010f82808043e003a010f85158043e0aba010f82c38043e04fa010f81528043e0b8a010f828e8043e09da010f83538043e013e010f80528043e0b5e010f83548043e141a010f84478043e08e6010f83598043e1a5e010f84c38043e0f66010f863f8043e1712010f84258043e108e010f85fd8043e199609e28010c3494004300690010c0364004300a10010c1574004306db0010c13ec004302050010c1864004305cf0010c13bc004304eb0010c1c940043083d0010c1c5c004307270010c1c8c0043027d0010c0a7c004305030010c1404004302a70010c0a94004305c50010c0544004302b30010c0abc004302b70010c1934004308530010c265400430b070010c0084021f009f0087c0294021f07f50087c1f9c021f08670087c22f4021f04e90087c2d14021f02b90087c1494021f09e70087c1444021f085b0087c316c021f010f0130c044404c301130130c05a404c304730130c1f5c04c30d390130c252404c300fd0130c1fc404c309e10130c092410ad015186928054600d20151806c805460142015182ae805460db60151827d80546040a0151830c805460e2e0151814f805460a020151815380546054a015182e28054614be01518130805461456015184248054602a2054585838151603fe054582c681516168a054582b3815160ada0545808381516010a0bdc8130c09f404c3029f0130c140404c302a70130c0a9404c305cf0130c13bc04c304eb0130c13a404c3051f0130c13b404c305230130c147404c3056b0130c021404c307f50130c219c04c3072f0130c316c04c30b450130c1adc04c307d70130c041c04c3093f0130c1bf404c30bb10130c22b404c306130130c184404c30b730130c09840a8b009f02a2c02940a8b046f02a2c16f40a8b052502a2c11cc0a8b0ccb05ad405461a4a0151806c805460142015182ae805460db60151827d80546040a01518034805460c3201518310805460b8a015182808054614be0151838b805460e4e0151813e80546053e0151828180546054e01518152805460b9e015185158054610920151858380546168a0151808480546020e015180a48054602d201518371805460fea015183f38054610ce01518461805460a2201518287805460dce015180fb805460d620151804f80546014a01518276805460b7a015182928054608e6015184a48054613c2015182848054605260151861c8054613c6015183568054617f60151807c8054612fa015180a88151605c6054583eb815160d320545820f81516082a05448373c00740dcf04510373c19a40dcf04930373c1f5c0dcf02790373c02140dcf000b0373c03f40dcf06170373c035c0dcf00170373c00440dcf06d10373c170c0dcf08470373c141c0dcf027b0373c108c0dcf02a10373c0e0c0dcf0c130373c11dc0f11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd250001c140c000705010001c0a9c000705cf0001c1714000700a10001c03640007055d0001c1c9c000707170001c1b6c000704fb0001c1144000702050001c1864000700210001c000c014b02af0052c0adc014b064d0052c214c014b0b070052c027c014b00a50087c1fd4021f07e70087c1fe4021f08bd0087c13a4021f0b450087c0ae4021f05250087c279c021f05550087c1444021f01490087c05a4021f0a0d0087c0ad4021f08870087c1d84021f02bd0087c215c021f01510087c0a74021f094f01554000e0042000386928000e00d20003806c8000e0142000382ae8000e0db60003827d8000e040a0003830c8000e08a20003838b8000e0e4e0003813e8000e053e000382818000e0a02000381538000e054a000382e78000e0b8a0003852f8000e0006010f82748043e09da010f82918043e0a3a010f82b58043e0fea010f83f38043e0ff2010f84338043e1186010f84f38043e10b6010f83978043e168a010f80838043e0236010f80a48043e02d2010f8087809860c220261867a8098604f20261804180986063e0261812a8098605060261807e8098610c2026183b880986175a02618170809860532026184a7809860b860261814e8098605420856812ac0a7c04ab0d25012ac140404ab0867012ac1cbc04ab0b45012ac052404ab02a7012ac140c04ab07f9012ac1fd404ab0555012ac1f9c04ab0451012ac1c9c04ab055d012ac27ac04ab02a5012ac0ca404ab07d7012ac091404ab) (ReplayFast.packedGroup 0 0x1c01a40007027d0001c0a7c0007))))
def a5 : List (Nat × Nat) := [(1,0xf1072038018009e04802000f203f), (168,0x1c507f83501a00cd05f02ec16e0a904c8210074036), (259,0x76b32f9698aa81780a404701e20e406a033c18a0ad054821010007d03c818409e04c022807c022004), (298,0x6b132f83c41c80c005802b415209e04001f40f2061028013004001e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87f02a8c0a940aa3050102a8c0a7c0aa3046902a8c05a40aa3092d02a8c041c0aa3045102a8c140c0aa305cf02a8c13bc0aa301cf02a8c11840aa30bc902a8c15140aa3052102a8c13b40aa30a2b02a8c1bcc0aa306fb02a8c09e40aa3000b02a8c28140aa3061702a8c16f40aa304230368412ae1a4a04ab8152812ae0a0204ab814f812ae08d204ab80a4812ae08a204ab8281812ae031a04ab8153812ae0b8a04ab82558154613f6055185b6815461786055186258154603fe055183fc815460736055182d78154601e605518056815460f2a0d1a8255c3494095702a50255c14040957029f0255c11a4095701490255c041c095705030255c27ac095702a70255c173c095704ef0255c073c095704610255c1514095704ed0255c1474095708670255c230c095707d70255c1cbc095706690255c18dc09570bc90255c1bec09550545827481516145604a68234c1f4408d3072f05a2404461a4a011182e2804460a020111852f80446021e011180348044600060111806c804460a060111811e8044604fa011184f58044609ee011183ee804460fe6011185c28044609e60111828e8044609da011182748044600e601118353804461a6e0111869e80446003e011180df8044604c2011181418044610120111820c804460bae011184258044601ea01118377804460222046980b4811a60dfe04698359811a603a60bcc820cc13a408330771020cc056c0833008303594098609ee02618279809860a3a026182768098609d202618281809860b8a026183f980986119e026183ee809860a020261852f8098609e202618285809860e1202618102809860bae0261842580986034a0261832f80986000e0261831c809860d66026183cd8098604ce02618016820c2040b00f30102c1144040b08cf0102c08f4040b029f0102c2edc040b01990102c211c040b05b50102c10a4040b01010102c2dd4040b026b0102c1d6c040b010b0102c0524040b094d0102c0a84040b04130102c215c040b029d0342406fe0a0201bf8353806fe003e01bf8276806fe09d201bf83f9806fe0fba01bf8281806fe0d6201bf8483806fe01be01bf80ad806fe109601bf807a806fe176201bf808381bba02b708cf00adc2edc02b7019900adc211c02b705b500adc24fc02b7026b00adc010c17c1014781418051e09ee014782798051e0a3a014782768051e0d66014783338051e084e0c5c806fc140c01bf0501006fc1c2401bf0ce3006fc047c01bf00f3006fc002401bf0669006fc037c028f01470317401ce09ee00738279801ce0a3a00738276801ce1a4a00738281801ce0b8a007383f9801ce119e007383ee801ce053e0073813b801ce1842007384fd801ce045a00738359801ce120600738358801ce00e6015b82038056e102e015b82288056e1a3a07088087c3494021f00690087c000c021f00d90087c140c021f023d0087c09f4021f09eb0087c1714021f02c10087c1c5c021f04f70087c1f74021f07f30087c2e14021f04f30087c233c021f051d0087c043c02b706a700adc34dc02b7045100adc016402b701bf00adc0a0c02b7054f00adc056c040b05d70102c0694040b02050130c074c179902058141808160b8a0205838b808160fd20205831d8081609ee02058279808160a02020581ba808160cce02058213808161a5a02058041808160032020580388081602b2020585df8081614ce020583148081604e6020582d780816054207f680adc0a0c02b7071700adc09a402b7077100adc081402b704cd00adc199c02b7015b0408406fe1a4a01bf813e806fe00d201bf8001806fe01b201bf82e2806fe0a0601bf84f5806fe0e2e01bf85c2806fe021e01bf827b806fe09e601bf828e806fe0d4e01bf869b806fe00b201bf83f4806fe0c7601bf83f9806fe119e01bf8160806fe047a01bf8280806fe076e01bf8384806fe037e02618179809860bae026180038098601ee026180d2809860cbe0261831c8098606ea02618133809861a5a0261801681762037f071700dfc3494037f05c500dfc1c24037f03b700dfc13dc037f04f300dfc1474037f07e900dfc18ec037f050300dfc1fcc037f08cf00dfc09f4037f09eb00dfc2e14037f03d900dfc27a4037f0b0300dfc13c4037f04f500dfc14d4037f051b00dfc09a4037f019900dfc1334037f05b500dfc09ac037f01bf0130c0dd404c301d30130c11c404c309ed0130c301c04c303ad0130c278404c300990130c1e2c04c306a90130c19ac118901bf8214806fe08a201bf83fd806fe0a0201bf837d806fe0ffe01bf83fe806fe09e201bf827a806fe1a5a01bf8041806fe002a01bf8021806fe027a01bf83af806fe131e01bf83f5806fe082601bf829c806fe17da01bf809b81a1200b30717002cc13dc00b304f3002cc147400b306a7002cc171400b307e9002cc18ec00b30503002cc1fcc00b308cf002cc1fec00b302c1002cc08f400b30501002cc0a9400b304f1002cc13d400b3035f002cc241c00b30891002cc010c00b3002d002cc019400b3013d002cc06fc00b30709002cc081400b302f3002cc175c00b301a5002cc18e400b30267002cc258c00b307cf002cc016404c3019702724081604d2020580cc80816099a020582da80816002e020580818081604d607ea80dfc1074037f011f00dfc254c037f090b00dfc317c037f080b00dfc24ac037f04cd00dfc1064037f087700dfc2fb40be9010f80018043e1a4a010f82818043e0b8a010f838b8043e0fe6010f84678043e0fba010f80348043e01b2010f813e8043e053e010f813b8043e037e010f84fd808b201b3027d006cc140c01b309eb006cc171401b3026d006cc2e1401b30717006cc028401b3064d0052c1474014b04ed0052c13a4014b026d0052c09f4014b05030052c0a9c014b00550052c014c014b084b0052c211c014b00210052c2824014b0cc30052c1a9c014b06a90052c02640b5d00a182818028613d600a18153802860fea00a183fc802860aaa0a148010c140c0043084b0010c3054108d) (ReplayFast.packedGroup 3 0x5f582eb817d6000e05f58418817d6034a05f58133818e20aa3050302a8c14040aa302a502a8c13b40aa3090702a8c13a40aa306b102a8c1d240aa305ff02a8c1b740aa30a2b02a8c2e240aa30ab102a8c2e640aa30bb70423412ae054e04ab8152812ae0d4e04ab80fb812ae0a3a04ab833481f5a04ef0111013bc157404ef06db013bc349404ef05c5013bc140404ef0a5f013bc043c04ef0069013bc000c04ef00d9013bc09f404ef0503013bc09dc0957018d0255c13ec0957025b0255c0204128d018d8692806360a06018d80c6812ae053e04ab8280812ae054a04ab8234812ae02d204ab825581546125a0551825f815460aa205f580e8817d613f605f58622817d60b1a036e82a8c34940aa3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f58087817d604ee05f58152817d6053e05f58034817d6000605f5806c817d60b8a05f5852f817d6022205f58234817d6029205f58255817d6003e05f58083817d6021205f58151817d604fa05f58281817d6054e05f582e7817d609de05f58467817d60aa205f5828e817d60fea05f58050817d60fae05f58334817d60a3e05f58102817d605c6) (ReplayFast.packedGroup 0 0x5f58692817d60a02))))
def a6 : List (Nat × Nat) := [(16,0x174038a0ff057827c038018), (44,0x7141fe0e006002f815c0a8050827c12008003e81e40c0020), (57,0x6b007f83c41c80c005f02bc13e09004001e40c2011), (80,0x197c38a0f107202f814009f), (82,0x65e0e283fc18009f03080fc042011), (108,0x38a0ff07883901c00c004f824007e021), (111,0xd6065d0e282000fa0790308140098030014808002200e), (135,0xf1072038018009004001e40c003f), (136,0xd600f1072038018009004001e407e011), (163,0xd600c005601f40a004d014808002200e), (173,0xba00de06a033c17c0a104f826410806102680c002200e), (198,0x1ac41fe0f1072030017c0af04f82000fa0790308140040011), (223,0xd6065d31a07141bc0be05702a014209f04802000fa0790308140040011), (258,0x17401fe0fc070035019e0c005f028413e09904202000fa0790308140092020), (304,0x35807141fe0fc07883801800be054828413e09004001f40f2061026008002200e), (315,0x1e20e4070030015e09004001e407e011), (524,0x5f807883781a80cf06482f81520a104f826410806102680bc02200e), (564,0xd6216007c02000fa061028013c08a020), (597,0x38a17806002b815007d03c818409802e), (674,0x6b12fc04401580a8028013c040011), (680,0x3589974c681c508802f815c0a804f8240108050026008002200e), (762,0xf107203801800a8048021010007d03c813007e011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a780088069e029201a780858069e08a201a7811e8069e04fa01a782748069e0d6601a780e98069e032e01a782eb8069e109601a780d28069e092201a785e68069e01ea01a7820f8069e0c7201a7824e8069e094201a7830e8069e0bca01a7814a8069e031201a784e482312032f019900cbc06ac032f05b500cbc211c032f026b05f0402661a4a0099828180266119e0099811e8026604fa00998153802660142009982cc802660b3a0099828e8026604d600998276802660d4e0099861a8026609d200998423802661986009980ce802660b5e00998462802660132019780cb81aa2024300110090c09c402430d250090c0a94024305010090c0a7c024300690090c000c024300d90090c043c024305c50090c297c024301110090c11a4024301690090c0424024302770090c140c0243023d0090c09f4024302a70090c0a6c024302050090c115c024301ff0090c116c0243058d0090c1fe402430a790090c2e3402430a770090c1854024303870090c14740243072f0090c13b4024304e90090c145c0243052f0090c155c0243012100d3c1f7c034f041f00d3c3464034f000700d3c069c0447022302c5c0a740b17083102c5c177c0b1704350352414be0546052f811e814be053e052f8244814be0332052f80d5814be0b5a052f8423814be0b7e052f85f7814be094a052f81508215a0a2f07f9028bc14740a2f04ed028bc13a40a2f00f3028bc16340a2f02a7028bc0a940a2f01ff028bc17140a2f0501028bc297c0a2f029f028bc140c0a2f04c5028bc155c0a2f0c95028bc25a40a2f0c79028bc211c0a2f0279028bc1acc0a2f0cc3028bc1244147904c5824482e02040b00110102c09c4040b0d250102c0a94040b05010102c0a7c040b00690102c000c040b00d90102c043c040b05c50102c297c040b01110102c11a4040b01490102c041c040b010b0102c09dc040b05030102c08f4040b027d0102c27ac040b02a70102c0a6c040b05cf0102c13bc040b04eb0102c233c040b02050262c1474098b04f30262c0284098b07d70262c1ad4098b000d0262c03cc098b04e90262c148c098b001f0262c10ac098b04c5028bc175c0a2f0b73028bc197c0a2f0007028bc1e6c0a4104c582ae813160db604c5827581316033204c580d5813160b6a04c5813581316151604c584a281316129a04c582908131608260b6a8215c34940857051d0215c1f9c085707270215c14040857055d0215c216c0857001f0215c03cc085708670215c1cbc085702a70215c140c085707f50215c1554085708c30215c0a940857029f0215c11a4085701490215c046c085701070215c1144085709eb0215c173c085704ef0215c259408570cf50215c1484085702790215c0914085709ed0215c301c08570c4d0215c16f4085707cb0215c0a5408570d1b0215c04dc0b75020580088081604e20205869280816054a0205828080816053e020580348081600060205806c80816021e020582e28081614be020580888081608d2020580848081604ee0205828180816047a0205813e80816053602058276808160d4e0205827480816001a020580508145a001b0a2b0006c140c001b08cf0006c0a94001b05010006c0a7c001b05c50006c297c001b04690006c05a4001b01190006c042c001b04510006c08f4001b01210006c0664001b01ab0006c049c001b05b50006c211c001b058b0006c2e24001b026b0006c10a4001b01010006c1904001b0bef0006c2404001b00f30006c14ec001b000d0102c110c040b0881062840486053e01218234804860292012180848048608a2012182eb804861096012180d28048601ea0121820f804861a320121831c8048619a60121845b804860c3a0121813380486087e0121851f804860bb2012180038048608560121809081312024f08cf0093c1144024f02a30093c08f4024f0bb70093c0664024f02050093c211c024f05b50093c10a4024f01010093c1904024f0bef0093c09ac024f053b0093c252c024f080f0093c2514024f04430093c14bc024f012702154145e0a06051784678145e04fa051781538145e054a051782e28145e0b3a051781338145e00ee051780fe8145e1712051780798145e0a2e05f583b5817d6000e05d8828bc233c0a2f027d028bc16640a2f0a09028bc20fc0a2f039b028bc02640b5d00778281801de13d600778153801de0aaa0a148008c3494002302a50008c14040023029f0008c01a4002300030008c03640023010f0008c171400230a5f0008c0444002304690008c041c002302770008c09f4002305030008c0a9c002305f50008c15840023087f0008c02c40023072f0008c18640023051d0008c1fd4002300a10008c1fe40023029f0008c11a4002301690008c24b4002300fd0008c041c002304510008c173c002304ef0008c13ac002307250008c20f4002307230008c09f400230011003bc007c00ef0077028bc23240a2f0637028bc02140a2f0bb1028bc24fc0a2f0515028bc2edc0a2d00778393801de0aba0077842d801de053e00778234801de023600778083801de021600778228801de05460077811e801de04fa0077837e801de0e220077803b818be0c5e06778171819de01ea0677820f819de1a32067783ac819de053a0677821f819de10ae06778396819de0e5606778150819de019e067a8317c233c0c5f0bb70317c06640c5f02ff0317c16d40c5f026b05f04071e09d201c783588071e145606fc8008c173c002305230008c18d4002301f70008c086c002304e90008c1bcc002306fb0008c002c002306170008c035c002300170008c0044038f06d100e3c170c038f084700e3c141c038f042300e3c0a84038f01a500e3c16f4038f01c703fb4186610fe0619828081866054a0619827681866120e06198274818660d620619851581bca0beb0d2502fac0a940beb050102fac0a7c0beb006902fac000c0beb00d902fac043c0beb05c502fac297c0beb011102fac11a40beb014902fac0a9c0beb05f5030cc07fc0c330b8d030cc19a406a5) (ReplayFast.packedGroup 3 0x7270102c1404040b055d0102c173c040b02770102c148c040b085b0102c01a4040b00030102c043c040b05c50102c297c040b02a50102c02c4040b072f0102c0264040b08cf0102c21fc040b02830102c0a7c040b00d90102c11a4040b011b0102c041c040b010b0102c0a8c040b023d0102c09f4040b09eb0102c28ac040b01970102c1c44040b05d70102c212c040b02790102c107c040b0d190102c2f34040b05b10102c0a74040b0a7f0102c12dc10ad01a780348069e000601a780878069e1a4a01a782e28069e0a0201a7852f8069e04ee01a780908069e022201a781538069e054a01a780588069e0e5e01a7804c8069e0a0601a784678069e053e01a7806c8069e08d201a780b48069e125a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99813b802660a060099811e802660b9e0099827780266013201a780d38081609da0205828e808160fea0205835b80816040a022382908088e03a6022383b88088e179a05d68102c0044040b0d250102c0484040b04bf0102c069c040b04ed0102c1474040b06b70102c0904040b02a70102c140c040b07f50102c1554040b05610102c0444040b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x99815380266054a009980908026601620099839780266053e009980348026600060099806c802660b8a0099852f8026608d2009980b480266125a0099825f802660022) (ReplayFast.packedGroup 0 0x998692802660a020099808880266021e))))))
def a7 : List (Nat × Nat) := [(6,0x358974038a0ff070030017c0a104f824010808003e81e40e006102600a0040011), (8,0x3c41c80e006002a012008003e81e407e011), (59,0xe283c41c80d405f028013e084), (76,0x3c41c80e0060024010808003e81e407e011), (144,0x3c41c80e0060024010007d03c813007e011), (147,0x17402f811c07f83801a80cf06002f814209f04c821010007d03c81c00c20500260114040011), (203,0x17402380de05f028413e099047018409a011), (227,0x6b12fc044015005002680bc040011), (533,0x1ac4c6a5d12aa03c41c80cd06002a410808003e81e40c205002480bc040011), (610,0x7141f00e00548280132085), (663,0xba017c07f83801a80cf064030017c0a9050827c13209404401f40f2061), (780,0xd626340e2844015c0a80480134040011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2630034c16bc00d3028d0034c294c1491001182e2800461a4a0011838b800460fd20011831d800460a020011819680046160e0011800e800460ffe001183fd800460fe6001181ec8004613d2001182788004609ea0011829a800460a360011852f80046000600118036800460546001181db800460e1200118008801a6022200698100801a600d2009781698025e0b460097842d8025e012e0121804c804860cbe03748088c004402230d250088c0a9c022302a50088c0edc022301f90088c1c5c022305c50088c1c24022304f70088c13cc0223051d0088c13b4022304e90088c1fa40223063b0088c14040223032d0088c2c1c0223001d0088c1ffc022307fb0088c1fcc022303d90088c27a4022305030088c2c0c022304f10088c13d4022305350088c146c02230a5f0088c000c0223006d0088c27ac022300750088c0b4c0223085b0088c025c022300990088c0dd4022309ed0088c301c022305e30088c1f2c0223010f0088c197c022302f30088c2c2c022300cb06114043e08e2010f80e98043e0912010f83358321a01330083004cc259401330079058b4025e05a60097838b8025e09ee009782798025e0a3a009781ec8025e13d2009782e28025e09e20097827a8025e0a6a0097828d8025e06be009784838025e12ce0097803c82c6200eb05c5003ac13c400eb04f5003ac14d400eb051b003ac0f6400eb02a3003ac07ac00eb01e5003ac0e7400eb03ad003ac108c00eb0997003ac102400eb008d003ac025400eb013f003ac057400eb097b003ac2b6400eb0ac70451401a61a4a00698153801a6054a006980fc801a60e2e0069827b801a609e60069828e801a60b8a006983f4801a60c7600698278801a609ea006983ee801a60a1a00698281801a613ce00698280801a6160e0069800e801a60ffe006983fd801a60fe600698357801a6000600698036801a605460069814f801a6040200698034801d605e6007583ef801d601ee0075847f801d6000e007583db801d614de00758354801d604ce00758011801d60a3200758125801d609ca007582ef801d608ca086c8034c0f6400d309e90034c171400d304f10034c13d400d305350034c146c00d302d30034c216c00d3001d0034c114400d300750034c17c400d3047d0034c122400d10011869280046054e0011815280046076e001180fc800460e2e001182e2800460e120011827b8004609e60011828e8004609da00118274800460fd20011831d8004609e20011827a800460fba00118286800460a06001184f3800460ffe001183fd800460fe600118196800460006001180368004608a20011814f800460a02001181368004613ba00118026800460ed2001182378004600ea0011857b8004602ae001180088025e06ea009784818025e06be009780f58025e03ca009782038025e073a009781d68025e0e9a0097855f8228a00eb046f003ac007400eb03d9003ac27a400eb05c5003ac13c400eb04f5003ac14d400eb051b003ac114400eb029f003ac0b4c00eb085b003ac01a400eb0489003ac197c00eb0a37003ac0dd400eb0185003ac020c00eb0b17003ac231400eb0097003ac062c00eb0937003ac1b9400eb06a1003ac0eb400eb006704ec401a605a60069838b801a609ee00698279801a60a3a006981ec801a613d2006982e2801a609e20069827a801a60a6a0069828d801a606be00698483801a6083a0069808f801a600120069858c801a615a6006980a0801a60f9e0069830e801a605120a6c8008c1c5c00230d250008c1714002307090008c0edc002304f70008c13cc0023051d0008c13b4002307ff0008c1fcc002307dd0008c0f64002309e90008c140c00230b030008c13c4002304f50008c14d40023051b0008c000c0023006d0008c11440023029f0008c3084002308c70008c27ec002302750008c0dd4002309030008c0d7c0023039d0008c109c002304070008c1d340023090b0008c228c002305890008c01d40023015f0008c2b6c0c51000386928000e0a06000382808000e054e000381528000e04fa000380348000e00060011806c80046021e00118008802660c9a00998279802660fea009983fc8026610ce0099845e8026601420099827b80266119e00998397802660aba0099836d8026601020099827d8026604b609468040c1934010304f30040c13dc0103023d0040c0a7c010302a30040c1144010304690040c042c010301090040c0524010301690040c0204013307d7004cc03f4013300990088c0aac022300f50088c107c02230d190088c18740223029d0088c10fc022308570088c1cac022302a102e14026601fa009980cc802660356009982da80266055a009981358026608520099836882402010304510040c08f4010300f30040c0204013302ab004cc175c0133041f004cc06940133061d004cc18e4013300c7004cc099c1061008180798020608a2008183268020609e60081827b802060332008180d5802060b6a008181568020604d600818214802060202008185f780206129a0081829d80206082600818221802061102061c8008c3494002300690008c000c002300d90008c09f4002305030008c04440023055d0008c1b6c002300110040c004c010304fb0040c096c0103008104a34004604ee00118088800460e4e001182ae800461a4a001182e2800460a020011852f80046021e001180348004600060011806c8004604fa0011814f800460a060011815380046054a001182348004602d2001180088026602420099814180266097e009982b08026601fa00998496802660a220099804c8081608ae0205822d808160b1a020583fc8081614f2020581b7808160a3a020580e98081609da0205827480816034e02058297808160bae020580d28081609220205864680816147a0205823a808160fe20a5480d3c1fe4034f051d00d3c13b4034f04e900d3c1634034f029f00d3c140c034f050100d3c0a9c034f02a500d3c1714034f04c500d3c155c034f0c9500d3c211c034f0cc300d3c12441479) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x46f0034c09b400d30d250034c004400d302830034c153c00d305c50034c1fa400d3063b0034c1ffc00d307fb0034c1fcc00d307dd0034c0f6400d309e90034c13c400d304f50034c14d400d3051b0034c1abc00d300030034c01b400d305010034c0a9400d302d30034c216c00d300690047c1dc4011f08e10047c0dd4011f06670047c0a24011f02330047c020c011f00190047c2c5c011f05190047c01fc011f01410047c1e54011f0a670047c1aa4011f042502d7401a605a60069838b801a609ee00698279801a60a3a0069831d801a607b2006984f4801a60b8a00698278801a609ea0069829a801a60a3600698228801a606be00698483801a616320069803e801a600fe00698047801a60282006980b1801a61912006981ba801a60b2e006981ce801a60f9e0069847d801a612fe006984be81ba2000307170000c13dc000304f30000c1474000304ed0000c13a40003032d0000c0134000307690000c27740003026d0000c0a0c000305c50000c3494000307e90000c18ec000305010000c0074000307ff0000c1fec000307f30000c1f74000305030000c2c0c000304f10000c13d4000305350000c146c000303d90000c297c000300030000c01b4000304510000c0a8c0003029f0000c0a9c000301570000c30840003035f0000c0dd4000309030000c199c000304270000c101c0003024f0000c000400d309430034c200400d3039d0034c058400d307150034c1d3400d30ad90034c14ec00d3) (ReplayFast.packedGroup 1 0xd309dd0034c1c5c00d304f70034c13cc00d3051d0034c13b400d304e90034c0cb400d3004d0034c1da400d3))))
def a8 : List (Nat × Nat) := [(0,0x3c41c80e006f030017c0af04f02401000790300134042011), (1,0x7883901c00c004802000f203f), (8,0x7f83c41c80e0060027812008003c8180098011), (52,0xff07883901c00c0057027812008003c8180042011), (58,0x55407f83801800bf05782000fa07903201800bc03e010007c01c004), (64,0x7f838019e0c506002f814209f048023810007d03c81840bc0500278114040010), (76,0x1d58e0655404201b80c805002480f805e02d010007c022004), (135,0x35819741e20c805b82b4152099), (211,0xe283fc1c00cc06002c015c0ad054828013e08503e81e40c2020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14900afc045402bf010d00afc1c9402bf072300afc0a9c02bf001d00afc2c1c02bf060500afc1e5c02bf015f0102c02d4040b00b70102c219c040b051d0102c16bc040b06a90102c108c040b04090102c00dc040b00270102c1914040b068b0102c25ec1351015f81528057e0a02015f814f8057e08d2015f80a48057e021a015f82288057e02ae015f82748057e1456015f80af808160d52020581cb808160a3a0205868d80816006e02058461808160052054680afc140402bf092100afc273c02bf002700afc1b4c02bf05af00afc26c402bf08c302a34055e0b9e015782768055e0a4a015784e7816f202830b1500a0c26ec072d012181cc804860ee2036a8066c0444019b00010066c3494019b05c50066c1404019b0a5f0066c000c019b006d0066c0a9c019b02a50066c173c019b04ef0066c13ac019b026d0066c2774019b00510066c23cc019b0a170066c13a4019b046f0066c13b4019b051d0066c1fd4019b07f90066c219c019b050f0066c1cbc019b00cd0090c09940243007d0090c192c0243031d0090c03940243008502b2401f61a4a007d8274801f609da007d828e801f60fce007d8393801f60a02007d82ae801f610b6007d8308801f61186007d837d801f610ce007d8397801f60ff2007d83fa801f6054e007d8152801f60506007d8430801f600fa012183b880486063e0121804180486125a012180b181baa00fb00fd003ec184400fb0727003ec157400fb029f003ec0c7400fb00e5003ec021400fb0917003ec165c00fb007d0090c044c024301410090c058c024303230090c23ec024306230090c25f410c500cd8692803360a0200cd82748033609da00cd828e8033610ce00cd8397803360fea00cd8287803360ff200cd8237803360b8a00cd852f803360a0600cd815380336054a00cd80f58033603ca00cd819280336019a01218194804860c960121857b80392019b03230066c1404019b04e90066c13b4019b051d0066c219c019b072f0066c1fd4019b046f0066c1714019b0a5f0066c1144019b02a30066c0a9c019b02a50066c0a0c019b00fd0066c2184019b0c2b0066c2be4019b06a50066c1b4c019b00e50066c126c019b07930066c0334024301550090c19f4024304910090c16dc0243026b02f340446000201118692804460b8a011182808044614be011180018044600da011182818044609e20111827a8044609ee011183f48044609e60111828e8044609da011182748044610920111847980446003a011185838044600220111835380446012e011182858044616560111808680446008a0111804180446120a01118359804460cbe011184f680446108e0111852d816ba012f06a7004bc1404012f04ed004bc13a4012f0849004bc2c1c012f001d004bc0a9c012f0503004bc1fcc012f07dd004bc1554012f09eb004bc0a0c012f00fd004bc221c012f0809004bc1364012f06b3004bc0434012f0607004bc0114012f0279004bc2414012f0241004bc11c4012f0771004bc2014012f09bb004bc2a6c0d510045808980116020e00458086801160a020045842480116003a0045852f801160bf6004582ff8011613ae0bb48008c13dc002304f30008c1474002304ed0008c13a4002305c50008c1fa4002307ff0008c1fec002304510008c1404002302a50008c13c4002304f50008c07ac002301e50008c1aa4002305af0008c108c002307bf0008c1024002300110022c2cac008b010d0022c0454008b01170022c0524008b0ba50022c25ec008b0c850022c27341549001182048004608a2001183df8004608460011807e8004613060011826c800461856001182278004602a60011808a8004602920011834d8004613d2001184bd814e200030d250000c1714000305010000c297c000300030000c01b4000302a30000c140c000309eb0000c13c4000304f50000c14d4000303d90000c146c000307170000c2c0c0003032d0000c27a4000307fb0000c1ffc000307e90000c007400030b070000c18ec000300110000c0a0c0003054f0000c0004008b00970022c0804008b02d30022c216c008b00690022c0114022303750088c0904022301d30088c11c4022307710088c2014022302f30088c278402230a9b0088c0a4c0223039d0088c21cc0223013f0088c0574022307370088c25f40dd1009786928025e0506009782a78025e0b8a0097838b8025e0fd20097831d8025e0a02009785838025e003a009783ff8025e0ff6009783f98025e0fba009781ec8025e13d2009782818025e1606009782788025e09ea0097829a8025e0a360097852f8025e0006009780368025e13d6009781538025e00ea009781698025e10b6009780228025e0482009780348025e06ea009780e98025e08e2009786378025e0ee2009784028025e04b2009781798025e13c20097854d8025e0526009783388025e073a009781378025e10e6009783ae8025e02ba009784be824ea00d307ff0034c140400d3085b0034c1fec00d300830034c34b400d30079058b4011605a60045838b8011609ee00458279801160a3a004581ec8011613d2004582e28011609e20045827a801160a6a0045828d8011606be00458483801160dfa0045803c82c6200030d250000c0044000302830000c153c000307170000c13dc000304f30000c1474000304ed0000c13a4000305030000c1714000307dd0000c279c000307ff0000c1fcc000303d90000c27a40003032d0000c13c4000304f50000c14d40003051b0000c000c0003006d0000c0a7c000302a70000c09b4000309dd0000c0134000307690000c01a4000301570000c0004008b035f0022c07ac008b01e50022c1074008b039d0022c0eb4008b04230022c1024008b008f0022c0dd4008b0afb0022c0964008b005d0022c228c008b07cb0022c2734008b0c1f0022c19c4008b01650022c059c008b026f0022c022c008b0045034b40176083a005d802e8025e0e7a0097809c8025e028608028047c1144011f04070047c021c011f05850047c1d340a71) (ReplayFast.packedGroup 3 0x1c781538071e016201c7843f8071e097e01c780a48071e022a01c780838071e021a01c783938071e0a0601c784f58071e0b9e01c781028071e0a4a01c781c08071e073201c781b58071e09d201c780e38088e0452022382c68088e0482022383b88088e100a022385a88088e0a120223849981b4a040b07270102c1574040b09210102c2cf4040b06d30102c1034040b097b04be40796054a01e5828080796053e01e582e28079614be01e582348079602d201e580a4807960e4a01e582288079603d601e580f28081602be0205841c808160646020581928081609d202058490808160f2602058276808161126051c80afc0a9402bf050100afc0a7c02bf05c500afc297c02bf046900afc05a402bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb070102c0074040b06050102c05a4040b01490102c041c040b04510102c13c4040b04f50102c1864040b051d0102c16f4040b07f50102c108c040b00370102c346c040b0b3f0102c00a4040b041d0102c18dc0a8d01c782ae8071e1a4a01c782b08071e0a2201c781528071e0a0201c7814f8071e0b8a01c7852f8071e08d201c780b48071e125a) (ReplayFast.packedGroup 1 0x102c0a9c040b02a50102c02c4040b087f0102c1404040b029f0102c1714040b0a5f0102c11a4040b010d0102c1e5c040b))))
def a9 : List (Nat × Nat) := [(0,0x3fc1e20e4070030013c09004001e40c0011), (8,0x35807141fe0c005f82bc10007d03c81840bc05001f008003e011), (34,0x1974ba01c50b0838013c03e01800bc040011), (46,0xb604001f40f206701f00ec06e029), (52,0x3ab1c0cd6065d2aa071407c02f016808003e011), (62,0x1ac4ba20f1072030014009e04e826410007d03c81840a004d01f00bc03c011), (71,0x1d58e0608003e81e40c803b01b80b4052011), (75,0x6b032e98d038a0f1072038015c09e04001f40f206102680f8040011), (102,0x7f83c41c80e006002fc13c09004001e4042011), (136,0x35803fc1e20e4070030017e09e04802000f2011), (144,0x78830016c0a904c812006c02c), (160,0xd625d008f03001740b604f02600a804f01f008002e00e), (171,0x1ac4bf211e06002e816c054027808003e00e), (175,0xd621c507003001740b604001f40f206101f008003e011), (227,0x6b107883901c00c005b02b813c08003e81e40c204d01f0080036011), (242,0x1ac438a0ff070030017e0af04f02000fa07903080f8040011), (258,0x6b10e283801800ba05702a012008003e81e40c204d01f008003e011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1118242804461a4a011182c1804460ac20111828880446050601118281804460a02011180888073e141a01cf83f88073e08e601cf810d8073e0fee01cf80ec8073e10b601cf81398073e04de08a08088c27ac0223024b0088c15a40223036d0088c0924022302290088c09040223080504f04039601fa00e58280803960b8a00e5858380396003a00e5815280396053e00e5852f8039608d200e58086803960c0a00e581358039602d200e58083803960e4e00e5830c80396040a00e5828e803960fe200e58239803960ff200e5852a8039609160620803ec349400fb02a5003ec140400fb029f003ec171400fb0a5f003ec11a400fb0149003ec043400fb02a7003ec137400fb025f003ec07fc00fb058d003ec1fe400fb01cf003ec29dc00fb051d003ec074400fb072f003ec13b400fb0bd5003ec13a400fb06a9003ec28ac00fb0277042440146012e0051806680146000200518692801460b8a005182808014614be005180018014600da0051815380146054a005182e78014609de005182758014604da005184ee8014600a2007d8479801f6142e007d8274801f608de007d8276801f60a3a007d83fa801f60ff2007d8433801f60a1e007d8397801f60222007d8132801f600fa00e5832580396063a00e5807280806010a05648088c3494022304e90088c13b40223051d0088c1fe4022305030088c27ac022302a70088c0a94022304610088c231c0223048f0088c27d4100d009780668025e0002009780018025e00da009781518025e1a4a009782818025e0a02009782e28025e09e20097827a8025e09ee009783f48025e09e60097828e8025e09da009782748025e1092009784798025e003a009785838025e04020097804b804460d4e011182858044616560111802280446021a0111804180446120a011183598044613da0111832f804460b5e011185868211a019b00010066c3494019b05c50066c1404019b0a5f0066c000c019b006d0066c0a7c019b05030066c27ac019b02a70066c0a94019b05cf0066c13bc019b01110066c1574019b07250066c1c9c019b00cd0103c11a4040f01070103c044c040f011b0103c05a4040f01e50103c081c04b30839012cc184404b30265012cc13a404b3056b012cc13b404b303f7012cc147404b307f5012cc1f9c04b307f9012cc219c04b30511012cc216c04b30555012cc1cbc04b30d33012cc245c04b30cf5012cc329c04b3031d012cc33c404b3031f012cc096404b70255012dc0a0c04b700fd012dc218404b70241012dc2eb404b70805012dc0a6404b709e1012dc142404b705c3012dc19c404b7044b012dc09bc1141020786928081e0006020780368081e0002020780888081e019a020780f28081e054a020782808081e053e020782e28081e14be020782348081e020e020780868081e054e0207800e8081e0f2e0207812d8081e07ee0207810380fe6050a03f9807880fe6015a03f9821880fe610ce03f985c680fe60a3a03f9827680fe60d4e03f9827480fe6008a03f9851580fe6010603f9848280fe60d6603f981fc8109603c2042582d78109619060425842f810961892084a81fcc13b407f304e901fcc140c07f302a701fcc178c07f306a901fcc2e3c1375020786928081e054a020782e28081e0a020207852f8081e053e020782348081e020e0207800e8081e07ee020780868081e0f2e020785838081e0c0a020780f28081e02d2020780a48081e08a2020781538081e09e20207827a8081e0b9e020782778081e07f2020780f08081e0232020782748081e09da020782918081e0a3a020782de8081e09e6020783eb8081e161a0207868d8081e04460207835a8081e01e60207862d8081e086a020783098081e0a3e020782dd8081e0cbe020784408081e0e720520808cc3494023302a5008cc171402330501008cc297c0233029f008cc11a402330107008cc0074023303f7008cc043402330797008cc2c1c02330605008cc0524023301190103c042c040f055d0103c1b6c040f07270103c1c94040f04510103c140c040f02a70103c28ac040f08410103c088c040f05af0103c16f4040f03830103c1fd4040f07e70103c1fe4040f07d70103c13b4040f00450103c216c040f00990103c2414040f0207035940fe61a4a03f9815280fe60b8a03f9828080fe614be03f9814f80fe608d203f9808380fe6003a03f981fb80fe6081a05e281fbc0fe407ef03f7030b410361a4a040d828081036054a040d814f810360b8a040d852f8103608d2040d8086810360f2e040d858381036003a040d80b4810360292040d828181036054e040d82e78103609de040d82758103609e2040d827a8103604ea040d82068109609d204258276810960a4a0425828e810960836042580128109604ee042583fa810960ff20425859f8109616e6042585c781096084e05208206c09d4081b05010206c1714081b0b070206c0524081b010d0206c140c081b05cf0206c28ac081b02770206c1494081b03810206c0e6c081b00450206c27b4081b00830359409de124202778592809de136206d2813ac052404eb02a7013ac0a9404eb05cf013ac13bc04eb04ab013ac09d404ef04e9013bc147c04ef04ed013bc19a404ef07d7028e409d6021a02758280809d6054e02758152809d60b8a02758515809d6008a02758042809d606aa027581a9809d603fe098c812dc349404b70501012dc000404b70003012dc0a9404b7029f012dc044404b705c5012dc297c04b7006d012dc033404b70469012dc043404b70797012dc2c1c04b7001d012dc181404b701e5012dc05a404b70451012dc140c04b702a7012dc173c04b704ef012dc0a0c04b704bf012dc21fc04b700b1012dc03f404b7092d012dc071c04b701e1012dc076c04b70205012dc092c04b70423012dc088c04b7053b012dc1f8c04b70a2b012dc18fc04b70299012dc148404b7058d05d64092e13d6024b82b48092e06da024b81148092e0482024b83c88092e100a09e08111c00dc04470d1b0111c00a40a8d) (ReplayFast.packedGroup 3 0xe58133803960a0600e5808c80396008a00e582398039604f200e5804180396010a00e581818039606a600e5812280396129200e5811380396158600e584f080396096600e5825a821b2017f0d25005fc1404017f0001005fc000c017f02a5005fc0a7c017f0097005fc1714017f0a5f005fc01b4017f0051005fc11a4017f010d005fc1e5c017f0267005fc2c1c017f001d005fc1814017f026b005fc041c017f03f7005fc0334017f007d005fc05a4017f011b005fc044c017f0727005fc1574017f0451005fc1584017f00fd005fc24b4017f01c7005fc1444017f00e5005fc0444017f0423005fc307c017f0d1b005fc088c017f053b005fc14e4017f00bf0096c18d4025b00d30096c04b401c5))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5010072c0a7c01cb05c50072c297c01cb04690072c052401cb02a70072c173c01cb04ef0072c0394022304e90088c147c022304ed0088c19a4022307d7028e403961a4a00e58152803960a0200e5814f803960b8a00e5852f8039608d200e5803e80396020e00e5800e8039607ee00e5813a803960b0600e580a480396095600e58086803960f2e) (ReplayFast.packedGroup 0 0x1cb0d250072c0a9401cb))))
def a10 : List (Nat × Nat) := [(40,0x3fc1e20e4070030013c09004001e4042011), (62,0x35883fc1e20e4070030017c0af04f02000fa07903080f8040011), (75,0x1ac01fe0f1072038018009e04802000f2011), (95,0xff07883901c00c004f024010007902a013403e011), (102,0x3fc1e20e4070030017e09e04802000f2011), (114,0x1ac41fe0f107203801800be054027810007d03c81840a804c01f008003e011), (140,0x1ac4ba00f107203801800ba057027810007d03c81840a804c01f008003e011), (273,0x1ac4aa808003e81d00c2054028013c07602000f806c02e004), (315,0x1ac4aa817808f01f40f206102f015009e03e01b808003e004), (507,0x4400a0045010004401c005), (518,0x35883c41c80e006002ec16c0ae04f02000fa079030815009803e010007c022004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e30056c07a4015b03ad0056c26040739009786928025e0b8a009782818025e00020097838b8025e13d6009781368025e170a009783fd8025e0a02009783f48025e0c760097837d8025e0ffe009783f98025e0fba009781ec8025e13d2009782788025e09ea0097829a8025e0a36009780018025e00da009780f68025e1626009780f78025e073a009781d68025e05a6009782048025e08460097842d8025e001e0097803e8025e076e009783848025e00fe009781ba8025e0106009786298025e18f608a2803fc171400ff0717003fc1ffc00ff03d9003fc27a400ff0501003fc13c400ff04f5003fc14d400ff051b003fc216c00ff03ad003fc1fa400ff063b003fc1fec00ff07f3003fc140c00ff0b03003fc27ac00ff01d3003fc197c00ff0245003fc301c00ff030f003fc2b0c00ff07cb003fc2da400ff0295003fc017c00ff00bd003fc04e40d05007d82e2801f60e2e007d83ff801f607b2007d84f4801f60a02007d8278801f609ea007d829a801f60a36007d8169801f610b6007d827b801f609e6007d828e801f609da007d8274801f60ff6007d83f4801f60c76007d837d801f60fe6007d83ee801f60506007d82a7801f600fa007f81ba801fe0e3a007f8041801fe1612007f803f82efa00fb0503003ec279400fb01d3003ec1dc400fb0bcd041b4003e0b8a000f838b8003e0ffe000f81ec8003e13d2000f82808003e09e2000f827a8003e0a6a000f828d8003e05a6000f842d8003e073a000f827b8003e09e6000f828e8003e06be000f84838003e00ba000f86298228a00030d250000c1714000305010000c297c000300030000c01b4000304510000c0a8c0003029f0000c140c000302a70000c13c4000304f50000c14d4000300010007c345c001f05d30007c0f7c001f03d90007c146c001f07170007c2c0c001f032d0007c27a4001f04f70007c1f74001f07f30007c1fec001f07ff0007c1fa4001f01050007c0074001f05310007c13cc001f0b4f0007c1474001f01730007c05e4001f017f0007c0604001f04ed0007c13a4001f00510007c2de4001f035f0007c1074001f000f003ec181c00fb0647003ec190c00fb0b43003ec1ba400fb03fd003ec10e401c5000f86928003e0006000f80008003e1a2e000f814f8003e00da000f81518003e0ba6000f82808003e065a000f800e8003e07be000f82e28003e09e2000f827a8003e0a6a000f828d8003e0e2e000f83ff8003e07b2000f84f48003e0a62000f83f48003e169e000f80bc8003e00a2000f827b8003e09e6000f828e8003e09da000f82748003e020a000f81368003e13ba000f80268003e001e07688028c1c5c00a304f70028c13cc00a3051d0028c171400a307e90028c18ec00a307ff0028c1fec00a307f30028c1f7400a303d90028c27a400a305030028c2c0c00a304f10028c13d400a305350028c146c00a302a70028c0b4c00a30ceb0028c245c00a30b090028c0d7c00a30c6f01ba4003e0006000f80368003e0b8a000f86928003e0e2e000f83ff8003e0a02000f82788003e09ea000f83f48003e169e000f80c08003e0fe6000f83ee8003e0a06000f85818003e08a2000f84f58003e054e000f85bc8003e001e0051864f801460cf2005181ce80146052a07348000c3494000305c50000c140400030a5f0000c000c0003006d0000c0a7c000305030000c27ac000302a70000c0a94000300010028c033400a300970028c157400a307250028c1c9c00a30051003ec11a400fb0107003ec044c00fb0169003ec01f4015b00ad0058c20e4016306110058c0994016304e90058c15ac016304ed0058c0fdc0163051d0058c1fd4016307e70058c1fe4016308670058c14440163085b0058c155401630ca70058c34cc016309170058c0c7c0163031d0058c0954016304710058c0a0c016308610058c0904016307710058c2014016302e10058c2a6c016305090058c107c01630d190058c0c8c016309330058c04ec0da500ad8001802b600da00ad8000802b6019a00ad804b802b600a200ad803e802b61a4a00ad8152802b60a0200ad814f802b60b8a00ad852f802b608d200ad8083802b6021a00ad82ae802b60b0e00ad8153802b6003a00ad81fb802b6017e00ad8142802b6085a00ad8078802b6016200ad805680396086200e582198039610ce00e585c6803960a3a00e58276803960d4e00e5827480396008a00e5851580396010600e58482803960d6600e5807280446111e011182d78044619060111842f804461892084a8072c13b401cb04e90072c349401cb05010072c171401cb0b070072c297c01cb05030072c0a9c01cb06a90072c057c01cb0b8f064e402fe1a4a00bf8280802fe0b8a00bf8583802fe000600bf8036802fe000200bf8066802fe012e00bf8028802fe00fa00bf82e7802fe09de00bf8275802fe0e4a00bf841e802fe0e4600bf852f802fe0a0600bf8153802fe054a00bf805f8039601ca011180888046609d201198276804660a460119828e8046609e6011983fa804660ff2011983eb804660d6a011982aa80466085601198464804660232011b82c18046e0236012d82de804b602a2012d84f6804b60a2a012d8290804b601060968808dc03cc0237029f008dc11a40237010d008dc1e5c0237001d008dc052402370107008dc1144023705c5008dc13c4023704f5008dc173c023704ef008dc2c3402370d1b008dc184c02370435008dc197c023705bb008dc1484023700c703cd404661a4a01198152804660b8a011982808046614be0119814f8046608d20119808380466003a011981fb80466021a011982068055a022300e50088c3494022305010088c0a940223029f0088c171402230a5f0088c11a40223010d0088c1e5c022302670088c2c1c0223001d0088c18140223026b0088c041c022303f70088c01f4022301490088c28ac022301190088c09dc0223040d0088c1214022304730088c0764022301b90088c27bc022302530088c2d4c02230a550088c07240223048d0088c2c841189) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf82808003e0fd2000f831d8003e0df6000f82818003e0002000f83ee8003e13ca000f83ff8003e0fe6000f81ec8003e13d2000f85818003e09e2000f827a8003e0a6a000f828d8003e0006000f80368003e13d6000f81538003e015a000f81698003e10b6000f805f8003e06ea000f800780166142a0059802c801fe03a6007f85e6801fe061e007f82eb801fe0852007f83b8801fe171e007f81dd801fe092a007f8087801fe00fe039c8007c0b4c001f05c50007c13c4001f04f50007c14d4001f051b0007c3494001f07170007c1ffc001f05110007c1fcc001f07dd0007c0f64001f09e90007c140c001f0b030007c000c001f006d0007c0a9c001f01ed0007c079c001f039d0007c0eb4001f04230007c003c019b00b10066c0eec019b007f024a402fe0e2e00bf83fd802fe0a0200bf837d802fe0ffe00bf8041802fe1a5a00bf803c82c22016302410058c140c016309eb0058c0a9c01630bad0058c201401630a930058c14240163016704a0402b61a4a00ad8281802b60b8a00ad838b802b60fe600ad8467802b6000600ad8036802b603de0220804bc1714012f0d25004bc1c5c012f07fb004bc1404012f07e9004bc18ec012f06fb004bc1ffc012f03d9004bc27a4012f04f1004bc13d4012f0535004bc146c012f0001004bc000c012f006d004bc0a8c012f029f004bc140c012f09eb004bc09b4012f0b85004bc025c015b05d30056c0f7c015b05310056c2d3c015b01790056c0144015b) (ReplayFast.packedGroup 0 0x3e012e000f82e28003e1a4a000f838b8003e0ff6))))
def a11 : List (Nat × Nat) := [(0,0xf1072038018009e04802000f2011), (7,0x1fe0f1072038018009004001e40c0011), (40,0x38a12e08003c41c80e006002b812006e03000f802200e), (62,0x7141e20e4070030015c0a904f81f40c004d01f00ec042011), (75,0x1e20e4070030012008003c8180042011), (88,0x75639687141e20e406a03401920ad054821010007d03c80ec06e02f), (95,0x1974aa81c507001b80c003e01780b4040011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bb004bc01740705006b8280801ae054e006b8152801ae0b8a006b80fd801ae03fa006b8521801ae158a006b82b3801ae0ad2006b82b6801ae010a0c98802fc003c00bf0d13002fc000400bf01ef002fc079c00bf01ed002fc014c00bf0d25002fc171400bf0501002fc297c00bf0003002fc01b400bf0451002fc13dc00bf07dd002fc13cc00bf051d002fc16bc00bf04ed002fc1a9c00bf06a9002fc241c00bf07cf002fc025c00bf06b1002fc007c00bf041b002fc037c00bf0055002fc03c400bf00f5002fc001400bf0aa70458401560a020055800f80156053e005582818015619ca0055849f8015601c20055803c8189200a70d250029c140c00a700010029c003c00a70d130029c08f400a700030029c01b400a702a30029c0a7c00a7026d0029c015400a70053002fc017c00d700a10035c147400d704ed0035c13a400d7084b0035c211c00d70c170035c233c00d705990035c167400d7019d0035c063c1189005f80078017e00aa005f81368017e053e005f86928017e00d6005f802f804b6098a0556802fc01ac00bf0003002fc01b400bf0451002fc000400bf000f002fc344c00bf00ad002fc1c9c00bf055d002fc079c00bf01ed002fc349400bf026d002fc015400bf0053002fc016400bf05c5002fc140400bf0a5f002fc173c00bf04ef002fc017c025b012d009dc13a402770521009dc13b402770523009dc149402770083009dc1474027705bd009dc007c02770409009dc1f9c0277085b009dc314c02770c7b0453404b60a06012d8467804b603ce012d80f6804b604da012d802a804b600a6012d802c804b6047a012d8153804b6054a012d8425804b6108e012d8237804b615ba012d8462804b6033a012d82cd804b60322012d8058804b6017a012d80fd804b603fa012d83fa804b60ce6012d82b4804b60a3a012d813d804b609da012d838e804b60d66012d8041834a2017b046f005ec2b74017b08c5005ec140c017b08cf005ec08f4017b09eb005ec0a9c017b0555005ec30a4017b0957005ec0854017b0495005ec3184017b02090470402c60a0600b18467802c60a0200b182e7802c60d4e00b1835d802c60a3a00b183fa802c610ce00b18614802c60d4a00b18397802c612ae00b18615802c601fa0386802fc079c00bf01ed002fc349400bf0059002fc140c00bf023d002fc27ac00bf0501002fc0a9c00bf05cf002fc074c00bf0119002fc13a400bf04ed002fc148c00bf0525002fc147400bf05bd002fc1fd400bf07e7002fc155400bf0bcd002fc144400bf085b002fc02c400bf0309002fc125400bf0b4b002fc03cc00bf0c07002fc2b0c00bf07cb002fc0a5400bf005f005ec02f4025b013903dd4046608e2011980f68046603ce011984fc80466054e0119842580466108e01198078804660912011982378046609220119824f8120a00d700030035c01b400d704510035c000400d7000f0035c344c00d700ad0035c079c00d701ed0035c349400d7026d0035c015400d700530035c016400d702a30035c0a7c00d700e50035c212c00d708470035c044400d70c170035404460e4e011182ae804460a020111815380446054a0111808880466025a0119800f80462025b04510096c16f4025b05af0096c0db4025b03570096c241c025b04070096c205c025b0d1d03eb404660e4e011982ae804660a020119815380466054a011982e7804660232012d8276804b60a4a012d828e804b60812012d83f3804b610b6012d808d804b60606012d8041804b618a6012d863d8229a02370727008dc14040237055d008dc216c02370085008dc017402370c5303964046608a2011983588046612060119835980466083a0119820380466102e01198690804661a3a011984bc804660fae051c8088c173c022306a70088c07dc022306bb0088c0e0c0223021b0088c1474022307e70047403960a0200e582e78039609d200e5807280446003e05228035c140c00d708cf0035c079c00d701ed0035c09b400d700550035c014c00d700590035c08f400d702a70035c0a9400d705c50035c28ac00d7084b0035c211c00d70c430035c06a400d7019f0035c067400d708c50035c2b9c00d700f10035c07f400d70ac50035c15b400d705670035c15a400d705070035c021400d704230035c01ac1a5100f18281803c613d600f18153803c60aaa00cc8072c1c9c01cb055d0072c140401cb05cf0072c13bc01cb04e90072c147c01cb04ed0072c148c01cb05250072c021401cb051d0072c16f401cb07e70072c017401cb085b0072c314c0e5900cd846780336047a00cd842580336108e00cd823780336188600cd80cf80336150600cd86148033618c200cd857880336092a00cd810c82bba015b01e70056c07b4015b0d250056c09b4015b00550056c014c015b00590056c140c015b023d0056c27ac015b02a70056c1714015b04f70056c1f74015b07f30056c13cc015b08cf0056c1554015b051d0056c16bc015b04ed0056c13a4015b084b0056c211c015b046f0056c01fc015b00970056c2b74015b0c290056c2314015b09570056c0854015b08090056c3184015b020904704025e09da009783598025e0a02009783538025e003e009781528025e120e009783588025e1312009783848025e080e0d1c803fc11bc00ff08cf003fc08f400ff0c43003fc067c00ff0a83003fc30c400ff0c61003fc086415dd005980f7801660042005980508016609d20059828e813b2001f00010007c3494001f05c50007c1404001f0a5f0007c000c001f006d0007c0a8c001f029f0007c140c001f02a70007c13c4001f04f50007c14d4001f03d90007c146c001f07170007c2c0c001f09e90007c13dc001f07dd0007c1fcc001f07fb0007c1ffc001f07e90007c13cc001f08cf0007c1444001f063b0007c1474001f06fb0007c13b4001f00970007c003c00b305d3002cc0f7c00b30531002cc2d3c00b3016d002cc05e400b30183002cc014400b30221002cc2de400b301e3002cc129c00b303ad002cc2a4c141d) (ReplayFast.packedGroup 3 0xa5f002fc000c00bf006d002fc114400bf029f002fc27ac00bf02a7002fc0a9400bf005f0078c157401e307270078c11a401e301110078c28ac01e3010b0078c044c01e301150078c052401e301690078c01ac01e305550078c04b401e308470078c03c402770269009dc03d40277041f009dc346402770c8f009dc22dc0277061d009dc0a7402770c61009dc0a540277043f009dc1cb4027707cb009dc0a5c027705cb009dc2a140277059b009dc067c02770a87009dc278c027701f9009dc1f7c0bbd012d8228804b60852012d8080804b60c82012d85f7804b6101e012d829d804b60886012d829c804b6012e012d842d804b6122e012d81ab804b606aa012d8204825ea012f05cf004bc07dc012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x558279801560a3a00558276801560d4e0055835480156120e005583e7801560d620055800f8015608360055806f8015600aa00f18423803c6035600f18425803c6156200f1807a803c6154e08b0802fc000400bf0d25002fc140c00bf08cf002fc003c00bf0d13002fc07bc00bf01e7002fc07b400bf0053002fc08f400bf05c5002fc140400bf) (ReplayFast.packedGroup 0 0x5582e2801560a020055852f8015609ee))))
def a12 : List (Nat × Nat) := [(7,0xf1072038018009004001e40c0011), (41,0xf1072038018009004001e4042011), (42,0xd605d00e283801800b605702a014209f04802000fa07903080f8040011), (44,0x38a0ff07883901800af050027c038018), (47,0x5d007883901c00c005f82a014009004202000f2011), (53,0x3ab1c0caa81c509703541800ba05702a007c011), (63,0x1ac0cba0ff07703501a00cf06282fc15a0a004f8274132084), (75,0x3001740b605702a010007d03c819c07c02e), (86,0x1ac01fe0f1072030017e09f04802000fa07403080f8042011), (88,0x6b10e283781ac0c005b02b813e09d04c821810807d03c81840a002e), (94,0xe283fc1e20e406a02fc1520a004f8274132084), (102,0x17401fe0ee07203501a00cf06282fc15a0a004f8210038018), (114,0x6b12e887141800ba05b02b815008003e81e407c011), (140,0x5d00e283fc1e20e405f82b41520a004f8210038018), (141,0xd621c505b02000fa07903200f807603701780a402200e), (150,0x1d58e065540be05e026c12e08e03001740b605702a010007d03c818409e04501f008003a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb10070c09a401c300f50070c107c01c30d190070c22dc01c3061d0070c0a7401c302950070c10fc01c308570070c1f2c01c302a10070c2fbc01c308470070c330c01c301a50070c18e401c30a890070c172c01c30463032e402c6145600b18281802c6119e00b18152802c60a0200b1814f802c60b8a00b1852f802c608d200b180a4802c6020e00b18085802c6047a00b18425802c611ae00b180cc802c6032e00b1842e802c6095600b18006802c6010a0b668039c017c00e70a2b0039c000400e70d250039c140c00e708cf0039c0a9400e705010039c0a7c00e700530039c003c00e705c50039c297c00e700030039c01b400e704690039c05a400e701490039c045400e701130039c042400e7010b0039c344c00e700550039c063400e707270039c157400e7023d0039c114400e702a30039c0a6c00e7006b0039c04b400e700770039c211c00e70cd50039c069400e7084b0039c18e400e700f50039c107c00e70d190039c099c00e7029d0039c20c400e705f70039c215c00e700050039c105400e702a10039c1f240019005f802a8017e00a6005f86928017e0a06005f80008017e001e005f86898017e047a005f82e28017e0a02005f852f8017e0006005f80368017e0546005f84f58017e09ee005f83ee8017e0fe6005f85c28017e00e6005f82798017e119e005f828e8017e09da005f83538017e037e005f82748017e003e005f81308017e0506005f807e8017e1012005f820c8017e1096005f82eb8017e01ea005f80798017e1036005f83598017e020e005f8041832da00ab0053002ac003c00ab0d13002ac000400ab0d25002ac171400ab0501002ac297c00ab0003002ac01b400ab0451002ac0a7c00ab02a7002ac0a9400ab01ed002ac079c00ab0055002fc07fc00bf058d002fc1fcc00bf07f9002fc29dc00bf0569002fc11a400bf051d002fc346c00bf0149002fc24840d5100558007801561a26005580008015603ce005580f68015600a600558692801560b8a005582808015614be005580018015600da0055822880156053e00558152801560b9e0055802a8017e00be00b18234802c6029200b180588038609d200e18276803860a4a00e1828e803860b7a00e184908038610ce0d1a8058c3494016302a50058c14040163029f0058c11a4016301690058c0524016301130058c041c0163010b0058c1c9c0163055d0058c07bc016301e70058c07b4016304510058c28ac016300b10070c10a401c301010070c190401c30bef0070c203c01c3053b0070c1bec01c304430070c14e401c300e10088c216c02230ca70088c03c40223084b0088c03d40223041f0088c34640223043f030e403c6029200f18228803c601e2011181cb8044606da0111820d804460272011183b8804460d0a03a88078c05a401e301490078c114401e307930078c039401e306a90078c147401e308930078c04dc01e301210078c03b401e3088102dd40396029200e5808a803960812097a8070c052401c301150070c173c01c306bb0070c0e0c01c3040904bd402c6145600b18692802c6054a00b18280802c6053e00b18234802c602d200b180a4802c6022e00b18089802c6020e00b18084802c6106a00b18393802c60aba00b180f7802c603ce00b180f6802c60a0600b1811e802c608a200b18423802c6016200e1807a80386083e00e1868c8038619a600e1845b803860c3a00e1837d80386087e00e183968038601e200e1809480386194e00e180708039606d600e584a080db201c302a70070c0a9401c3065f0070c03cc01c301fb0070c1fd401c305690070c147401c309410354402c6108e00b18515802c60e4e00b182ae802c603de00b180f3802c603da00b18281802c6047a00b18280802c6054e00b18152802c60b8a00b18425802c6091200b180d5802c608de00b1805e802c6023200b1856e802c6092e00b180fd802c603fa00b183fa802c6016200e1852180386158a00e18471803860ad200e1828e80386003e00e1842d8038612e600e1838e8180a00bf01ef002fc079c00bf01ed002fc349400bf0503002fc08f400bf05c5002fc140400bf0a5f002fc27ac00bf02a7002fc0a9400bf04f7002fc1f7400bf04f3002fc155400bf051d002fc16bc00bf04ed002fc1a9c00bf06a9002fc13a400bf001f002fc106c00bf0111002fc212c00bf00e5002fc06ac00bf0847002fc040400bf005f0070c1acc01c300830070c25d401c30c7f0070c038409a9011182768044609d20111821180446054a0111807a8044600f201118423804460d1201118200804460e8e0708803cc140400f306a7003cc007c00f304ed003cc13a400f307dd003cc140c00f308cf003cc03cc00f306b3003cc1c7400f30083003cc32dc00f300790088c041c022309a30300403ce0a0600f380e982f3201cb05010072c007c01cb04e90072c0a9c01cb05030072c1f7401cb05550072c13dc01cb09eb0072c0a9401cb00bd0072c211c01cb01010072c017c01cb06b30072c020c01cb08130072c25d401cb0c7f0072c1c2401cb00e1029e4017e08a2005f80e98017e0ee2005f85a58017e0a0a005f82d88017e01e6005f814a8017e16ea005f80a48187200ab000f002ac344c00ab0001002ac07bc00ab01e7002ac07b400ab0003002ac01b400ab0d25002ac015400bf04e9002fc039400bf04ed002fc13dc00bf04f3028e40156001e00558689801560002005580f78015603ce005580f68015600a600558692801560b8a005582808015614be005580018015600da0055822880156053e005581528015600be0055802a804460aba0111839380446106a01118234804461456011180858044602120111808980446022a0111808b804460292011180b480446025a01118423804460356011184258044601ea0111820f804461a320111866980446116e0111830e80446087e011183968044601e20111842d80446122e011181ab80446128203548078c0a8c01e305cf0078c1aec01e303830078c102401e304230078c2b1c15b1) (ReplayFast.packedGroup 3 0x10084c3494021305030084c233c021302a50084c14040213029f0084c014c0213000f0084c171402130a5f0084c000c0213006d0084c11a4021301690084c04240223010b0088c015402230d130088c08f40223029b0088c01dc022300e10088c212c022305d70088c0694022306390088c270c022302670088c098c0223070d041840386119e00e1811e80386032e01268039c000400e70d250039c140c00e708cf0039c0a9400e705010039c0a7c00e700530039c003c00e705c50039c297c00e700030039c01b400e7005f0039c11a400e701690039c052400e70d130039c015400e7018d0039c1c9c00e7055d0039c08f400e704510039c0a8c00e709eb0039c0a9c00e7029b0039c01cc01c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58007800160b8a0005852f800160006000580368001600be0005823480016022600058083800161a26000580008001600aa000580c6800160e4e000582ae80016054e0005814d80016145600058039800160212000580fd8001603fa0005803580016158a000582b3800160ada00058058800160df600058002822b20213005f0084c28ac0213) (ReplayFast.packedGroup 0 0x161a4a00058152800160a020005814f8001600a6))))
def a13 : List (Nat × Nat) := [(2,0x17401e20e4070030015009004202000f2011), (42,0xf107203801800bf04802000f2011), (47,0x6b007883901c00c004802000f2011), (60,0x3581974c681c507883901c00de05702a413e09d04202000c205801f00ec040011), (112,0xba017c08e03fc1c00d4067830017c0a104f826410808003e81e40e00610280114040011), (114,0x16105b02000fa07903380f8076037), (120,0x6b10e285841e20c005d02d815209904001f40f206a033818407c02c), (121,0x38a0f107203781a80ad054827c13a084), (132,0x2e803c41c80e006a030016e09004202000f2011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f81118017e0a4a005f80f080ae200ab02b3002ac0abc00ab064d002ac13cc00ab04f7002ac157400ab02c1002ac1cbc00ab02c5002ac27a400ab05cf002ac13bc00ab04eb002ac09b400ab09dd002ac285c00ab000f002ac078400ab01eb002ac0ae400ab02b7002ac216c00ab0053002ac058c00ab016b002ac31dc00ab0669002ac0ad400ab0597015d4014e090e005382378014e0c9a005382798014e09ee005381608014e08a20053814f8014e0f260053835e8014e003e0053813f8014e0b2e005383eb8014e125a02b4800fc16fc0e65000f82378003e0c9a000f82798003e09ee000f82878003e0582000f81518003e0afa000f80078007e0972001f82468007e0506001f807e8007e092a001f86158007e0d4a001f824d8007e0b6e001f85788007e1492001f83988007e031208c48007c15f4001f064d0007c13cc001f04f70007c1574001f02c50007c0ae4001f005d0007c21f4001f00050007c0594001f0a2d0007c302c0da5000582ae8001610fa0005820480016084600058228800160546000583c98001615b20005836980016158e000580a282482000300030000c01b4000302a30000c0a7c00030d250000c140c000305010000c0a9c000302a50000c171400030a5f0000c0004000b000f0002c344c000b023d0002c014c000b00550002c017c000b055d0002c1c9c000b018d0002c11a4000b01070002c044c000b01690002c0014003f025f000fc115c003f01ff000fc116c003f058d000fc1fe4003f0a23000fc29e4003f0567000fc1474003f085b000fc007c010b04ed0042c13a4010b0a2b0042c329c010b09170042c1acc010b06b10042c074c010b01a70042c14bc010b05570042c175c010b041f0042c3464010b01a50042c1244010b029d0042c17b4010b08570042c12b40b6d0005869280016054a0005828080016053e0005802980016001e000582e28001614be000580018001600da0005802f8001608d2000580b480016022600058083800161a26000580008001600aa000580c6800160a060005811e8001608a2000584f580016054e000582e780016000a008580428035609d200d58276803560a4600d5828e803560fea00d5843380356014200d582aa803560a1e00d5806a803c60a4a00f1807a803c616fa00f1807880426183a010980d18278a01e305bd0078c03c4021307930356403d60e4e00f582ae803d60a0200f58274803d609da00f5828e803d60fce00f5842d803d6118600f58433803d60fea00f5800f803d6054e00f58152803d60b9e00f58277803d609d600f582eb803d619e600f58079803d616e600f58290803d612ee00f58041803d610d207d68078c121401e308cf0078c08f401e30baf0078c2df401e3087b0078c068401e302250078c231401e3045f0078c119401e309510078c11dc11f100d586928035600aa00d5800080356010a00d582748035609da00d5828e80356014200d584618035610ce00d583f3803560fea00d5800280356054a00d5828080356053e00d5802980356001e00d582e28035614be00d580018035600da00d5802f8035608d200d580a480356022600d5868980356031a00d5841a803560e4600d582ae803560a0600d5811e8035608a200d58153803560b9e00d58490803561a3600d582de80356016200d5807980356171e05d68058c13a4016305230058c007c016304ef0058c148401630083065540216000a0085813880216000200858692802160a060085846780216054a0085828080216053e0085802980216001e008582e28021614be008580018021600da0085802f8021608d2008580b480216029200858085802160e4e008582ae8021600aa0085868980216047a008582288021613d6008581538021605360085805880216010a00d5808480356093200d581428035603f600d580fe803560ab600d58521803560ad200d583e5803560f2600d5868d8035610c600d5809b80356129e00d582dd80356109600d5808e80356141200d580cb82e22016302a50058c14040163029f0058c171401630a5f0058c11a4016301690058c0524016307270058c1574016305030058c08f4016302a30058c0a9c016300b1006ac212c01ab00f5006ac107c01ab0d19006ac22dc01ab029d006ac144401ab0857006ac0a8401ab0bef006ac211c01ab0cc3006ac003401ab00fd03f8402c60a0600b18467802c6054a00b18280802c6053e00b182e2802c614be00b18234802c6021600b1811e802c611ae00b180cb80032010b0d250042c140c010b08cf0042c0a94010b05010042c0a7c010b05c50042c297c010b04690042c0524010b018d0042c20d4010b07270042c1574010b023d0042c1144010b02a30042c27ac010b02a70042c01ac010b00850058c212c016300f50058c107c01630d190058c22dc0163061d0058c0a740163043f0058c215c0163087d0058c1f2c016302970058c15d4016305590058c1984016309090058c1264016304b10058c18e4016305550346402160a020085800f8021614560085828180216119e008580b480216022600858083802160e4e008582ae8021608a2008581528021600e600858423802160852008580808021617de00858407802160a760085842d802160886008586538021601e205388039c06ac00e7046f0039c166400e70add0039c06741189006b8152801ae0a02006b814f801ae08d2006b80a4801ae08a2006b82e7801ae0d4e006b835d801ae0706006b828e801ae1242006b84338346a000b0d250002c0a94000b05010002c0a7c000b00530002c003c000b05c50002c297c000b00030002c01b4000b005f0002c11a4000b01690002c0524000b01130002c041c000b0d130002c0004000b00550002c0634000b07270002c1574000b02a70002c173c000b04ef0002c001400d704e90035c147c00d704ed0035c148c00d700850035c19a400d7051d0035c007c00d705fb0035c1f9c00d707d70035c22a400d700d70035c035400d7085b0035c1cb400d705c30035c112c115d) (ReplayFast.packedGroup 4 0x2ac349400ab0501002ac000400ab0815002ac193400ab08c3002ac0abc00ab0a1d002ac13cc00ab04f7002ac157400ab07f5002ac219c00ab050f002ac0a9c00ab0503002ac1fe400ab0555002ac0b0400ab08bd002ac1f9c00ab0d17002ac0b1400ab09e9002ac214c00ab0003002ac01b400ab0451002ac0a7c00ab09eb002ac0a9400ab05cf002ac13bc00ab04eb002ac017c00ab026d002ac277400ab0a17002ac015401e300f10083c2bfc020f01e10083c1e04020f0c490083c0adc020f02b90083c2314020f04e50083c0ad4020f085b0083c019c020f00f50083c058c020f01670083c339c020f08fd0083c2764020f00610083c1ab4020f07cb0083c24dc152d00f58228803d60f2600f58496803d60d5a00f5849b80af201e3046f0078c140401e3064d0078c13cc01e304f70078c0b0401e308670078c1cbc01e308bd0078c1fe401e307f50078c0a7c01e302a70078c15f401e300850078c178c01e300d50078c0af401e304950078c03f401e308e10078c30ac01e3023303524035608de00d5824480356054e00d581528035603f200d5851b80356030a00d5846280356031606e48042c0a9c010b05030042c1fe4010b07f50042c1554010b0af90042c32b410c1005f840a8017e143a005f83268017e09e6005f827b8017e0582005f83978017e10a6005f82748017e0b8a005f82788017e09ea005f82e78017e08d2005f80868017e0c0a005f84358017e131a))
def a14 : List (Nat × Nat) := [(0,0x7883901c00c004802000f2011), (2,0xd6217c05d02000fa07903901980c806102a00f8076037), (7,0x3901c00d4062830016c0a004e826412008404001f40f206402f01500a004501f00a403e010), (15,0x7c03801ac0d406402e01500a004c8250120084), (41,0x5f01c00d4062830016e0a8050027413209004202000fa07902a0114076010), (42,0xf107203801800bf04f0240100079), (53,0x6b10e283001740b605702000fa079030814005c020), (57,0x6f02f815209f04e826411c084), (66,0xcbe1c507c03c41c80e006002d815e0a9050027813a099), (88,0xe066362e884b815c0ac039019009e03e01b8048022004), (106,0x7141f00e006a03341760a90500274132084), (122,0x1b6c2f80c0050027413209004582000fa07903080ec05a010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c702414014e0a3a00538459816ba008305030020c0a9c00830a910020c2ba40929003d812e800f60a06003d8280800f6054e003d82e7800f609de003d8275800f60006003d83fc800f60a3a003d84d6800f609da003d861f800f609d2003d8424800f6009a08468001c09b40007025d0001c140c0007022b0001c0a9c000705730001c08ec00070bbb0001c225c00070a910001c2ba4092900018692800060a060001828080006054e0001815280006000600018036800060002003d8160800f60c9a003d868b800f609e6003d83fa800f60ff2003d8433800f6117a003d827b800f60e5e003d8029800f6119e003d801e8010603da004185038010604da0080801ec3494007b0001001ec1934007b07f9001ec140c007b0053001ec233c007b0501001ec13cc007b04f7001ec0b04007b0867001ec1cbc007b08bd001ec1fd4007b0d17001ec000c007b006d001ec1144007b02a7001ec0a94007b057d001ec017c007b0b13001ec0ae4007b003d0020c0ab4008301010020c00d400830c2b068d400f60002003d8692800f6054a003d8153800f60a02003d8281800f60006003d8036800f60582003d868b800f60c9a003d8433800f6117a003d8029800f60ff2003d8467800f60afa003d802f800f600aa003d8159800f60fea003d8589800f60572003d8050800f609e6003d827b800f60a1e003d8397800f60aaa003d84f3800f61186003d840a800f608a2003d84f5800f6017a003d8079800f60556003d8647800f6056a003d8630800f612ba003d8140800f6057a003d8107800f60426003d8356800f60a0e003d807c800f60f26003d80aa800f6007a067c801ac1024006b0423001ac1404006b04f3001ac13dc006b0867001ac1cbc006b08bd001ac1144006b0041001ac30ac006b0893001ac1e4c006b0155001ac00d400c3016700484017e0c9a005f82798017e09ee005f81608017e0e5e005f82288017e053e005f81368017e08d2005f80408017e0292005f80f38017e1242005f868d80ae200ab0001002ac15f400ab0053002ac193400ab04f3002ac13dc00ab055d002ac349400ab0867002ac1fe400ab07e7002ac1fd400ab02c1002ac345c00ab02c5002ac000c00ab006d002ac140c00ab00a1002ac2c4c00ab01ef002ac0ae400ab02b7002ac017400ab087d002ac001400ab016704a04014e1a4a005382808014e0002005383268014e09e60053827b8014e0582005384338014e0e5e0053845e8014e1186005383fa8014e1a2e0053840a8014e0006005380368014e08a20053814f8014e0a06005381528014e0b9e005382778014e09d6005382e28014e09e20053827a8014e055e0053850e8014e00aa005380298017e00be006182c180186090a006184668018600c20085823480216021a008583028021610d6008583b28021604d600858133802160446008583bc8021605720085823980216091a0085851a8021604ae0a548030c349400c300030030c01b400c300010030c0b0400c30d170030c014c00c3005f0030c121400c305830030c193400c307f50030c173c00c304ef0030c13ac00c3026d0030c277400c30a170030c0184010b00f1015c401860002006181628018613d2006183268018609e60061827b801860aba00618692801860a02006183f38018604da00618153801860a06006183fc801860fea006182aa8018600be006180018018600da00618160801861a2e00618029801860b9e006182778018609d60061850b8018613ba0061857f80186056e0061842d8018618920061815a8018611860061840a801860f020061827280186118a0061802a80186055e0061850e8018610ce006182878018610a60061807a8018600ce006180b18018611fa006186738018600c2008583e580216047e074e802fc000400bf02af002fc193400bf04f3002fc13dc00bf0d25002fc140400bf02c1002fc22f400bf08c3002fc219c00bf07f9002fc205400bf0003002fc01b400bf029f002fc0a9400bf057d002fc017c010b04690042c04341319005f80008017e0afa005f86928017e0006005f80368017e0582005f868b8017e00a6005f802a8017e0a02005f83268017e09e6005f827b8017e10ce005f83978017e117a005f83fc8017e0fea005f814f8017e054e005f82e78017e09de005f82758017e04da005f84ee8017e142e005f82378017e010a005f815b8017e00be00ed806a803b6057a00ed824a803b601fa00ed8470803b6185600ed811981a9200bf057d002fc193400bf04f3002fc13dc00bf055d002fc1fd400bf0867002fc143c00bf0503002fc279c00bf07e7002fc0b1400bf09e9002fc0b0400bf02b9002fc102400bf005f0076c059401db01670076c05ac01db09410076c25ec0a71005f82288017e0546005f814f8017e000a005f83c98017e0526005f835e8017e0d5a005f84f08017e0cb2005f81288215a00a705010029c205400a7064d0029c230c00a702af0029c287400a707e70029c13cc00a704f70029c157400a705110029c0b0400a708670029c1cbc00a708bd0029c1fe400a707f50029c0b1400a709e90029c114400a7029f0029c140c00a702a70029c0a9400a705c50029c13c400a704f50029c0acc00a7041d0029c017c00a705830029c014c01db04690076c316c01db010d0076c052401db01690076c1f5c01db06050076c21ac01db06430076c088c01db06a50076c224c01db02b90076c301401db093302844014e0566005381578014e0582005382e78014e09de005382758014e04da005384ee8014e142e005382438014e08de005380768014e00a60107815c803c6091a0c928076c193401db04f30076c13dc01db01690076c05ac01db06690076c0aec01db07d70076c2fac01db00fd0076c1a9401db00ed05224017e055e005f83268017e09e6005f827b8017e0582005f83978017e102a005f814f8017e0afa005f802f803c608d200f180868263200bf02af002fc0b0400bf05cf002fc13bc00bf04eb002fc09b400bf09dd002fc003c142d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8182d78020609da00818274802061206008183598020610920081842380206002a0081800e8020612d6008183d38020601b600818021817ea00db025d0036c140c00db022b0036c0a9c00db05730036c08ec00db09eb0036c16a400db00410036c01b401030bd30040c2e7401030b310040c298c01030a390040c135c01030aaf0040c1e1401030679051d401b604ba006d8281801b60456006d8153801b60ae6006d85dd801b60476006d8020801b60ca2006d82ee801b60b52006d8327801b613d6006d802f801b600c2006d82b1801b6043a006d824a801b614760a108030c27e400c305d5002a4017e0a06005f84f58017e054e005f857d8017e0cf2005f82f18017e147205a0802ac196c00ab) (ReplayFast.packedGroup 2 0xf58151803d617ce00f5807a803e6064600f98182803e606d600f9800e803e60fb600f9800a825aa01eb0727007ac157401eb0085007ac03b401eb031d007ac023c063d00ed800e8273a010b04090042c1144010b008d0042c04fc010b015d0042c25ec010b09cd0313402060a0600818280802060a3a))))
def a15 : List (Nat × Nat) := [(0,0x3c41c80e00600240100079), (1,0xba41c507f83c41c80e104f0240108021), (26,0x32f871417408003e81e40c203e01d80dc04201d), (30,0x38a0ff07883901c20c004f0240042011), (32,0x1c508003901c20de06a0280132084), (41,0xcbc10007f83b81bc0c005d02d813c09c04c024009e03e), (42,0x7e03d01c80c005d02e01640ac0540270128084), (47,0xe284001fe0f807883901bc0d906a03401800ba05b02b413c084), (48,0xfc07c03d01c80c005d02d81580a804e0260128084), (54,0xe283fc1f80f807883901c20c005b028013c084), (64,0x65e0e283001740ac054027813809002e00f8040011), (66,0x381847c16c08003e81e40c805c01f00f0076037), (118,0x6b108f015009e03b01b808003e011), (120,0x1fe0d405d82e016e0a004e8264074036), (122,0xd620c005b02b015009e04e02000fa07903201700a804f01f00ec040011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1000cc27c4003300f5000cc114400330501000cc0064011706cb0045c1504011702890045c08c4011709e30045c0a2c011700890045c0e9c011706a90045c0d54011703970045c0e640117051d0045c10740117011f0045c237c01170181030e402260a02008980448022e064a008b857180cda0113041b0044c1144011305c50044c2ca40113062d0044c0604011305010044c2c8c011300890045c0ec4011705af0045c1d4401170cef0045c04ac114d0089820d8022608a200898594802260c5a008980a1802260a02008985718022618160089827e802260db609b8800cc0004003300f5000cc0434003302a3000cc349400330501000cc0a34003300190044c2f9c0113010b0044c0134011303230044c0c94011303370044c053c0ead001981468006600020019807a80066021a00198136800661a4a001982818006613e2001982f080066054600198115800660a02001981538006604720019811b8006614020019824a800660cae0019857880066050e00198101800661946001981338006609520019800c8022600760089819280226066e0089829f80ca200770d25001dc14040077001d001d400660b9e001981d3800660a4a001981aa80066072e001981b5800660736001983378006612060019821180066080e0019800c80226024a008980b08187a00770d25001dc14040077003b0044c0ec4011305af0044c0db4011308930044c109c0113014d03ab400ee0836003b8692800ee0a02003b82e2800ee1646003b8462800ee08a2003b8281800ee13d6003b8211800ee0812003b8045800ee0cba003b8338800ee13c2003b810b800ee044a003b8235800ee0b92003b814c800ee0a76003b80ae800ee02ca003b8304800ee0112003b801d82ca2011704090045c108c0117041b0045c3494011705030045c27ac011702a50045c231c011709f30045c28c40117054b0045c280c0117026f0045c022c022301650088c203c0223066f0088c33dc06cd010d8136804361a4a010d82818043613e2010d81158043613d6010d828080436054e010d8086804460d96011182a080446092a011181448044615e6011180888044e009a011381918044e064a0113857180cda022303070088c0c1402230ae3018c4043604da010d8146804360212010d8085804360852010d8026804360646010d819280436066e010d80a781d5a021703070085c0c14021703190085c108c0217014f03ab4042613e2010982378042604720109811b8042614020109824880426092a010985788042604060109846280426117e010980c480426044a0109823681a3a01eb0451007ac349401eb0503007ac000401eb022b007ac0a7c01eb09eb007ac140401eb02a7007ac0a9401eb05c5007ac097401eb023b007ac15cc01eb003d007ac03d4021301ff0084c1634021307f30084c1fe402130a230084c29dc0213051d0084c13b4021306a90084c13a40213041b0084c2124021301070084c2f4c02130b9d0084c2cc40213029d0084c04240217091b0085c30fc14c5010983f98042614560109828080426108e0109859080426008e0109809f80426172e0109830d8042604f20109814a8169a020f055d0083c15a4020f04230083c1024020f00ed0083c0234020f00950083c04fc020f0c0b0083c25ec020f06d30083c2734020f003b0048403d6000200f5812e803d61a4a00f58281803d6045600f58153803d60ae600f5811d803d6054600f5814f803d613d600f58036803d601ea010785e98041e173a010785988041e01fa010780cd8041e094a0107851c8041e14c6010784f18041e0f0a0107833c8041e09ae0a3a807ec140c01fb02a7007ec2f4c01fb025d007ec08ac01fb0573007ec08ec01fb05db007ec040401fb0c6f007e4040604ba0101828180406045601018153804060ae60101811d8040613d60101855180406043a0101824a8040614760a10807ec097401fb022b007ec27ac01fb0679007ec12cc01fb09e1007ec164c01fb0659007ec1e0c01fb049b03e6403d61a4a00f58000803d6007a00f5812e803d60a0600f58115803d6054e00f582b9803d6047600f58151803d6053e00f584f5803d601ea00fd8362803f600be00fd807e8040616f2010182b1804060bc6010182cf804060b420101825b8040614c60101826b8164201fb0289007ec140401fb05cf007ec00b401fb051d007ec16f401fb04f3007ec219c01fb04f7007ec03e401fb0525007ec0c8c01fb02e9007ec2ac401fb0903007ec007401fb07db007ec29bc01fb0a65007ec28a40d6d00f98279803e609ee00f98393803e60aba00f98433803e60fce00f98280803e601b600f98076803e6063a00f9804780c7a01b70409006dc13cc01b704f7006dc20d401b7055d006dc108c01b707e7006dc0a8c01b7008d006dc025401b7013f006dc057401b7097b006dc2b6401b70ac70453400b60a06002d8280800b609da002d8354800b609d2002d8358800b61562002d8359800b61092002d8425800b6003a002d83de800b60d0e002d806d800b6005a079a807ac27e401eb0d25007ac0a7c01eb0001007ac0a8c01eb006d007ac097401eb0503007ac08ac01eb02a7007ac15cc01eb064f007ac08ec01eb09eb007ac140401eb0c81007ac066c01eb05db007ac03d401f30a95007cc2de401f30563007cc2e2c01f30489007cc070c01f305e3007cc087401f305c7007cc288401f30c2f0550403d6000200f58692803d60a0600f58115803d6047600f5812e803d6053e00f58151803d600da00f580cd803d60bb600f58146803d60a0200f58153803d60ae600f58640803d6007a00f584f5803d6054a00f58043803d615f600f5833c803d60bc600f582cf803d60b4200f58256803d6096600f582dc803d603f205928043c1404010f02a70043c0a94010f00810043c13cc010f07e70043c219c010f04f70043c03d4010f03250043c0e5c010f036d0043c0d5c010f03070043c0074010f041b0043c101c010f0087007cc204c01f307d7007cc047c153d) (ReplayFast.packedGroup 3 0x6785918019e09e20067827a8019e16ee006783a58019e104e0067836d8019e011a006783d08019e08060067860581a6a003300f5000cc349400330503000cc00040033022b000cc1404003302a7000cc173c0033010d000cc006400cf0bcf0033c044c00cf03a70033c0c8c00cf06a90033c0e5c00cf036b0033c0e0400cf08210033c147400cf00830033c019c022b08df008ac05e41219011381368044e0a06011384f88044e0546011382808044e054e011380458044e0b56011381468044e0222011385f38044e0216011380268044e064a0113819b8044e029e07568088c11bc022302390088c2bd40929008b81448022e0462008b80448022e051609e2800cc09b400330d25000cc140c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10d8279804360fce010d8433804361186010d82748043609ee010d85ca8043602e608ba801dc0a3400770d25001dc140c007709f1001dc0a8c0077022b001dc27ac007702a7001dc042400770111001dc08e400770237001dc280400770495001dc195c00770af1001dc0a1c00770203001dc328c00770267001dc12a40075006782118019e0a02) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b84f8800ee0456003b8045800ee0b56003b8146800ee0bc2003b8280800ee0b8a003b800e800ee0076010b80858043600ce010d81d8804360b7a010d82d78043609da) (ReplayFast.packedGroup 0 0x3b8692800ee0a06))))))
def a16 : List (Nat × Nat) := [(12,0x7883901a80c005d02d813c099048021010007d03c80f8042011), (22,0x31a071416c0ac054027813009002c00f8040011), (29,0x7f03c41c80e106a03001740b6050027813208404001f40f203e01b808003e011), (51,0x197438a0fe05b02000fa07902e00f8076037010007c03a00e), (67,0xe283001740b605602a013c09c04802000fa07902e00f8040011), (68,0x38a0fe06002e816c09e04202000fa07902d016007c037), (69,0xe283f81c20d906a03001740b604f026410808003e81e407c037), (109,0x197c38a11f05d02d810007d03c80f8076037), (122,0x7f83c41c80c005b027812008003e81e407c011), (124,0x32f87141800ba05b02b015009e04001f40f203e01d80dc040011), (126,0x38a0ff07e03e01ee0f107203841b00c005d82d8120084), (128,0x1c507f83f01f00f107203841ba0c005702b0120084), (131,0x6b106603201800ba05b02000fa079032015009e03e01b808003e011), (132,0xee07203841ba0d4068033c18a0ad0500274132084), (136,0x1c80e106e835018a0a90500274132084)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f30031c147400c704ed0031c140400c705c50031c1ff400c70be30031c13c400c704f50031c266c00c703f50031c22d400c705030031c129c00c703670031c224400c7073d0031c09e400c709050031c002c00c705130031c231c00c706170031c138400c700170031c06f400c7092501e44016e0a06005b84f88016e08a2005b82808016e054e005b81528016e04da005b80338016e00b60063817e8018e06620063818d8018e1072006383088018e066e006382148018e09d2006382768018e0a3a006382798018e0fce006384338018e11860063827b8018e0aba0063845d8018e14e6006385208018e02f6006380c08018e0306006384428018e0f3a006383bf8018e052a006381448018e064e006383eb8018e11da006382d58018e09ae006386328018e1936006382728018e0d4a00638031825fa00b702a7002dc140c00b7026d002dc019c00b709f1002dc114400b70501002dc171400b70b23002dc013400b70057002dc211c00b70613002dc13a400b704ed002dc147400b704f3002dc1f9c00b70867002dc230c00b704f7002dc22ec00b70a73002dc05ec00b70181002dc221400b7079d002dc1dfc00b70295002dc0a2400b706b7002dc23b400b705ab002dc135c00b70c65002dc194c00b704e5002dc1a9400b708c1002dc25fc00b70187002dc016c05fd006784f88019e08de006783b98019e091a006784f18019e0462006783678019e04720067824a8019e15e2006781018019e118a006783728019e117e006782338089200af09f1002bc171400af04f1002bc13f400af0319002bc1b6c00af0773002bc157400af09e3002bc13dc00af0231002bc13cc00af06cf002bc147400af028d002bc042400af0111002bc08e400af04ed002bc1acc00af0667002bc1ac400af050b002bc109c00af053b002bc05840f510019807a8006608a200198692800660a020019801d8006600320057802b8019e074e006781918019e0d52006781748019e072e0067800e8019e0a3a006780278019e144e0067846f8019e1126006780b98274a00af0d25002bc03d400af003b002bc006400af05e1002bc140c00af0501002bc171400af00570033c019c010f03b10043c0c94010f05bd0043c0bac010f01350043c2c8c010f04ed0043c25c4010f07c30043c1a9c010f06b10043c231c13f5006782808019e054e006781528019e00ce008781708021e066e0087829f8021e15c6008781948021e01ee008780fc80c9a00cf05010033c0a9400cf05c50033c019c010f014f0043c14fc010f0ae30043c2264010f042f0043c05cc010f01810043c03b4010f077f03844019e0a02006782e28019e16460067800e8019e0812006782788019e09ea0067827e8019e05f60067836d8019e004a0067847f8019e1a46006782ae8019e0c0e006783ff8019e0e12006780468019e027e0067860f8019e12f606f6802bc106c00af0501002bc0a9c00af02a5002bc23bc00af09ad002bc13a400af04f3002bc1f9c00af04ed002bc13dc00af05bd002bc157400af06db002bc13f400af0135002bc14fc00af0ae3002bc29cc00af096d002bc03240fad003b8228800ee0546003b814f800ee0a02003b8153800ee054a003b82e2800ee09e2003b827a800ee050a003b80fd800ee03fa003b83ee800ee0fea003b8521800ee0ad2003b82ae800ee0a3a003b836d800ee0d52003b827e800ee0836003b8682800ee026a003b829f800ee0302003b834282e22003300f5000cc000400330291000cc349400330501000cc173c00330019001dc00ec00af03a7002bc149400af0323002bc1aa400af03a1002bc0cfc00af02d5002bc0e5c00af014f002bc041400af04e9002bc007400af051d002bc108c00af0841002bc219c00af08c3002bc237c00af04e7002bc05cc00af0183002bc232400af0c01002bc181400af06d9002bc274c00af09d1002bc19bc00af0537002bc00dc00af002902a3400ee0032003b8134800ee01ea003b8000800ee0522003b8692800ee0b8a003b820d800ee00760057802b8019e06360067841c8019e0c22006781928019e09820067819b8019e09d2006782118019e0812006780a78019e09da006786808019e0a3a006780bd8019e02fa006784618019e165a0090802bc000400af00f5002bc006400af003b002bc06cc00af0d25002bc140400af001d002bc015c00cf03b10033c16f400cf05af0033c0c1c00cf04ed0033c13cc00cf07e70033c219c00cf08c30033c13a400cf04f70033c2e5400cf0173045d4015e1a4a005782808015e003a005780008015e01ea0057800c8015e0076005780d98015e0a06005784f88015e0bc2005781158015e054e005781528015e0b8a0057802b8019e00ce008785e78021e010e008980a780226026a00898571802261132008983e28022602e6008980b680226041a008983098022606020089869680226085e00ec8043c0c64010f037f0043c0e54010f0031062b4019e0812006782118019e0a02006782e28019e16460067800e8019e0836006782288019e054a006782788019e09ea006780438019e01f20067828e8019e09da006782748019e0d62006784818019e0d66006784238019e00ba0067855f8019e16ee006783a58019e01f60067837b8019e011a006780448019e143e07fe802bc349400af0503002bc27ac00af02a7002bc118400af00570033c122400cf07710033c11c400cf01d30033c125400cf0c070033c278400cf078b0033c084400cf08c50033c061400cf052b0033c165400cf046501124015e0a020057800e8015e0b8a005780458015e06320057802b8019a0117001d0045c053c011701350045c2264011707c50045c05e40117020d0045c24f405fd005782808015e0b8a005785918015e08360057818c8015e06ce005781ca8015e0e960057807d8015e00ae008b80468022e16520802801dc34940077008b001dc140c007709f1001dc08ac00770501001dc16ac0077028d001dc00ec021703250085c0cdc021704230085c053c0ead) (ReplayFast.packedGroup 3 0x870013c06cc004f03190013c2644004f00470013c04fc004f00630013c2e3c004f037f0013c3324004f0d2d0013c09e4004f06a70013c231c004f04e10013c09bc004f01b50013c06dc004f04e50013c144c004f00270044c04e41115008786928021e0a02008782e28021e09fa0087836d8021e0aba008783fe8021e0fd2008783fd8021e116a008782788021e09ea008784cd8021e07ce008785918021e003a0087820d8021e08a2008782818021e0456008784f58021e054e008781528021e00ae008784c88021e008e0087809f8021e00c6008785c78021e06fe008783cd8021e19920087813c8021e15da008781e18021e018e008780628187200c704fd0031c1b6c00c7055d0031c13dc00c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x63828e8018e09e6006383f38018e10ce006384618018e09ee0063845d8018e02e6098c8013c3494004f05010013c1714004f0b230013c0074004f05030013c27ac004f02a70013c13c4004f04f50013c0f9c004f04fd0013c1b6c004f099b0013c22d4004f055d0013c0fd4004f04f70013c1fec004f07e90013c2f8c004f04f30013c1474004f) (ReplayFast.packedGroup 0 0x18e0a02006384238018e0c26006382748018e09da))))
def a17 : List (Nat × Nat) := [(12,0xf107203001740b604f024010808003e81e407c011), (19,0x3f81e20e407083501800bb05b026410808003f01f40f203e01b808003e011), (29,0x38a0fe06a83001740b604001f40f203e), (43,0x3f81dc0e407083501a00cf06283001760a004c821010007e03e81d0038011), (45,0xe283f81dc0e407083501a00c005d82d813c09904202000fa07901f00dc042011), (49,0x38a0e406a030013808404001fc0f203e01b808003e01c), (51,0x7703901c20d4068033c18a0bb0500274132084)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55d000dc29040037001b0013c1d34004f05890013c229c004f07d30013c052c004f017703154009604da0025819b80096009a0025804d8009600ae03b0800cc114400330001000cc349400330501000cc0a9c003302a5000cc1714003300f5000cc0064004b025f0012c1164004b04570012c07fc004b045b0012c1634004b07f30012c1fe4004b0a230012c29dc004b055d0012c1474004b06db0012c13b4004b06a90012c13f4004b04e90012c106c004b0c8b0012c04d4004b0a410012c2124004b01730012c0604004b062d0012c0074004b0d110012c0a24004b026d0012c23bc004b004d0012c19b4004b08c10012c211c004b04790012c099c004b068f0012c09ac0c110019807a800661a4a0019828080066054e00198152800660b8a00198013800660032002581428009603f6002580fe800960fba002583fa800960fc600258562800960aba0025828e80096135a0025837d800960db600258276800960d520025827e8009609d20025852080096018a0848800cc009c003300190012c03d4004b04510012c3494004b05030012c0004004b022b0012c1404004b05cf0012c1714004b002b0012c009400b703a7002dc149400b70323002dc1aa400b7033f002dc0b5400b702e9002dc13a400b7001d002dc2c8c00b7051d002dc107c00b70a27002dc210400b704f3002dc1f9c00b70867002dc230c00b70893002dc139c00b704f7002dc22ec00b708c9002dc05cc00b70183002dc181400b70cd7002dc00e400b7041506384009608a200258692800960a0600258115800960a020025815380096054a0025802d80096026a002580128018e06360063841c8018e0c22006381708018e09d2006382768018e0a3a006382798018e0fce006384338018e11860063827b8018e1176006385398018e0df6006385208018e02da006380bd8018e0302006384428018e0f3a006383bf8018e052a006381448018e0fca006383eb8018e0d6e0063855c8018e0af6006380748018e01ae06168012c3494004b005b0012c1404004b02a50012c173c004b04ef0012c13ac004b05c50012c0074004b0b230012c02dc004b00630012c0234004b00c50012c13a4004b04ed0012c1474004b07e70012c219c004b08c30012c22ec004b01730012c2634004b06d90012c009416e500c5809a80316083600c5842580316137600c5830380316009200c5809f8031602e600c583f080316112a0c6c8046c04d4011b0d250046c140c011b05010046c1714011b04f70046c13cc011b051d0046c13b4011b04e90046c212c011b09710046c1f0c011b06a70046c2f5c0d61005b820d8016e0a06005b81158016e0a02005b82e28016e09e2005b827a8016e09fa005b819b8016e05f6005b836d8016e003a005b85918016e004a005b847f8016e09f2005b82ae8016e0c0e005b81e18016e0e12005b827b8016e0ffe005b83f48016e011a005b809f8016e02ba005b82798016e0e6e005b828e8016e0a32005b834d8016e09da005b81018016e045e005b84998016e0d82005b837b8016e1052005b8207825ea005705030015c27c4005704510015c1404005702a70015c0a94005705cf0015c13bc005704eb0015c09b4005708970015c23bc005709ad0015c13a4005704f30015c1f9c005708670015c1494005704f70015c143c0057055d0015c1c9c005706db0015c13f400570c730015c05ec005701810015c060c0057079d0015c1dfc005702890015c1f5c005705ab0015c0a34005702370015c1ab40057014d0015c25f40057067504bd4009e00320027807a8009e1a4a002782818009e0002002781158009e13d6002782808009e054e002782e78009e004e002b81d3800ae0a4a002b8191800ae0d52002b8274800ae003a002b828e800ae09e6002b83fa800ae0fce002b8433800ae1186002b827b800ae00ce002b8639800ae060a002b80b9800ae009a0b948013c0064004f00f50013c1144004f00010013c3494004f05010013c0a9c004f02a50013c1714004f00270015c125c005702850015c1274005701fb0015c07f4005707dd0015c1fd4005707e30015c2e8400570a430015c2b140057055d0015c1c9c0057051d0015c1bec005706db0015c13b4005704fd0015c13a400570a410015c29cc00570c8b0015c2124005708850015c05cc0057017f0015c0604005701830015c2e0c0057077f0015c09b40057004d0015c2e24005708470015c1234005709ff0015c207c00570c270015c06240057026b0015c141c005706090015c03440057002b002dc038c00b706d3002dc110412f9002782288009e1a4a002782818009e0456002784f58009e0a02002781538009e054a0027802d8009e00ce0027801380316063600c5841c803160c2200c5819b8031605fa00c5827480316026a00c58276803160a3a00c58279803160fce00c5843380316118600c5827b80316117600c58539803160df600c585208031602da00c580bd80316030200c58442803160f3a00c583bf80316052a00c5814480316064e00c583eb80316157200c5807480316002e06168013c3494004f02a70013c140c004f09eb0013c08ac004f00670013c1404004f05c50013c2c8c004f00270062c02dc00c5006780d98019a016f0501005bc0074016f05c5005bc0224016f04e9005bc13b4016f051d005bc13cc016f07e7005bc219c016f04f7005bc22ec016f0173005bc2e8c10b10089809a8022608360089828080226054a00898044802de145600b78045802de027e00b780b9802de0d2a00b7844a831b2011705010045c0074011702a70045c0a9401170b910045c2e8c011700b7042c40226083600898228802260a02008980438022600960089804680226027e008980b9802260fda008983bf802261132008983a8802260d860089838480226029a00898534802260f4a00898207831d2010f07e90043c1fec010f05010043c0074010f080d0043c2e44010f0ba30043c1814010f0b1d0043c2d7c010f0a570043c00cc010f05270043c1d9c1371) (ReplayFast.packedGroup 3 0x2a7000dc173c003704ef000dc13ac00370003000dc00940037001b0013c0e9c004f03230013c1aa4004f00a30013c0134004f05bd0013c019c0609002582e2800960fba002583fa800960aba0025828e800960db60025853e813f20037027d000dc1144003702a3000dc349400370503000dc08ac003709eb000dc1404003702a7000dc173c003704ef000dc13ac00370025000dc04d400370a7d000dc0274003700a7000dc02a40037051d000dc16f400370265000dc0cc40037031b000dc20e40037083b000dc13cc003707e7000dc219c00370067000dc231c003709fb000dc118400370a05000dc27a4003704f7000dc29cc00370553000dc0c74003708a5000dc2f9c0037031f000dc09e40037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2785ce8009e00da002782cf8009e0336002782ed8009e095a0027826f8009e0caa002780fc82cd200370019000dc349400370503000dc00040037022b000dc27ac0037) (ReplayFast.packedGroup 0 0x2782818009e0456002784f58009e054e002781528009e04ba0027811d8009e0ae6))))
def a18 : List (Nat × Nat) := [(12,0x3c41c80c005b027812008003e81e407c011), (13,0xf1072030016c09e04c824010808003e81e4042011), (18,0x7141fc0d506002d813c03f), (19,0x1c507f83f01f00f107203841800be05b0278132084), (21,0xe283f81c80e106a03401800b604f026012008003e81e407c021), (51,0x3b81c80e106a034019e0c505d8274132084), (67,0x6b032e974038a11e03f817807c037010007c03a011), (68,0x1974ba01c505b02000fe07d03c817807c037010007c03a011), (69,0x1ac4aa81c508f01fc07c037010007c03a011), (98,0x358974013c09804001fc0fa07902f013c08a03e01b808003e00e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91828e80246051e009182bb802460db60091827680246009a0091827e8024609d2009186368024614e6009184238024602f2009184b08024618920091857f8024606e2009181c38024601060c98801fc09b4007f0451001fc0a8c007f029f001fc3494007f0501001fc0a9c007f02a5001fc026c007f009d001fc0c6c007f0839001fc0c94007f0337001fc0bf4007f04e9001fc108c007f014f001fc13b4007f051d001fc13cc007f07e7001fc219c007f08df001fc13dc007f0a73001fc05f4007f0181001fc060c007f0a41001fc2584007f0b93001fc19bc007f07d7001fc04cc007f00ef001fc00fc0123062d0048c102c0121009d86928027604da009d804d8027608a2009d8281802760456009d84f5802760a02009d815380276054a009d82e280276003a009d859180276009a009d803880276011a009d842380276060e009d8274802760846009d80a78027609da009d828e802760fce009d84338027611be009d85398027602fe009d80c0802760306009d84b0802760c52009d8337802760fae009d81468027601d6009d84fb8027618aa009d8440802760186009d82228038a01370503004dc27c401370487004dc08ac013709eb004dc0a9c013702a5004dc310401370495004dc08e4013709f7004dc08c4013709e3004dc083c01370937004dc231401370193004dc15fc013705e9004dc117c0449008d82818023613e2008d8243802360b06008d815380236054a008d82e28023609ee008d8279802360a3a008d82768023609d2008d8423802361882008d86318023615fa008d8634802360ba2008d80c9802360afe008d8538802360bd2008d822f8089200e305030038c27c400e304870038c160c00e302a70038c0a9400e305c50038c13f400e303190038c1b6c00e30c410038c157400e304950038c2bf400e30c690038c174400e301930038c15fc00e30a710038c17a400e3045f01124018e0a06006381158018e13d6006381538018e04ba0063811d8018e0ae6006385ab8018e16c2006384668018e10ea006380ed8018e0032006383628018e00c600718637801c60cf200718105801c616ba007182e0801c6093606548031c140c00c7022b0031c27ac00c702a70031c2a8c00c70cb90031c12dc00c705a70031c164400c706550031c082c00c7049b05994016e0a06005b84f58016e054e005b86378016e0cf2005b83588016e052a0c4e800cc097400330503000cc08ac003302a7000cc15cc003308cd000cc076c003309eb000cc08ec00330875000cc2d5c00330041000cc066c003305db000cc12b4003309e3000cc137c00330655000cc2f04166900098000800261a4a0009828180026054e00098152800260b8a0009800c8002604fa000980048016e03fe005b82c68016e0fe6005b83fc8016e0aba005b828e8016e0db6005b82768016e14fa005b83548016e09d2005b827e8016e1092005b85ce8016e013605688004c00640013027d0004c0a8c001300010004c0a7c00130d250004c140c001305010004c0a9c001302a50004c173c00130009002dc006c00b70063002dc016c00e303a70038c149400e303230038c0cfc00e302d50038c0ba400e304e90038c02ac00e30a6b0038c210400e306bb0038c230c00e304e70038c231c00e309fb0038c118400e308c90038c0d5400e3036b0038c240c00e304930038c299400e300710046c0564011b0c8903eb4016e04fa005b86928016e0a06005b82808016e054e005b81528016e0b9e005b82778016e00b6008d853e80236013a008d8053802360152008d828e802360b7a008d8132802360662008d818d802361072008d83088023605c2008d8279802361186008d84638023613f6008d823080236140a008d84f4802360df6008d827b80236063a008d8452802360a42008d813c802360aba008d84aa802360e9a008d8213802360fae008d82c48023601d20c5c8031c349400c7029f0031c000400c702a30031c09f400c7001b0031c114400c705030031c140400c705cf0031c13bc00c708ef0031c26b400c704e90031c13cc00c707e70031c219c00c704ed0031c149400c704f70031c157400c707270031c1b6c00c704fd0031c04d400c7009d0031c029c00c700a90031c29cc00c70a410031c16f400c702650031c231c00c709fb0031c118400c70a050031c0c7400c708a50031c148400c702790031c1d3400c704270031c229c00c705890031c052c00c706290031c060c0c55001b82818006e0456001b84f58006e054e001b812e8006e0476001b82b98006e173a001b82d08006e0d8a001b851c8006e00be001b82528006e14c6001b83c28006e13c6001b826b828ea001300190004c09f4001302a30004c3494001305030004c00040013022b0004c0a7c001309eb0004c1404001302a70004c0a94001305cf0004c006c001300270004c0094001300630004c0e9c001305250004c0c8c001306a90004c0cfc001302d50004c13a4001300a30004c0074001300ab0004c29ac001308410004c16f4001306bb0004c230c001304e70004c019c001308c70004c27ec001304610004c2324001303050004c0d540013036b0004c240c001304070004c204c001304930004c1f5c001300650004c00240e81006386928018e053e006381518018e04fa006380138018e004a006382288018e0a06006381158018e13d6006382808018e054e006381528018e0b9e006382778018e09d60063802d8018e14fa0063804e8018e014e006380548018e0a3a006382de8018e04ca0063818d8018e10720063841d8018e0c22006384618018e00ce006384638018e13f6006382308018e140a006384528018e0aa60063837d8018e063a0063818f8018e04f2006383a68018e002a006384098018e114e006383eb8018e01d6098e802dc09f400b70d25002dc140c00b705c5002dc13f400b70337002dc1b6c00b7009b002dc24bc00b7055d002dc0ec400b708c7002dc27ec00b70461002dc281400b70367002dc0dfc00b70279002dc093c19f1) (ReplayFast.packedGroup 3 0x918279802460a3a009182e2802461a4a009183ff80246116a009181d8802460a06009184f5802460a02009182788024609ea009181e1802460e1e009180778024604f2009180488029e04e600a7804e8029e0e3a00a780878241a013b08c7004ec269c013b01c102d94024608a2009182b7802460abe009180a9802460c3a0091808e81bda00e300710048c06cc0631003f8004800fe090e003f8134800fe1a4a003f814f800fe0002003f8151800fe00c6003f8281800fe0456003f8280800fe054e003f8152800fe0b8a003f8136800fe007e009181428024603f6009180fe802460fba009183fa802460fc6009185708024616f6009182b48024611c60091852180246158a009182ae802460e4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29f0018c0004006302a30018c0024006300630018c2c8c0063001d0018c00fc006305030018c08ac006309eb0018c13f4006303b10018c1b6c0063055d0018c01c4006300310048c1d2c0123004b0048c011c012300950048c04fc012307a10048c26e4012300910053c09fc014f07090053c040c18110091827e802460db6009182ae8024609ee) (ReplayFast.packedGroup 0 0x18c3494006305010018c17140063))))
def a19 : List (Nat × Nat) := [(4,0x1e20e406002d813c09004001f40f2011), (12,0x38a0ff07e03e01e20e407082dc132084), (13,0x38a0ff07e03e01e20e4070830017c0b604f0260120084), (24,0x7883901a80c005d027813209004202000fc07d03c80f803e011), (31,0x1e20e406002e813c099048021010007d03c80f8042011), (45,0x2fc07142000f107203501a00ad04201600a0030010006402200e), (49,0xe283fc1f80f807883901c20c005b8278120084), (70,0x35807141fc0ee07203841a80d006002e816e0a004f026410801c), (77,0x38a0f107203841a80b70500274132084), (78,0x77039019e0b705802bc154084)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e90014c1ffc005307fb0014c0074005305030014c13c4005304f50014c14d4005300290063c1c24018f00c70064c010c0193070f0064c030401930cd10064c1bb4199d00c7827b8031e09e600c7828e8031e0b8a00c783ff8031e054600c782818031e0a0200c782c38031e018200c783878031e02da00c785bf833b2005304f70014c13cc0053051d0014c13b4005304e90014c1714005307e90014c1ffc005307fb0014c10a4005305010014c0074005305030014c13c4005304f50014c005c005301030014c1f1c005300330014c030c005300430014c26e400530a8d0014c00a4018f00c10063c05cc19a100c3827b8030e09e600c3828e8030e0b8a00c383ff8030e054600c382818030e0a0200c382c38030e018200c384198030e02da00c385bf833b2018302790060c223c018300a70353402ae1a4a00ab8280802ae054e00ab8152802ae108e00ab8309802ae09d200ab8276802ae0a3a00ab8279802ae0fce00ab8433802ae118600ab827b802ae117600ab8539802ae02da00ab80bc802ae02fe00ab8055802de19ea00b78388802de01d607d68055c211c015704e90055c13b40157051d0055c13cc015704f70055c1574015708c30055c1f9c015703130055c27a4015706130055c140c015702a70055c173c015704ef0055c09e4015700a70055c0834015700830055c245c015705210055c2e3c0a3d000b82808002e0b8a000b85918002e003a000b82818002e054e000b82788002e09ea000b827e8002e0632000b836d8002e116a000b82ae8002e09ee000b83fd8002e0fd2000b83fe8002e09e6000b828e8002e09da000b82748002e0086000b80548002e0e12000b800b8002e151a000b830b8002e04f2000b8005802ae014e00ab81b3802ae072a00ab85c7802ae0106037e8021c0074008700430055c011c01570b9b0055c00a401570033034d402a609fa00a9836d802a60aba00a9827b802a609e600a9828e802a60a0200a982e2802a60ffa00a9845a802a60a0600a98153802a60e1e00a9813c802a6014e00a981ca802a6120e00a984b2802a6171e037e8053c077c134d0029800e800a60c0a0029836c800a6005e002980148151a01370cc7004dc1144013702a3004dc349401370503004dc08ac0137029f004dc1404013702a5004dc09b40137009b0053c0cc4014f031b0053c20e4014f06110053c0cdc014f02fd0053c27a4014f04e90053c10a4014f04ed0053c1474014f04f30053c1f9c014f08670053c230c014f04f70053c22ec014f0a730053c1bec014f055d0053c2904014f017f0053c0604014f01830053c1444014f003f0053c03ac014f008d0053c224c014f014d05c94026e04da009b86638026e08a2009b81518026e1a4a009b82818026e0456009b84f58026e0a02009b81538026e0b9e009b82778026e0b8a009b800e8026e1646009b80268026e00ae009b84238026e0c26009b81898026e09d2009b84f48026e09da009b828e8026e09e6009b83f38026e10ce009b84618026e09ee009b845d8026e14e6009b82ae8026e02f2009b80bf8026e0302009b80c18026e0a22009b801f8026e04fe009b80758026e092a009b80468026e1126009b83528026e0516009b80a68026e032a009b81188026e15aa009b84fb8026e08fe009b82408026e051a009b810f8026e043a009b82718026e17ce009b84fe8026e0b1e009b867380832011b04510046c0a1c011b01330046c02ec011b08b90046c1a14011b00e30046c2204011b04110046c1124011b04450314400fe09e6003f827b800fe1186003f8433800fe198e003f8281800fe13e2003f8239800fe0546003f8280800fe054e003f8152800fe0fae003f835b800fe0506003f8074800fe046a003f8365800fe0f1a003f82dc800fe051a003f8257800fe18ca003f8462800fe09ca003f8352800fe0182003f8071800fe019e003f8069800fe0a12003f829d800fe0392003f813d8237200630d250018c0a7c006300010018c0a8c006300090018c018c006305010018c0a9c006302a50018c17140063003f0018c00c4011b02850046c07ec011b01fd0046c1f74011b07f50046c1f8c011b0ba10046c290c011b0ac50046c15a4011b055d0046c1474011b06fb0046c1b6c011b04ed0046c13f4011b04e90046c2904011b0c6d0046c29cc011b08490046c05cc011b017f0046c2584011b06050046c1b64011b09d30046c2e24011b09850369400c6007e00318692800c6053e00318000800c6054600318004800c600c600318228800c60a0600318280800c6054e00318152800c6012200318018802360636008d841c802360c22008d819280236066e008d817e8023609d2008d8276802360a3a008d8279802360fce008d84338023611be008d827b8023614e6008d80b88023602da008d80c0802360306008d85208023612c2008d83d7802360f32008d83eb802360d7a008d814c802361172008d838780236052a008d813c8313200630d250018c0004006300090018c02440063003f0018c0a7c006302a30018c018c006305030018c08ac006309eb0018c1404006302a50018c17140063001d0018c2c8c006300310046c02340137009b0053c029c015305bd0054c16bc015304ed0054c1f9c015308670054c230c015304e90054c22ec0153017305ca4029e085200a7800e8029e054600a7814f8029e029e00a786008029e0f8a00a780ae8029e02660b92804dc14040137001d004dc1714013704f7004dc13cc013705af004dc3004013707c5004dc05cc013707a1004dc113401370131004dc04cc013707510534402360a02008d82e2802361646008d8046801c2012301b3004d402360a02008d800e80236054e008d815280236108e008d830980236060e008d82748023609da008d828e802360fce008d84618023611be008d85398023602e6008d80bf8023612c2008d8302802360db2008d84e9802360fae008d84498023601d609848038c13dc00e3008d0038c13cc00e301b30038c147400e308470038c13b409d1) (ReplayFast.packedGroup 3 0xc384648030e09ce00c384208030e080a00c383828030e018200c386238030e05ce00c385c78030e13fa00c383588030e0d4e00c3820e8336a00670b1d0019c27a4006705010019c1d9c006705310019c210400670ced0019c139c006701730019c203411910017827b8005e09e60017828e8005e09da001782748005e0a02001782e28005e0ffa001782148005e003a001782288005e0a06001782788005e09ea0017829a8005e002e00338081800ce0186003384ad800ce0f8e00338464800ce006600c782738031e137200c784208031e0e0a00c780608031e106600c783e08031e008e00c7809e8031e082600c7832181b62005304f70014c13cc0053051d0014c1404005305c50014c1ff40053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1780188005e0002001786638005e1a4a0017814f8005e0546001780318005e0136001782808005e003a001782e28005e1646001780058005e0156001782818005e054e001782788005e09ea0017829a8005e09ee001783ff8005e0ffa001782798005e0a3a001782768005e09d2001780148005e002e00c383848030e0a1600c380198030e0dc2) (ReplayFast.packedGroup 0 0x5e0012))))
def a20 : List (Nat × Nat) := [(5,0x7141fc0f107203501800bb05b827813809904802100fc07d01f008003e011), (11,0x1ac01e20e406a030013c099048021010007d03c80f803e011), (24,0xf1072030017409e04c824010808003e81e407c011), (25,0x70332e9740aaa1c507e039010808003f81e40c805e01f008003e00e), (31,0x1d58e5a65f2aa07142f814e07083501a00bb05b828013208404001f40e806e02f012002200e), (33,0xe046af2aa04440fa05e02a013c07c02000f8074022004), (56,0x1ac038a0fe07703901c20d406803001740b704f026410801c), (70,0x6b10be05e029c0d404001fc0fa07903701780ae054028013c09200e), (72,0x1c507883901c20d405b8274132084), (77,0xfe07883901c20d406002ec16e09e04c821010007d03c80f8042011), (83,0x39019e0bb05b82c015e084), (84,0x1c508803f81e20e406a03001760b704c824010807e024808003a011), (85,0x1e20e406a03001760b704e026410808003f81e40bc03e010007002200e), (91,0x197caa814e088031410806e02f013c08a030010004401c004), (96,0x1d04c680e406783001760b70480210062011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31d0037c283400df05210037c020c0dd5004f82e78013e09de004f8027801be0c1e006f848b801be0a3e006f8506801be0a42006f804182c5a000f000b0003c3494000f029f0003c0004000f02a30003c0024000f00630003c1144000f05030003c1404000f02a70003c0a94000f00290003c001c00df031b0037c20e400df06110037c0c9400df02e10037c0cdc00df04e90037c107c00df04ed0037c147400df04f30037c1f9c00df08670037c230c00df08df0037c13dc00df0a730037c1bec00df016d0037c05fc00df01810037c060c00df0a410037c258400df00b70037c1e6400df07d70037c09e400df02990037c03dc00df061d0037c0a5400df07f506264001e08a2000786928001e0a02000781538001e054a000782e28001e003a000785918001e000e006f82ae801be0db6006f827e801be006e006f821e801be016a006f83f3801be0a3a006f82d7801be09da006f83cc801be09d2006f80ae82c52006f0727001bc1574006f0501001bc0074006f02a3001bc0a9c006f02a5001bc1714006f0531001bc33b4006f0173001bc05fc006f0605001bc1b64006f00370037c13a400df04ed0037c147400df05bd0037c219c00df08c30037c012400df09d30037c330400df07d70037c224c00df060f0037c03ac1309003780b9800de0e4a00378280800de054a00378425800de14560037854e800de004600378018800de0b5e00378461800de11260037801c8151a006301830018c05cc006304230018c053c00630645058a4001e1a4a000782808001e0b8a000785918001e003a000782288001e05460007814d8001e09e20007827a8001e09ee000783ff8001e0fd2000782798001e0a3a000782d78001e09da000782118001e09d2000784258001e0062000780a78001e144e00078003800de154a00378019800de012a003784e981a6a000f05010003c0074000f04510003c289c000f041f0003c1fa4000f07ff0003c1fec000f04f10003c13d4000f0a4d0003c001c006f06df001bc3294006f069b001bc011c006f0095001bc04fc006f015d001bc05cc006f0c0d001bc3314006f0799001bc1d14006f0751001bc1fb4006f006f038d4001e0ffe000783fd8001e0a020007800e8001e0092000783848001e000e0037807b800de0eaa00378011800de0a8e0037801b8026e0c0a009b80658026e02e6009b861182452009304510024c2584009307450024c060c16fd0031827b800c609e60031828e800c609da00318274800c6109600318211800c60a02003182e2800c60ffa003183f4800c60ffe003183fd800c609e20031827a800c609fa0031865f800c6009600318024800c6008e0031809f800c602ba003185cf800c6063200318017800c6079200318384800c612a600318003800c606ce003183cd800c60cbe037e8017c1b6c005f041f0017c108c005f04510017c13c4005f04f50017c307c005f09d10017c1bdc005f01550017c1b1c005f09b90017c04dc0c5900298228800a61a4a00298281800a6000200298115800a6053e00298280800a6054e00298152800a60b9e00298277800a609d600298136800a611de002984d6800a6112e00298274800a609e6002983fa800a60fce00298433800a609da0029827b800a60b7a002982ae800a608460029836d800a609fa002980a7800a6148200298539800a61176002984b0800a602fa002980c0800a60306002983eb800a60d6a00298337800a60f320029813f800a60472002984fb800a60b820029835e800a619ae0029836a800a60ade00298205800a6088e0029844082f7a00170d250005c0a7c001700010005c0a8c001700090005c018c001705030005c1404001702a70005c0a94001705c50005c00c40017000b0014c0a14005301fb0014c07f4005307dd0014c1fd4005307e30014c2e8400530a430014c2b140053055d0014c1474005306fb0014c161c005306db0014c13b4005300c10014c13f4005304e90014c290400530c6d0014c2124005301730014c05b4005300170014c1be400530ba903b14005e054e0017824e8005e090e001781368005e009a001785bd8005e11b208468005c00c400170d250005c0a7c001700010005c0a8c001700090005c018c001705030005c1404001702a70005c0a94001705cf0005c026c0017000b000bc0cc4002f031b000bc20e4002f0611000bc0cdc002f09e9000bc13a4002f04ed000bc1474002f04f3000bc1f9c002f0867000bc230c002f04f7000bc29cc002f08bb000bc1bec002f055d000bc2904002f016d000bc05e4002f017f000bc02dc002f0279000bc029c002f0523000bc020c002f0917000bc0c7c002f0b8f018e4002e0002000b80048002e1a4a000b814f8002e0546000b80318002e0062000b804d8002e198e000b82288002e0a02000b81538002e054a000b82e28002e003a000b85918002e0016001780558005e002e0029800a800a6145600298274800a609da0029828e800a60fce00298433800a614e60029845d800a602e2002980b9800a602fe002980c0800a603060029836c800a610b200298321800a60826002983d2800a60fae0029807580232002b0d25000ac1404002b05c5000ac0a7c002b0001000ac0a8c002b0009000ac018c002b0b23000ac0074002b00150014c1474005307e70014c219c005308c30014c22ec0053017303b2400560aba001582c3800560e4e00158692800560a02001582e280056053e00158000800560546001580048005600c60015859180056003a0015828180056054e001581528005609da001580608005609d20015800a800a619de00298097800a601ba00298298800a60d4e0029805a800a60172002980ef800a617b6002985ca800a608c200298023800a601ce0cfe800ac10a4002b001d000ac05cc002b016d000ac05e4002b0181000ac060c002b0605000ac1b64002b0a51000ac00bc002b06bf000ac2964002b0645000ac1e3c002b05ff000ac1b24002b0bf3000ac0a64002b0bbd000ac0054005306950014c10740e0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc10041c33140107016d0041c2dfc19dd006f8280801be09ee006f8279801be0a3a006f8276801be09d2006f8424801be003a006f8425801be0b8a006f83fe801be0fd2006f83fd801be0a06006f84f5801be09e2006f827a801be09fa006f845a801be197e006f8023801be1a16006f8662801be0d4e006f8483801be0106006f850680dfa009f0d250027c140c009f00010027c08ac009f05010027c173c009f04ef0027c13ac009f08ef0027c26b4009f08970027c13a4009f04f30027c1fd4009f07e70027c219c009f08c30027c13dc009f09f10027c1574009f07270027c2f64009f06db0027c148c009f04fd0027c15ac009f012f0027c22ec009f01790027c013c00df06110037c245c00df) (ReplayFast.packedGroup 2 0x95828080256003a0095827b8025609e60095828e802560b8a009583f4802560ffe009583fd802560fba009582818025609e20095827a80256194a009580238025602e6009586628025601820cd08041c14040107001d0041c13dc010704f30041c1474010704ed0041c13a4010705c50041c1ffc010702a30041c140c010705870041c00cc0107))))
def a21 : List (Nat × Nat) := [(3,0x7883901800ba04f024010808003e81e407c011), (5,0x78839018009e04c824010808003e81e407c011), (10,0x1ac4aa80f107203501800bb04f024010808003f81f40f203e010007c03a011), (11,0x174038a0d505d82dc132090042008403e011), (20,0xfe07883901800ba04f026012008003e81e407c021), (23,0x3b5197438a17c0bc02000fa0790320134076019), (24,0xd625d00bf827813008003f81f409e04501f00ec04000e), (27,0xd621c5072030017409e04c021010007f03e81e40c805e01f008003e011), (36,0x381839010007f03e81e40c805e027813407c03b), (39,0x3f81e20e406002ec16e09e04c024010808003c80f8042011), (55,0x35807141fc0f107203001760b704f026012008403f00f8040011), (65,0x1c0cd601c507203001760b7048021010007f03e81e40bc03e010007c032011), (74,0xe046b02aa07141c80c005d82dc12008404001fc0f203e010007c032011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8390011c1844004703250011c13a4004700930011c13b400470c3b0011c1474004708c70011c269c004709fb0011c1184004707e70011c219c004708c30011c09e4004708a50011c148400470a730011c2904004706fb0011c161400470d0f0011c229c00470131031540076009a001d805180076060e001d82d7800760fea0090800ac1714002b04f7000ac1f74002b0071000ac13cc002b004d000ac1474002b031b000ac20e4002b04ed02744002e0b8a000b827e8002e066e000b836d8002e009a000b82ae8002e0fba000b83f9801c2000f00090003c1144000f00010003c3494000f05030003c1404000f02a70003c0a94000f05c50003c001c0017025f0005c07fc0017058d0005c1fcc001707f90005c288c00170a790005c29dc0017055d0005c1474001706db0005c13b4001704e90005c212400170a2b0005c0074001707db0005c002c002b0557000ac26b4002b00150011c2d5c004704fd0011c22ec00470a270011c05cc004706d30011c1814004706d90011c00e40047002302a3400561a4a00158003800560016001582ab80056083e001583fc80056135a001582e280056054e001581528005603fe001582c68005614ee001583f9800560a020015828e8005609da00158274800561092001583ed80056003a00158515800560aba0015836d800560a06001580008005614f2001584f8800560e4e001585118005608aa00158229800560012001581518005604560015814f8005613d6001582b480056162a001580258005602e6001585c3800561226001584238005609fa0015812e80056184a0015843a800561236001582e6800560b82001582518005609360015811280056097606548005c3494001705c50005c001c001707f30005c1fe40017051d0005c13b4001704e90005c28ac001708490005c1574001706db0005c0a9c001702a50005c07fc0017058d0005c29dc00170a790005c288c0017025f0005c0024001700010005c140c001705010005c002c002b05af000ac2d5c002b0cc7000ac13f4002b0847000ac22ec002b004d000ac05cc1609000b80008002e1a4a000b81538002e000e000b822d8002e08ae000b80048002e090e000b82f58002e04ce000b82e28002e054a000b80ff8002e0b1a000b853b8002e0fe6000b82808002e0ff2000b828e8002e09da000b82748002e1092000b83ed8002e003a000b85158002e0aba000b836d8002e0e4e000b853c8002e1446000b822e8002e04be000b82818002e0016001583038005600f6001580b98005612260015827e8005604ba0015861280056119a001583538005603ae0015864c8005611f209068005c3494001705c50005c001c001707f30005c29e4001702a70005c0a94001701ff0005c163400170a770005c0024001700010005c116c001704570005c121c001705eb0005c0654001706a50005c099c001705010005c1fe40017051d0005c13b4001704e90005c2124001707db0005c1574001706db0005c288c0017026d0005c00f4001705a50005c13f4001702890005c22ec001701330005c01240017067f0005c02ec1719000780048001e0546000780008001e053e000786928001e0a02000782e78001e00c6000780058001e000e001580278005600de001582ae800560e4a00158393800560db60015827e80056002a0095841c802560c22009582748025609da0095828e802560fea009583f38025610ce00958461802561176009585398025614820095837d8025602da009580bc8025602fe0082800ac3494002b029f000ac0004002b02a3000ac0024002b0063000ac01bc002b055d000ac1b6c002b04fd000ac1c9c002b000b000ac001c002b004f000ac1144002b0503000ac08ac002b0501000ac0a9c002b02a5000ac173c002b04ef000ac13ac002b05c5000ac0074002b0b23000ac0054012b04e9004ac13b4012b051d004ac1fd4012b07e7004ac219c012b09f1004ac22ec012b0a73004ac05bc012b0173004ac05b4012b0179004ac05fc012b0183004ac1814012b0083004ac2dcc012b0a27004ac224c012b0859004ac335c012b0613004ac1054012b0427004ac2f64012b0c1b004ac1484012b0523004ac1f5c012b0a0d004ac25f4012b0c2d028f4020e1186008383f38020e09d2008382818020e0a02008381538020e054a008382778020e016e0083813c8020e014e008382918020e122e008386538020e0a3e0083850681482002b0d25000ac1404002b05c5000ac0a7c002b0001000ac0a8c002b0009000ac018c002b0b23000ac0074002b006f000ac1574002b06db000ac13f4002b000b000ac001c002b004f000ac1144002b0503000ac08ac002b02a7000ac0a94002b084b000ac28ac002b0a27000ac020c002b00b3000ac02bc002b043d000ac02d4002b07e7000ac2e24002b06d3000ac1474002b09f1000ac0054012b014d004ac211c012b0bd9004ac1a9c012b012f004ac33bc012b0173004ac060c012b0605004ac10dc0b85008385158020e0a020083800e8020e0aba008382c38020e0b8a008385398020e19da008380b98020e02da008380bc8020e1616008383028020e0db2008380118020e01060095828e8025611860095844980256007205468041c14040107001d0041c140c010702a50041c1714010700c10041c2944010706f10041c1eb4010705470041c2e24010703ff0041c27c4010706010041c2f640d4d006f8004801be1a4a006f814f801be0002006f8151801be00c6006f8005801be000e006f8027801be0a06006f8115801be0a02006f82e2801be09e2006f827a801be0a6a006f827b801be0fba006f83ff801be0ffa006f8279801be13e2006f828e801be09da006f8274801be1092006f8425801be1646006f80378020e01060095837080256012a009b84648026e09ce009b84208026e0e0a009b80608026e008e009b83538026e025e009b84eb8026e02f20cec8023c1404008f001d0023c13a4008f084b0023c140c008f09eb0023c2f64008f0d0b0023c011c1615) (ReplayFast.packedGroup 3 0x760926001d8203800760fae001d80328242a002b027d000ac3494002b0503000ac1714002b04fd000ac0cdc002b03b1000ac1b6c002b009f000ac1574002b0395000ac231c002b09a7000ac27ec002b0461000ac09e4002b0cf9000ac0d9c002b024f01bf4002e000e000b80048002e1a4a000b82818002e0002000b81158002e13d6000b81538002e054a000b82e28002e007a000b800580056002a001d80ff800760b1a001d83f9800760ff2001d82b4800760e4a001d828e800760146001d82768007609d20838800ac3494002b0503000ac27ac002b022b000ac002c002b027d000ac1144002b0501000ac0a9c002b02a5000ac173c002b04ef000ac0054003b0725000ec00740047))
def a22 : List (Nat × Nat) := [(3,0x1e20e4060027812008003e81e407c011), (5,0x7883901800ba04f026412008003e81e4042011), (10,0x3f81e20e406002e816e09e04202000fc07d03c80fc040011), (14,0xcbe55406281e409e04c02280c005a029010007c022004), (35,0x32e97e038a0f107203781a80d005d82dc15e09804802100bc05001f008003e011), (65,0x756381997cc6c5d12aa071429c12e08803c41c80bb05b82100dc05e01f008002200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1701 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1701 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1701 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1701 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1701 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1701 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1701 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1701 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1701 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1701 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1701 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1701 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1701 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1701 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1701 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1701 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1701 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1701 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1701 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1701 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1701 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1701 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1701 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1701 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1701 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1701 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1701 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1701 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1701 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1701 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1701 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1701 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1701 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1701 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1701 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1701 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1701 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1701 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1701 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1701 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1701 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1701 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1701 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1701 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1701 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1701 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1701 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1701 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1701 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1701 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1701 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1701 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1701 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1701 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1701 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1701 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1701 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1701 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1701 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1701 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1701 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1701 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1701 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1701 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1701 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1701 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1701 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1701 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1701 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1701 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1701 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1701 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1701 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1701 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1701 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1701 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1701 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1701 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1701 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1701 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1701 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1701 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1701 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1701 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1701 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1701 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1701 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1701 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1701 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1701 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1701 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1701 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1701 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1701 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1701 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1701 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1701 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1701 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1701 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1701 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1701 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1701 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1701 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1701 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1701 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1701 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1701 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1701 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1701 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1701 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1701 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1701 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1701 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1701 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1701 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1701 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1701 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1701 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1701 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1701 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1701 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1701 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1701 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1701 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1701 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1701 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1701 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1701 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1701 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1701 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1701 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1701 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1701 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1701 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1701 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1701 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1701 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1701 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1701 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1701 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1701 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1701 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1701 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1701 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1701 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1701 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1701 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1701 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1701 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1701 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1701 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1701 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1701 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1701 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1701 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1701 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1701 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1701 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 26, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1701 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10138) : outRef i%2≠0 → outRef i/2<1701 ∧ newAt (outRef i/2)=i := by
  by_cases he0_79 : i<5056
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
    · by_cases he39_59 : i<3776
      · by_cases he39_49 : i<3136
        · by_cases he39_44 : i<2816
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
        · by_cases he49_54 : i<3456
          · by_cases he49_51 : i<3264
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
      · by_cases he59_69 : i<4416
        · by_cases he59_64 : i<4096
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
              · by_cases he62_63 : i<4032
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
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
        · by_cases he69_74 : i<4736
          · by_cases he69_71 : i<4544
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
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
          · by_cases he74_76 : i<4864
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
            · by_cases he76_77 : i<4928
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
  · by_cases he79_119 : i<7616
    · by_cases he79_99 : i<6336
      · by_cases he79_89 : i<5696
        · by_cases he79_84 : i<5376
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
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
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
        · by_cases he89_94 : i<6016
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
      · by_cases he99_109 : i<6976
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
    · by_cases he119_139 : i<8896
      · by_cases he119_129 : i<8256
        · by_cases he119_124 : i<7936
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
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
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
          · by_cases he134_136 : i<8704
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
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
      · by_cases he139_149 : i<9536
        · by_cases he139_144 : i<9216
          · by_cases he139_141 : i<9024
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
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
          · by_cases he144_146 : i<9344
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
        · by_cases he149_154 : i<9856
          · by_cases he149_151 : i<9664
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10138 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10138 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10138 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10138 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10138 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10138 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10138 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10138 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10138 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10138 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10138 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10138 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10138 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10138 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10138 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10138 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10138 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10138 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10138 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10138 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10138 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10138 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10138 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10138 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10138 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10138 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 37, newAt (1664+i.val)<10138 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1701) : newAt i<10138 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
