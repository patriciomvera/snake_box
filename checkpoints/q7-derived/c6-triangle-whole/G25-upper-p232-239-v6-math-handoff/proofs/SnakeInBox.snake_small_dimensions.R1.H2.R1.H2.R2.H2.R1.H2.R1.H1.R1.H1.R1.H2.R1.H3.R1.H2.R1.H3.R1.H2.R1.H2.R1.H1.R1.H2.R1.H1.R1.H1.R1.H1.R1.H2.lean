import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x804e0077fdc3313f3032f3f2832e3f241e73abc1e519e20118015ff5140c4fd8011ff40f248960f14b042c2831d2c2031b2c1431a7fcc2af24088f823d41d114244fa14101b906dc2f50bcc4f913c44f006d01b30bbc2ee0f281280f003bc0eec2e40b842e00b7c2ad0a9c11e06a01a6 else (if page < 2 then 0x3114c3c532d419311141e310d41d53d0ab32b08ab22aecaba4f64abc4f687d11f307d41f347d0505603f7ff44e9143850d51943d10f4137e4de83360ae82b94ddc2b84dc8d073411100341921c43d603d807cb113f4cb0d2c3201e23249073ac879e1e9a03280760148021ff83ab201c else 0x5722062817e04e810e03a8096019803e00154295bf4bed3094be9308540e061817a04280e6024806200e80014f8585161a493526053a205d816604180e20237ffe05c44511114499112444d47251d108441fd09041f93e18102037808a0168031ffe34a4d2734f4d28518950830cd41a)) else (if page < 4 then 0x7769e316e7d3114c41acb47e526749a526a749dd81672197376099187601d7f7369d01613984d73f5a0968b5b1668edb3d67e9bd96c0d9c46ed59026ec9bb06ebd8ff629d8a66b818356b69ad9671996d5e658df62ad7925e4581b6055558557a065818204480ee026806a0108009518 else (if page < 5 then 0x7fa1e9a7a8dea67951e597e91e537969fdd76d9dbc7dc9d6a759dd7072d9c7f7211c7e7de5c837ee5c2e70d9c3b70b5f6c7e45f6870e5b976e25f4e6e49f477d29a807d01a817d09f6166fd43c510543e7cc19767c85f207c79f197c518567cc5f2c5f95f1b5f91f177189dd3717dc71 else 0x46f8e6d382814a2250149224880d0c802e907581ac048609e82380004dc5665597165258dd635587161857255c056c15a75645569547550d54114f953414ac50a93f74f9d3a34dbd1af44b90933f6cfab3ae8e7737d8d413120b192b1890f22907ed14403d20aec1f105c5fc77f21fba))) else (if page < 9 then (if page < 7 then 0x2b70cd87d050e636a4da44d5d35f45fd1607e55fd37f49fec7629f5a7429fd87f3dae96ba1abf7e4d3707085c0c7a01c157695d5c6d95d556b01ce76addce37865cdb5f51cd95ed17b26ac9aaf639d790533958a58553f63f613f44e8158430b907730952d52ab92182a90e762264e71 else (if page < 8 then 0x21cbbd0721f1006fce5049ac08c7aa1e1f4c5128d55c1af166b8dc506c801e64f4185416919a6d5d326236cdfc758208f002d7cb00308882210880220555352d9446565d4fc531541201393d158c9e7d4b45e2a48556595936095825208d823208b8226085820e0800091c942bad7f2 else 0xe612804d6135a10f043a111046712a1181460c439129c4c4086c1fc0d1c8630db5da77a95e6761c999264b5ad172a1f8409459cc7b79edf7b85eba673587d73e1f12676de746ea9ed37ae5ed87aedaf853b1bca66b43a76251ca4729de6e59999d47b51ed67b5d996653167f5a35fb7)) else (if page < 11 then (if page < 10 then 0x1cbc3460f35b90516d45708194ef1228d8d7294ac067381f6729862428c902548450e070654b1535d4b97a5caf92ef82592aa014749e03450b608eb0b593477594e12656de946219b7166c9e936e6d6fa7e31491198d16945c485b36881bc0c35c1a4a153624cc436650cc4b13694e52 else 0x305030711e0871136c5e521c04420c1907641d4aab45151ff1cc42161905a84275449244848d37a499e12c3d59d215c2370c954bd0a40fd452d03700dd4d3502d46a20a4508a6da1b5a64cdb634ef533051b199a0fc4643062551027de09602245dd02201426d50303071013482657df) else (if page < 12 then 0x12adf970240d564b9cd5529c53500fc146b09884402bccbd121402a30f54d71359034c1e641f3064c3801894d920e10be608685f421352494bdd8762b64c3e508d7c26d88d312918fae4214c3f61fdda6756015e758d5e4577587a70bce31261c46301f443f23444e00de833d35d470b else 0x1cc1274657485657c9fa155ac4253481eb7304845209a1de347e84437f559940fd98f11fc88ac71d9edd4b78b6651bcd9b05189c23304ba31fcce0659bdcd2620c746409885c4da44267044d24119440463210ac7cd9592514c21505d17ea733dcce513d4d30731aa004d9fc028b158f)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x22c122148781870ba9103139031508f037f0df0cef768deca18b12465aa173c10402a46435cca18502fd284d6306b315d7716dfcb70cc03011911f51308dcb442c180058d30043ed22f6dd00405b156c678fd89a63297f65b0c80b5b2166a4b15ed5457820e75e88e37ae06806a75230 else (if page < 15 then 0x6f6cec374adc3417b9b196aa1b986979d3f10f908e649042467e5c307061e7e13f173f45490591e3c22f0af47de24254d80d099e56428aa957bdbfa22ad936003c20f635c83f3604d9c8241527565406c0195062127446d035c0f1217c0992374a510d3c4411b844d4195d02c21143e4 else 0xf500bf01e969e0235a1a7e497435da5e827fb9e5b67f9eb47275eb35c61b0c6d35b397b15b345101dbd14e5a367da5a266fb5b960069f8a77b96ad5df1c817dd9bb65821f777209f807e69deb71f5f897f281487955d734715db82a09ebc5d18cf61beccc61d282d3790531c49e933a)) else (if page < 17 then 0x67152547d35e906ea528c6d9ddbe7945f16756554f67f160159183c250e4c2f6b99bc05a3826f63253677901e83080822a0a78a666365eab5841c171d25afa7b4049810c01f201ddba47b80ebd45043932bc84456989935707cd2d7a14b1872a56f75e25c56674c79512085d62b1127d else (if page < 18 then 0x34b960e68fcc46008c48368591f1365d163690562003011765bc1ec668e13484c9d7427a041122b55c7334ada59131511678d1a196481bf3647d9a845a914c60b48cf01048a1618c91004f9dbb3ee8df1377cde537cd13e4609b6b6a9dc805b6029607902c201b5d64360d4a2291c159 else 0x2895ac1591188904ed2f8311db9e7d9813d0700a0e6779b43610d4a36f9db934ce1e4e2f546602e9193e1e2c06903c193859d57091c94da06a95b1713cc41102b1d6b4594dbd6559f7e181cbc177604af775db402bbd75c6ab04d80b1433c0b30469497ca753341af6710cd90363c7f6))) else (if page < 22 then (if page < 20 then 0x70f5c53700078e2529c121f8c0b61ca1ddd109dbe5363006101484d319505f74911d5740d573318b44cb00cdb64667c30b600170a5580796007c4d219f96a61c01ed2577de325a60ced10a04931e752430c05c6d0c99b5d17796f378e19ab1965e3a1d64cf7496868a17e12f51a1d87c else (if page < 21 then 0x28b86f31c0879714d89e51408db70e3038527c49f00620bb133e573541857d35bf9e4b6f81bdc7d15af06f918cc2c4d7084cf9bfc6f99c32653dab11c99dd07505bfb6c8d22670115565cc91721230843255547d6fac7207135b1b1ed9e2f1925b585109ba06d144f26c683f31c8d486 else 0x4b34e2854c1537576d540575553b406483857452a647b15e037b8baa685c15f27bccde1ecc7b01e407af1c3866f0f685fa195863104ac6e30afc3c318c03aa36bd56527d87c11c84619190863e1869b1c1c303541ac07e1352c7e4026c68119dc6391c5c5d9025484b465cfda423d18b)) else (if page < 24 then (if page < 23 then 0x6d98cc340f8461107c09c4c39bf86fc56640d2c66908d02fb17ec20b19a96e75b4171f68717c41318421017c484377447f6fc95672a0110a27d0a1f711124012646a6123848b10b03db4f403f4347d70202807241bc806f24c5ee314812582288b9e57a85c957a5f737b95ee47b99449 else 0x6555db77b9dc0637698124685c0a4681bdd7025c3f1b9db017d11b4176bd78d5d346a97a3d7545bf190c5cd07ec6a8d6535d601306ccc06627757611ec87b15e7d706412409267f568f0d80fdd11f0ee83bf8efd1fc4a1862099da7169d5a763dee2394cdd0158da201c644481c9db59) else (if page < 25 then 0x475c0c80fe0672063da403320fea45603f72b358276180de85c156897b256e3692cdf55ebcdf0415502b5b79a025bf5bd66815b3b3734dd1744d69d0369dd6600cdcf2e9c9fe66f47d31051f7c7ab47ea57ed10958015ff57f95fc57f41bb09984136c11b44547047d36e40ef33240d6 else 0x827d60549a1d2146659a46f786d57cf9aef5ffdc4061116035e956f2651dc225811b691fbc40b191971a2a89d9d5d216021e70a9f67a59ee662d98a0df469e5b6d7471a7c4ee5c651965a483dc716013904e96eb6db002f5c9169a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x7d99f667d99f667d99f667d99f667d99f6658218e07d99f667d99f667d994e17d99f666db5f667d99f667d9907e19ecd107d98d9f44c0b955814b920cb58dd0005ccf2f68f7f18dca87538912d18c1be926c45f119d5ad46395bc516d8d9456f48683680c976ae0d0f2e3d12e44cd575 else (if page < 2 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f660f29f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f665e81f667d99f667d99f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f6659a1f667d980557d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66)) else (if page < 4 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else (if page < 5 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f6600a1f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66))) else (if page < 9 then (if page < 7 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else (if page < 8 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66)) else (if page < 11 then (if page < 10 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66) else (if page < 12 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x7d99f667d99f667d99f667d99f667d99f667d99f665f4df667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else (if page < 15 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66)) else (if page < 17 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else (if page < 18 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66))) else (if page < 22 then (if page < 20 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else (if page < 21 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66)) else (if page < 24 then (if page < 23 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66) else (if page < 25 then 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66 else 0x7d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f667d99f66)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x9684765a119968447b01780ac017ac07602d015f602d015802f580bc05a02bbc05a02b005f602f01680af380dc04e007ce037017809f7017809c00f0807c03a0118f84763e1198f8446f808403e00f8403e017007c742331d088dd010807401b7404201d00ac201d00a8036100f80740376c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806fe01d00d802e32111b201900a8026b80dc03e017ae03700c805f700f806402ff00c805c00fbc09e02f007d1027804401f3c05e01f007cf017803c00f7807c01e0079e02f007802ef00f803c0173c05e011007cf00f804401f7807c02200fbc02200f003fc02200f003de011007802fe011007802e680b403a00db403a00d002cd016804401b3403a011006da01d0088036d00e80340173402200d005da011006802fa011006802e881240220099201900880272011004801648044012007c8044012007,0xa840a6e0a580a420a1509e709ba098c095f0932090408d608a9087c08660850083a080c07df07c907b307850757072a06fd06cf06a206740647061a05ee05d805aa057c054e052104f504c70499046b043d041003e203b503870359032c02ff02d302a6027a024c021f01f101c301960169013b010e00e200b40086005a002c0000) else (if page < 2 then (0x3e81840ba01dc205d02a8077e81840ba055c205d02a8137e81740b601dfa05d02d8137081740b601dc205d02d8136040f206102cf902c8124033e40c205900ce102c8124033e40b205500ce102c8154033840b2055024e102c815c033840b2057024e102881340234409a049008e1028813c0234409e049008d10278134023840a204f026d3c25f4f088d380dc05e028013c0940460076781bc09e00fcf02f813c01f9e06f02f813f6813408a00dba04d02280376817409a045da04d02581167813409600bd20490228026c812408a009d205902481164811c08a009d20490238117f80fc05e01ffc06e02f00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc05f3b097cec23f7607b01d806eec0f603b015dd80ec05601bf603b015806e6e11f9b01d807c03801b80c804c016b703b80dc02f6e07701b809f880c405a011e203101780465e12d97847e5e11d9784665e111de02f015809e5a11f,0xaea0abc0a8e0a600a320a0409d609a8097a094b091d08ef08c1089308650837080907db07ad077f0751072306f506c706b1069b0637060805d905aa057c054e052004f204c404960468043a040c03de03b003830355032802fa02cd02b702a102720243021401e601d0016c013d010e00e000b2009c00860070005a004400160000) else (0x4081fc0f606fbe85c6fa161be84eefa12fbe84b6fa11fbe8476fa119be8446040fa06d02ec081f40f606dfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d816ef2171bc8586f212fbc84b6f211fbc8476f2119bc8446040f207702cc081e40ee0758103f81e40efe40ee05701bff03c81dc06ffc0f207702bdc42c3710a7dc425f71096dc423f71088dbc2b3fc0de04f017ef033813c05ffc0de067017ef035813c05fc40de04f017f1037819c09fc40de06b027fd036819405bc40da04d016fd03881b405bb40d604d016f9034819409361097d8425b6108fd8423b6108cd84223fc0be04f00fdf02d813c03ffc0c205f00fe102f813c03ffc0c205f027c081f40c205dfa05d0268077e81740aa04d,0x8b708880872085c08460830081a080407ee07d807c2079307640736070806da06ac067e06680652063c0626061005fa05e405ce059f05700541051304e504b704a1048b0475045f04490433041d03ef03c1039303650337030902db02ad027f0251022301f501df01c901b3019d018701710143011500e700b9008b005c002e0000))) else (if page < 4 then (0x1fe0bf05d82bffc17e0bb05bfd02f81780bb05902a8135f60bb04d80eeec15609b01dfb02f81700b7059029812dec0be05c02dc14c09601b7b82dc12e037f705b829c06fee0bf05b80dec415e0ad054f782c415e0abb105782ac11fda0b10568237ac1760af055dd82bc15608beb05d82b4157d60af05682afa41620a9052f382dc1520a7b7054829c10f5e0a9053821edc15e0a9053f08284132091e10508274123c20a104e82678414209f048f0828413e099a104f8264123c20a104f82768413e09d04cd0827c13608fdb05d827c1377609f04d822f6c17609d04ded827c13a09bbb04f82741373e09d04d822f64132095044d0826412a089d705b827c12fae09904b821f5c13e09904bdb827c132097cf057827c11f9a0ad04e82373415a08d042ce824411a08bc90548264113920a90448216a4132089042e482a4112087a9048822410f0207d0388186040fa079030dfc2f37f0b0dfc25f7f096dfc23f7f08edfc2337f088c081fc0de05f,0xb6d0b3e0b0f0ab90a8a0a5b0a0509af09800951092208f308c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b016c013d010e00df00c900b3009d00870071005b0045002f0000) else (if page < 5 then (0x4041fa0fb076ff83ec1b60bbfd07d83ac177fe0fd07d82effc1ee0d705bff83dc1ce0b7ff07b839c1aff20f706b82dffc1f20f705bff83e41ee0e7fd076833415bfa0ed07282b7f41da0eb066fc83a41920a9e90728324153f20e907282a6020e10688287fc1be0cf04fff83841be09fe106f833c13ffe0e106f833f841be0db04fc041fa0e106efe837419a09dfd06e835413bfa0e106e8277841ba0cd04efe83841ba0cdfd07083741abc20dd06a8337f41ba0db04efc83841b2099e106c8324133f20e106c8327841b20d504cf083641aa0c9f906c835c193c20d10668247841a20cd064f0834419e091e1068833c193c20d10678337b81bc0d0067832818c08ede068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bbc19e0cb063ee833418a08ded06e833418bda0d10668317b419a0cb062ec83441920c5d9064831c18bce0cf063821f9c1ae0cf063eb833c1920c7e5064831410bca0d50648317341920c5042ea83341920c5ff05f82bc13ffe0bf05b82befc16e0af04fff82fc17609f,0xc5f0c2f0c000bd10ba20b730b440b150ae60ab70a880a590a2a09fb09cc099d096e093e090f08e008b108820853082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a6045003fa03a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1d80dc0679405a0259c047d00a8016a806402b900a8017a01900adc0275806c0172c01a00b9c02e0079c01200794012005ed4757d846afe283138a044808207fc0fffa07dfb03dfc81e7dc0efea075ef037f681b7a40d3ce067e5032f081877c0bfba05ddb02dec8167540aba2051cd026e5812f240938e047bf01fd880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c68036240130e00785002c041fe0f9070c041fe0fd070fe83ec1da0dd,0x60d05ed05cc05b9059a0579055a053b0529050904e804c804a80488047004580442042c0416040103ec03d703c203ad03980383036e03590344032f031a030502f002db02c602b1029c02870272025d02480233021e020901f401df01ca01b501a0018b01760161014c01370122010d00f800e300ce00b900a4008f005f002f0000)))) else (if page < 9 then (if page < 7 then (0x23c05902b80f804001f00d58010006102e013c09a02000ff1419a0c9b802000e2068027812406002fb002000c205e02e01400416003081780b80580280082fc07f03d01d80dc05e01f5f810007f03d01d80bc03eb802000e206c03401400617004001c40dc06c0278134061fa0f506afe83d41cbf20f5072fe83e41ebde0eb055f783ac197de0e7053f783a41cfd60e5df06b825f641ae097dd06a8257d41ba0d5e406a033018a0840227e82f413b7a0ad04efe82f41777a0bb04ede82ec15bf20b9054dc82a4133720b7054fa8257d414b4a095bd052dd82dc167ca0a9052d4829410b5a0a9052ea825410b3a095042ea826412b3a09904ae582341172a089042f903a8157c81d40cbf40f2075f606b025ef03580af681ac097a40ce047da069032fd01e8077e80f405be80b403bf407a03bf203900cf901c80df901b8067a8096500ae6025,0xa2e09d70973095008ec0895083e07e70790073906d506b30691066f064d062b060905e705c505b0058e056c054a052804df04bd049b047904570435041303f103cf03ba03a50390037b03590337031502f302d102af028d026b02490227020601e501c401a3018201610140011f00fe00dd00bd009c007b005a003a002600130000) else (if page < 8 then (0xaa801f008803c0090007d03d015407602000f80765c03e01b80c005e02a008801fa01b00d006483181891e01f00dc04001f00d004400f2c02680f006002d01500938a0b701bd54017807c01e0048003f41f40f40668314179c4059f1417603bbc02000fa07903b01a0071d00dda06a0330192000f807083701a80d00640280131dc0be05782a814c08ee006f030017c09f04e02681300960104b807c03701800bc05400e003d540050018009b80bc050027413408caa8085005001ae008003881b809e04d01800b7c01d00c005c02b81580a90530290061fa0d505e02e01640a404cdf010007d03a01b00b803c9b01bc0ce03e01c00dc064016fc07c03d81a80cc06402d008bd01d80e50648310153bb0d5fe40e406a03481240440120050018009b80cd05e0274134085e405a02b015004401200500180097903a00f007003201200525a07401e00e006402400a4640e803c01c00c80480148e81d00780380190090029c08dda0e00306da35783581a805602a6b0343833809dd00e2a0ea07301a80cdc08db20da02d6d835783500a9ac0d0e0cc0265540450210014004d1065d0640123b583e00f1c405d710075c405b71006ddac1fc07eed60fc03e714376f0236deb0344eae343e8832fe8632ee342fcdf82e8da62bfd54043021000c004fe07e03c01c20de06e03401800a09d01e807c03c01d80a80359c09e048023c114086,0x10100fd10f6e0f0a0ec10e5d0e060de30da40d4d0d370d140cbd0c7e0c0d0bc40b470ae30ab10a680a3609d2095508ff08a8084407e207990781070506bc064d05f6059f054804f104bf0473044103f503c30391035f032002ee02c902b3029d02870271024c0227020f01f701df01c701af0197017f0167014f011000a000490000) else (0x25803c01800b40540240065e00f207603a01a00b0038bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f007c0340160074780bc02000f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01800bc0540260075c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e0064700b803c01000740340148e017007802000e80500190007e83d01d60bb056c001fa0fa07a03b01770007c83d81e80c905c7082e013a09904b02238417c09f04d025811db80bc04e826812808cf606f03601ae0c604b4001c20de06e03401410007083781b80d80684600b002000c8058011c00c005082701300908083f01f00f00700302020fe07c03c01c00c08083f81f80f80780302000fd07a03b01b80bce0060028413c0980487402e01520a60520223d81dc0e8073831814dd80dc06803341940c4f006002c415c0ac0484001f20f607a03a0171f40de06e036c19409aff07d03d81dc0de05f7e83e81e80ec06e02f2000ff07d03d81dc0be8003f41f40f406e02f3e01b20d606a03201317804001e40ec06802c7003741b40d40660273b81600af055029811d2c03600c005a02a0067403601a00c90620223841bc0dc06c03401410007083781b00d00504001f20f4074036017190098048022410c084e0060028413c09c0484001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817dbc0be050027c12c08eec05e02b41540a40466602b013808d04502133015809c04802341090007e83e81d80dc,0x135212fb12a4124d11f6119f114810f1109a10430fec0f950f3e0ee70e900e390de20d8b0d340cdd0c930c490bff0bb60b6d0b240adb0a910a4709fd09b4096a092008d6088c084307fa07b10768071f06d5068c064305fa05b00566051d04d3048a044103f703ae0365031b02d10288023f01f501ab0161011800cf0086003d0000))) else (if page < 11 then (if page < 10 then (0x58010006102f015c092020008c001840bc05c02800c00400110070032f808003e81d009a04501e0036000f907083781b80d004cf0235781fc0be054027f0235781840be054027c4009e0300100044018008e046af03c81840b40598f01840b603e01d808003e00eb002000fa06102a8140092020ff07083701b00d005070235781e40b405900cc001c20de06c034018009e04c0243c018008003a01a00a004401c00c0047e83841bc0d806802838811e02d80bc03e019008f1023c07f02d808003e019bf00ac01663405b00db1a02b805d0007e83d01b60bb04ef0235781680ac054e046c306a81680adc08d5e0d702d0152000fd07a03841b60bbe284e80f403e01e00ec06e01a8e01f40aa03b010007c03b1802c00dc04001f00c8022f007f03c81c409203700ccb007803001680a8022005bc02000f207603a01240711002480c004001100700325e04a015006801c00c005de40ec05e02c015c08c0168e812805401a00700300177e03f81d80e206102780fa000f907a03601920a99601b0078030016808f9419a0bc05682a81190007e83e81f20cd05df3832416e0a90520222000ff07c835416e099ee05f02bc1540a90474001fe0fd07a0334177fa0d50500274135a809c04c0254109f80f807a83901a9c4067813e3c07f02780f804001f00d0046e00cf04001c40d805f02780c2e008003881b00d004f0184600c205701b8080032014b002000c205c02b81400411801b8080032014008801e3805c01e008003a014005c001fa0f4076038417609dbc02000f207603a01600717e04001fc0f407603700faf808003e81e80e806c01e4700b803c00e806802800cb701f80e006f035019809d2e03700f806002f013003ac008003081700b00500104b00d803c01800b4054024,0x144f13eb136e130a12b31267121b11c41178111410b01067101b0faa0f2f0ee60e8f0e380e130dee0dc90d7f0d400d010cc20c780c140bbd0b660b0f0ab80a610a0a09b3095c090508ae0864081a07d10787073e06f406ab0661062505e905ad058a052604c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x4001f40e805b01f00ec05401d9700f8076030017809802200b8f017807c03b010007c03a00e8003e81d00b603b01000740292e03881ac07c03b01800bc01d0006102c013407801d00a00463806102d80ec04001d00a4780bc03b010007c02c00e9600ec06002d01200440177c04001f40f206b01d80b6f808003e81d00d603b016de010007d03c815c06e019b802000e206e036012408a030c680f605f02e016409601b58010006102f0160092020008ee02800f806002f013008002200e00444009e04901800bc040019008f101f2091aa81c401800bc05a01f00e80678808003f81b80bc03001780a803e00ee806ed03f81bc0c802fe201fc0ce03801800bc054016fd07a03ac1b80cd05dee02f013a09a04a02478808003e819406002d00df5638181f40e206d0334001840bc05702800dc04001900a554088014006002f0100074022008f405c01f00ec05a02000e802f811a1c19c07f02f8152aa009c01a00a004e3405702b007602bdb46af070836413205602a7401e00e006403001680a8048014006710232030016809004001d00c8033811abc0fe05f02a007eaa0538220084037017809e04d02280c0040011002554088013c09203001000740235500320110050027a01bb40fa06d03300b78810007c8324152099e203e41ae0be05302676c19a0bb04e8250119c407c832415e0a904ceb032e8714098048be02000fa07303600f3b51abc0e206f032013f781760b704f826813208eaa8110028013406002000c804401d55022004f02680c0040019008d54026804401a006bf02000fe073037017a3807d02d80ec04001d00cf3e376d54027804401e0048c01600920380100064028011aa802f008803c0094009203c01800b405402000880178810007c83a01b00a004cc400a004f01800b4040011005c4009e0490180080022007880140060020008803800bda8e07d80c505e02b4154085,0x15c3156014fc1498143513d1136e131712c01269121211bb1164110010a710430fc70f630f400eda0e5c0e100dac0d630d1a0cc30c770c070b940b320ae60aa70a680a0f0993092208d6082f07c9078a073e06f406aa0661061705d8058e054204ec0479041303d4038a0333031b02dc0278023901ca0173010f00b8006100490000)) else (if page < 12 then (0x9700f807603001780b404c00ed6065d0e28356aa013c05e00f0025fc10007103701840bc04d02280c0041d00e046af0bf02000fe06e03201780a803e01ddfc10007103701840bc04902280c0041c08d5e16004001f40c20500278080033d00d5e17e04001fc0fa06e03201780a803e8801c4092030010006402200ed5e0fe03881bc0c804fbc046016e08003c816006e02000c80237017807c030017809804001f00b003adc10007f03580f007603701800bc035c08d5e5540e204bc0c202f00f8077811abc23006102d00dc03e01900a554028013c07603000e8064022009fa05002680c004001d00a004401d0007d03a01840bc05b02800ec0410007903a01840bc05c02b80dc041b807c03b01800bc05a02400700322208003e818409a0300168046aa04600b00370100064014008aa80e1054826412c01d00a801a5e03001680a804001d00d00322004f02480c003e019008d800fe07d030813c09a0208e017007602000f80740191f04001f40b603b010007620050016808002200e0044780c204f01f007c02c0118c016006e02000f80640297804001f40f205802b80def808003e81d00c205b01df403601520a604c82581111e03f813c05e02000f806af808003e81b00aa01dbe01f40f40710308137d01780b2054826410bc407c832415a0a904cf0235781840be05400fc600c205501b807c0332c03e819406002d0155f010007d03d019405b7c04001f40f405500efc83241520a60520223fc1d60cf06682ec15b0007f83e41ca0b7054cb006002d015007400bfa0e50668324153cfc1fc0f003f01c39f83f01e007c0387c838413a0990444001fa0e5066827781808ef015804001e40ec07403001580a803800c4b823c0b703700dc06002f010007c03400eaa812e037019c07c03b01800bc01c004e201d8070030017809804001f00b003bc81b80ce03e01b80c806002f015005a000fe07103381780a003e01800bc01de807c03b01800b405402000e806801940078030010007403401400880380190007d03d01d00c205c02c0140078020b002000fe06102c012403e011,0x17f817941762172316a5160b158d150d1480141c13d0135212d6125911e611731100109110210fb10f420ede0e780e120dae0d570d000ca90c520bfb0ba40b4d0af60a9f0a4909f209a8095e091508cb087f083507eb07a10757070e06c5067b063105f505b60577053b04fe04e6045b03d0035002d2025601d9015d00e100640000) else (0x2c007d03081780b00490100046f008003c81d80ca04501c7e03c01c80dc06803341880ac0465f416e08003c81d00b003c01b80c804001900a70307801c38810007f83f41bc0d7e0607203501980c910028013406002d010004401dc401f807e000fd07a03ac1b80bc9601f409a03001680a803b1e02f00dc05e02000f806401d1104001e40e20490100064011c405f82bfd817c0b7053025806dabc23c0e006a015009e03e010007c02c00ed6065d0e28397880de04f826812c08e88018409203000c804401dc407d02f817808f045ff03e41ea0c0008c600b005501c0080032016e202fc13fc407f82fee8027813809003081700b004f01f00ef1a037819e0be04f825805c01ceac6af07801fc0de064027eb032e87142c008003081780b004f0104b007802f01680a8022005ba009800c5d004f007ae80270039fc0fc07c8300023740b4e022bb04f826c10c084d906a82f01700b20527c03c01c80c805c02c01520a40445d004e02600420118003e81e80ca03b01800bc05b0007d03c815c06e02000c80531a02d815c07f01fc400c204d01800b40400110074001fa0f406682b413bc08d5e05f02a013c03f1e030813c07c02000f806801df409e04d01800b404001d008803b7c17409e04d822b801bc0d4066030014409c04c02400bb58197438a0cc0646b032e87140cbac0cba1c5038814409f1002800c003a011007002358197438a005d6065d0e282174419a0c505e02c015a0a4cd06583141780b0056829358197438a061028813f58197438a0558c016007002000c805000fe80bc05b82c815a0a904a7803801800b405402000c8058022005e204001fe0fa077037a3007902a80dc04001f00ccf824411e065,0x138e132a12d3126311cb11a6115c111d10b91096104c0ff50f910f2d0f0a0ec10e340e020db80d610d170cdb0c840c610c3e0bbe0b580aff0a7f0a280a0309de09b9097d0958091c08d30863082407c1075e071f06bb0671062505c105520516049a045b042903dd03860354032202cc0276022a01f801a1014b00d00086002f0000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x8c03e41ec0e805c01d404001900b5f810007f03c81780b603b01bdf810007f03c816c09e03b01bd5409601b0076030016803000d4007603000e806402200e005ff03e81e40dc05e02e00ec05f55038812e04281b806002f0077100dc030017808003e019005f102780f805e02a01000440111f01800b405402000e8068019d406002d015008003a01a00671026c07902b80e004c01fe283fc1d60be05d82c815b0007f83f41c80d406782faaa07102fa05800f80640237804001fc0f205802a80df781760b7050027c11c084de06782ec16e0a004f82122006102680c003a0110075540e2047803e0190088027880fa05e02bc13e08bfd07582c015e0ad0524700fa04d00e80640231c01d8074032011005c700c205b01d8074033cfc1fc0f803f01e3880f605782a412dcfc1f00f003c01c3880fd06d82a813ff60f70778392000e106f03601a009d9701c80c804f01f00dc06002f015004801c00a0024780bc037010007c03400ef605f02dc14c09f04380da5c07f02780f806002f015003bb587101fc0fc01071007e02fba002d0128048014006bf05540e2024404a005ed617c07e03e00fe05c01ddf810007f03c817809e037017df80fe079038817809e03e01bfe83ec1f20d905d8266bf00dc0320170050012bc13e08f04267827c11e0848003fc1fa0f506782f816f920a904502279419a0c905c02a413a08acd056823410d9e0910478212bf15540259e0af04782122810c084fd06d82f81760b204f80ebfc1f40f9077037817d7004001c40d604f02680c2c014007003001000640280110070023e81dc0ec075833c19a0aae204d80d206701f00e002d0007e83e41d60dc05e702357955023c11c03080f807601f00e8047f41f20bb05c02c8148094bf02000fe07a03c813c07c037,0x146c13fb1397133312cd126b120911a3113f10dd107910170fc00f690f120eb90e620e0c0db60d5f0d060cbc0c730c290bdf0b950b560b190ada0a9d0a6e0a24097f092808d2086e082f080c07c00774071b06b70653060a05be058f0560050904da048404550426040103d203b0035a031102ba023e01e80191014700ba00640000) else (if page < 15 then (0x3880fd07c82f015a0a904f82771a071005c02c01471015e0ad054f102000ff07e83d01bc0d404efc03001780a804c02000f806802c011e203f41c80b005682a413a099f907282f01700b205682538810007f83e41dc099e202b4152091e202c015e0a98f00f807602000f807402c00ed0e0fc07803300e006d016e002f013c09d04d026012809004644009e04d01800b404001100771013a099048f102000ff07e83e81dc0cd04ec001fe0fd073033417609dff07e83d01d80dc05e02eee8155038811802c00e005e02000c805801ffe0d406782dc14009f0425c010007903881b809e0490185c00f2071037013c09a030016cb80dc04f01f00c005e02a008e102780f806e03000f8064022008ba012e08800f806002f0100064024011007003001597438a0f0028813c02374013c09801b805f81197438a05a02b5001f00c005e02a013008002200e006708324132096048eb03341760a004e822ef008003f81e40aa03700cf6a35783c00e1fa0cd05682a814809d8003081780aa05001c0080032016fd06682f013a09a04c8233d81b40cc06401100480140060025001f00c004001f00d005802200e0046e02f017609d04a0230117780b003e01c008003e01a00c8058029abc2c00fe04001840b005002781140416006782000de06102c013c041da8e826afcba1c507001a80cc060cba1c507801c00d4066aa811e02f00ec06e02000f8038009d0023c07202f015007c037010007c03a00e0027563819ac0cba1c50b802000e206e02780c005bc08d5e11104001b80c2054027813408a02000763405d02b00dc03e01d80c806002f00d003aaa04440dc05e01f00c005e02000f8064009c08d5e55408f01840a8037017808003e004bc046010007903a012408a02000c8052aa0140078038018007c03a0190088012000f2074034819c0b003e01b80c802d7808c02dc10007902c00dc04a02000cdd01e80dc03e01d80c005e02d0070032320bb03700ec06002f010007c02c00eaa81c40b0814006002f010007c023e40ce04f02480f806e030017803a000c205e027812406002f00c8047a01bb438808003f81f406002f016c001e40ec07402c008003201600a79028012406e03000f806402200e,0x194e18ea18ab187b1817179c173816e216981668163815d4157b150b14a71477141313bc136612d91283121f11bb115710e810410ff50fb60f770efb0ebf0e760e1f0ded0da40d340cde0c6f0bf30b9d0b210aa10a3d0a1809cc0980090d087307d9073f06b206250598051a049a041d039f032202a4023101c2015200df006f0000) else (0x6102480e006001900a004401d74025c072037019009e03e01b80c005e02d0090013a01bb4aa812e037019007c03b01800bc01c004de06a02f814009f04c823810955009e01f0078013f41c20de06b8340132091fd07c83b41ba0d5ee06a034019e0be050027c109c80cf05f02c015e0ad0424001fe0f607083581a80be05df101fe0fd07cc001fa0f906f83501780b8e2030013e099048c001fa0f707a037c1a80bc8003f41c20d4067832418a0a08003f41e80df06b0350179a80cf05f028013e09904271013e09d04cf101c209f04ce002f816e0a004f8267fc1f20e4070835019e0bee2038413a099ee07203781a80d0067832411c04efd076839815b74038801e00e0042000e106682ec13a091e106e835819bc404f8274123c4070827c13bf20da06c82675781c80d406603200880140060027f83841be0d4ff077839015fdc0e405f02bc1520a70470213901bc0d0067832818c0af04270837c1a809fe106f835019fc407f837c1a80b8053026fab81cbfc1be0d4067ff837c1a809fff077839019ffa0e106e835bbc1c80cf057ef835019e09fda06b0353a81cc0e4aa812c03600ec06002d0088017fc1f20f4074036016ff20ea07482a788033e203fc1fa0f506782b78811f04001e40d00610100067f41f40f40760384179c407f833c14009f0424e80fa05b01f00ec05401f9700f806002f011807c023c404001fc0b602a010007e5c07102780f805e023008dd02bf155023009e04c02400b00370054001fe0fa070835c17c0b7be02000fa07a03c81340797804001e40ec05802a80e38803d,0x122311c1111a1080101d0fde0f880f4c0ee90e930e2f0dff0da80d6b0d140cb00c590c030bd30ba30b5a0b040ad40a640a3509f609ac097d094d091d08ee087b084c081d07ba0757072806f906a2068a065b062c05fd05ce059f0570054e052c04c6047d044e043803ee038a034102f702a0024901f2019b011b00c4006d00160000))) else (if page < 17 then (0x7f038419e0a104f823fb585e01fc0f804001d00b0037e106d03641930007e83b01c20de06e03401920bbe203f41da0eb05f026bb587102f00fd07082000f207403400e2000f907a03241520998003f41f40f407302b6000fd07c83601ae0b78003e41e80e7070033c18e0c58003e41e80e705b82a7579740aaa0e00306002f816e09f04c8247b583f01f0081038f6b0e203d01c207e03e5d00708334178099016804401bc80e106a033c19a0af042013a000fe07603701840bc05802800f803bcc0c8063825fa81980cb04de6032c1380900468212fc044015809c048014006002000477833019609b04563405b02780fe03f8003fc1dc0e406f035017c0b78003fc1dc0e406f035017c0bbba009c04c013c070030010005802200c0045d004e02600a003801800b404001600880229c06e02f013c09404902280380137808c02000f20760248114040019cf06502ec15e09a046022e000fd07a03981b80c505e75635781cffc1fa0e506682ec13bc08dda5d00e20084023f00f706c83501900988003fc1f40f807383781ac0bed6065d2e807142200ad04e823409e030010003a3c05e010007c02600eba0555003d5409701b80ce03e01800bc05a00e0027141f40be05e02ec16409aba01c407c83841818d03880ac04880ac0510007f03b01c40dc06c02f014007c030e046af0e204700c205c02b008003a00ce204e80fe06b016806b811abc38817c08f02000fa061010007c02c00ee202bc152091dc05d82741340990464001fa0fa06a82f013bc08d860e002f813c03f0007f83f41dc0de05f02eee8027813805b00dfe83e41c20de0680283901a80d10678314122084e407083501a20cf0628213880ff07c83941780af054827f880f907803241800ae05482641217403880e104c80bc05a011e204b823c07b01800bc04001f00747807c02f010007c026011d5e5d02aa83800f205900cde010007903b01840aa038,0x15f715ae1548151914a8145e13de1394134a1300129c1252121311ca118b113f10d910760ff90fca0f9b0f520edf0ea30e640e000d9c0d0f0c820c110ba00b4a0af30ace0a850a3909f0098c08f208a80883080307ac076d072106a4062405da0540051004c7047d043103da039b035202fc02a6024201d10178010700b000570000) else (if page < 18 then (0x32e87141fc05f027807ee815540e7c4070833c13e091d6068707e83e81ca0bc030817403b8d8aa812e05702780dc04f01f00ec06002f0030013811974aa81c50b083801a806e02a014009e03e017808003e00e8003841a80cf0668264123fe0e406a034019e0cd06302ec16e08e04200db2e974038a16007c038013c09804001840a004f0105c010007d03881b809e04d01872035019e0c505782a4140091ed60e106f034014007c03c74037698d025c0ae037019009e03e01d80c0024004d6065d0e285c01f80f804001c40dc04f0187f83f41c80e106a033c18a0a00488213fc1fa0e4070835019e0beee06a034019e0c505f028013e091cba1c50bf03f81f80f007202000e006e02780fb9f85f01f80f807802000f407002e00f3fc1a80cf05d828013e0848003fc1c80d406782f8177d00dda55409701b80c804f01f00ec06002f0024780c204f01f00bc04001f00d4001fe0e406a033c17609fcba1c5070017c09e01fc505d82dc15a0a9048e5d2aa071425c06e01f00dc06002f016803b2e87141e006f02780be000ff072035019e0bb05bff83f41c20cf04c8247c01a00c005702b0140091047023358197438a0fe07e03e01e00e106f030014009dd0054828012208e0467101c20d4050027c11d97438a1700780380190080035018009e030d5e170078038010006e03501980c004501854828013e09904a021fb5871026c0fe07c00f804c016afc03700f805c014004ba01c4070815402b800b805702b01520a605202401117403880f605f029813c017e204700b602000e804400bc407f83f41c20ad9781f40dc06b027813407602ae282b4122021cbc0c004e02600c2021ba009e04e018404374013c09c04c00872e87141fc0fc07803800c004f01f00c2e007903881b80d80500187102000ff077037815a099e506a82f01700b205682538810007f839019e09fcf064830017c0bb05b82bc1580a604c82401095500dc05e02280f806002f010007c01c00d004e340e200b004e007ba055408c0270130038010005802200aaa811e03f8184076037010007c01c004f907b03d01b00c9054eaf0b003f810006102e014009e0450107c8330120061028f0235784600c205f01b807c033d80c005a02a010007c03a005,0x19a21956193118f4188117da170c16b5161e1577151314b0145713b0132312a6125011e0114610c6107010190f7f0f1b0ec40e780e2f0da20d560cff0cb60c460bac0b630b190a8c09ff09b60950090408c5085507fc07a50768070406d406880649060a058a053304dc0486043c03a5030b02cc024c01cc0183010300c700610000) else (0x38807f02d80a804001f00cec032415209d04c825bb587101c20cf03f01f3941920b705482981111801b807c032011002df00fa079030816c0777c03e81e80f206100ef101ae0cf057827c135c408003fc1fa0cf066c7007601f00e804400bc408f007c03a011003c700c204d0168074033b00a90500264128091e105b82bc13e099af05682a4132087e203e4198061028fc838418009f04ec001f20f606a8267f01800ac04e00f6000ff07d03b81a80cf05bff03e818407601f00ec700c204d00e80680238d01c20d406782dc15e09f04e80735419a0bc04e82681192c03e813406002d0150046aa04780bc03e015809c04001f0070012aa04b823c0cf028813c07c030017808003e004d6065d06a033017809f04e8264119c00de06a03341900a904f827413208e0440213f41a80cf064827c13a0990426b032e974038a11007e827c13a08c027813006002f0100047811ac0cba1c50b002000f20610278083880f407282f0152094e203d014809d04cdd02aa07102300ff067827407002f010004401fc08d5e1c40bc04b823c08003c8184070030017808003e01100755408f0178076037010007c022004e203f41f60ee07403901a80cf054dc0100079038819c0a004f01876b0e203840f0020fd06682b41540a904676b0e203fc1fa0e1067eb034384701fa0e106e80ec04001d00c8047811ac0cba1c50b003f81c0080027808003e01de284001fe0fd077037816e0af9701c409e03e01800bc04c00e8003fc1c80de06a02dc15fc407e83e41800ad054827c1333a035816c07c03c01d80b4035fe0cf05f02bc1540a60427e83601aa0cd06482535784b81e00e003301900c003e01d80c005e00eaa811e08e00f8076037010007c03a0110055d02aa802eaa02ec14009d04882100320150055d008f027813003e01b808003400eed617807f03e010007403400df811bb4cba1c50b0038010004f0100067b51abccba5d00e283e01c009e04c02000a004f01f008003f0007c03841bc0d606a034019a0c804c4001ec0ee06f030017e0b6057027b579974ba05550e285801c009e04001e409e04c0106b032e87142c008003c81840bc04f0260083579974ba05550e285801c00c00400080032012,0x194a18f318aa185e181517cb1781173716ed16a31659160f15c5157c1540150414c7148b144e141213bb1373132912b6126d1216119610fc10890ff20f8f0ece0e4e0e040dc70d2d0c5f0bec0b7b0b170ad80a8f0a4309b6091c08b8085407fd0799073506df069605fc056f054a04d7046403fe037e02bd023f01ce0127009a0000)))) else (if page < 22 then (if page < 20 then (0x7101fe0fd0708277880e106783341920ad054827f880ff07e03e41e00e4070033c1800ad05482765c07102780dc06002f0150046e8071013a01e00c7101fa0cd05682774419743880f906a82740c2051008f6a357974023c09e04c015009e03e0100044009da8cba6362e807141fc0ae04f026009e03e01800800230007f83901a80cf05d82bf581974ba01c508803801bc0d4054827c13a08e042013c06002d010004401dac0cba1c5070833c17c09f04eeaf0b003e01c00cf04001c40de066032013c092020e046af2aa04780a804f01f008003e0190070012bf155038805001c00c003a01900a004401c004bf04b81760b704001fc0dc03b01b80c005e00eaa81c40bc04b023008003c818406002d00c8046aa01d007803b01c00dc04801d00d0064023c08d5e17804001e40e806102d015006fac0cba10007e83e41c20de06782dc153ac0cba1c50b802000f207102780bc05b0007f83901c20d4067831414009d042702357955038811e08c018403e019008db01e40dc06701f00dc064030017803aaa017807c03800f80640280110050012000fd07c83901a80cd05b82a4133c507f834019e0cd05d82dc13208e96047006002d012008003a014005eb032e87141c20cf0640274132086d6065d0e2838419e09f04e8264109d00e046af0e205f02f007d03c8187a01bb4aa81c409704b005e02d008d7e0e2047804001f00c803800c004e281f40dc06b01d80dc06002f0075e027813407c03b018007c03a011ee05d82bc15a0a904e823810955022006102480c005a01f008f6b0e203fc1fa0f0070837817dcfc3880fd078038415e07e0387f839c1c80d4067831c1760b7de056827c13a09a04c82381090007f03b013c06002f013007e000e206e02680b4040011007702357871023c06102a007c01d740388179070826406002d008fd03c81840bc05c02b814006fb80a003e01780b4040011005c001fe0ee072035016e09f9600c005e02d0120074017c507e833c15e0ad0548266300790248080032014008f2033c17c0af05482441090007f83b81bc0d405d82df8810007f83781ae09f04758010006102f01240320118003fc1dc0e406f02ec16f2c038813407802d01200467407d02d80f807602a00fde010007d03c81bc0ce037ba05540e2026003e01d008c7007802d00e8068032011be02000fa07902f816c0771e03f813c07601f00e8047a81920b70548298148088,0x1b8b1b4e1aea1a5219ee19af197218ff186517b1175a166515ff155814be1424138c12f2126511e5116510e510670fe70f6a0eea0e790e080d970d240cb10c3e0bcb0b580ae70a780a1509af094908e30880081d07ba075706f1068b062905c70570051904c2046b041503be0367031002b90262020b01b4015b010400ad00560000) else (if page < 21 then (0x3a01c08d5e1c40bc02000fa07903080f804001f00cf0235785801c008003c818409a02000f8046aa07102fc12c08f01fc0f206101800b403e011e806ed2aa07102fa02f0168046e8071018009f00c0043811740aa81c408e030012206e03081700b403001780b404402000e8066aa00ec06002f016808003e01d007f1023a0fe078030010007f03c81c00c2020e205e40f6030016808003a00ce046af0e205e023808003c818404001f00e80338811d037016006002f016808003a019e046af2aa0710238079030815006002f016808003a019aa801d008803400dc08d5e5540e2018407c03001780b404001f00ef1010007f02f013c06002f016807fe41dc0cf05782b415209d0426b032e87142e00f90708274100071037013c06002df407282f01700b204e8217880f9072033c15e0a904f0260109f20e506b832416fc407e83d01e00d406782e015e09f04ef101fe0f9078035019e0c806002a413e09de203fc1f20e406f033c193c407f83e41e80f006a033c1900c0054827c13a098e203781aa0cf06682f813e09dd6065d0e2838419e0bc05802bc15a0a90455f010007d03a016c07801be283901a80be04f8274132084e8070235785f81a808003f81e40c805402780fbf41aa0bc05c02c814809de203fc1fa0f807803901c00cf060027c13bc407f83f41c80d40678277b01780af0568290119c407f83e41e80d905682a4132095ba01c409704601fe0f907282b415209d01c00c00400118003fc1a80cf05d82dc15ffe0e5067832417c0bb05b82bc153ca0d505e02e01640a404ef101fe0fd07282bc13a0998003fc1ea0f007282f81760b705702b41560a904c80ec06fc407f83f41ca0ad05482775787102f817807e03e01e0070030f101fa0d4067827c13a084d6065d0e285c010007903881ac09e030e0465d2aa07142fe06e02f014009e03e010007c01d0007903081780a0038010006402c014bf01c507e833c15e02c0140062000e4070837819e0c504e826410804f8003f41c20cf062827c13bac0cba5540e2844009e0300168080023c407f83e01e00e407003001780af054828413fc407f83f41c80cd06482bc15209d04cdc010007903881b0092030008ff83e01ec0f007703901c00de06002f81760b7e0468832e85802300c8040018406e02000c8047880f907a039019e0bc05782a414c099e203901c20cf06482bc14c09f0277e83ac17c0bb05902a8135c407f83f41c80c0057827c1335503880ee057829810c01f008803f5819741c20ad0548274133ac0cba5540e2844009e030010006402200ee046b032e9740aa81c504f02600dc04f01f00c005e020008ff83f41c20cf062827c13a04f,0x1e621dbb1d2e1c941c2e1be21afa1a8719fc199818fe188017cc178d16f31682161f1578152214b1147513f7136c13151270120c117f112810c4102a0fd40f490ef20ea90e380d840d2d0cbd0c670c100b510afa0a870a3009b00909088c082607a8075106d1063905bb055704c0042603a8033702e1027d020a01b1012400630000) else (0x19781800ba01d7803000e0023f007003000e0060e006001cc0c1f80f006001f00e1f80e006001f00c1f00f006001e00e1f00e006001e00c1e00c005601c0059e00c0038004fc018007303878030017407001d78030016c07001b7f03c018007e0386b032f07142000e106f030013c090010f02357871010007d03c815009e02f013008003e01d8003f41c20d00678264123978aa81c40bc830012207401c00b404001f002f1010006102d816007c02a0100074033c08d5e1c40bf047810007f02a008003f740aa81c40bf838413a03e01c00c0023740aa81c4097838413a03e01c00c0023d00dda5d02aa07101c209d01f00e006002f0168046e8155038812d070827407c03801800471a07101f00e106002b813c07c03c81c006002d01400800235f838817901f00c005e02000f80740237e0aa81c406002a406002f016808003a019008803afc15503880c005480c005e02d012808003a019008d540e205f410007903080c005a019008d540e202000f207403080c005a0270100064023740aa81c409701d00b003801800bc040019009004401c005e046af0e204b410007903080c005e02000f8046aa07100a003001780b40400190088038015ac0d0e0d505e027413402d0088036fc15503880c0054814006002f016809c040019008f1010007d03a01b00b803001780b4019c08d601c50b003f01f00c004001840bc0500107101fc0fd07203801800ae0400187880fe07e83c018009104001e40e0061017808003a019e203f81c80e006002000c2030008f101fc0f9072030013a09804001fc0e006101800b4040011e806ed2aa07100bc02f016808003e019008f02357955010007f030813c09a0300100064023c407e83e41e00c0057027c13a08003f81c00c20300168080032011aa806102480dc06002d010007c032011e203f41f20f4072033417c0a904e8267811abc38811104001840a004f00f8046aa04400a004f01800b404001900880338115503880c004c02000fe061028008003a011e203f41f20f407803901800af04c81c00c2051008f101e00c004f02700e006101f00c005e02d0107803201800610288046e8155038805002780e006001d00c8044009c08d5e5540b0818407c03b00f8074023c08d5e16007002000c2050024808003e01d008dd00e203f41f20f0060027410007f038018406002f0160080032011e203f41f20f4078030013a099038018406002f0160080023c4078030010007f03801840a002000e8064028011afc5540e2014006002f00e8064028011002702357871010006102f01500a002000e8064029c407f03e01c80e00600200061ac0d0e1c40bf039015e0a604202000fe079015f6a35784001fa0cd05d82740e407103680b7880fe07c03901c00c004001e40c2030,0x1f911f5f1f301ef41ec51e891e4d1e111dd51d991d6a1d3b1cff1cc31c871c071b601b091a6f19f1197118f1187117ca174a16891609156214bb143b13a112e0124611b91146109f10210f870f160e640df30d340ca70c0d0b340ab40a3609b60936089c07f7075f071606890609056f049403d5033002a3020901a5010b007e0000))) else (if page < 24 then (if page < 23 then (0xe203941aa0bc0548266e807102000ff077035003d9783880c004f027012002f016dd00e204781c209e04c017807c01c00d003be813c09a03001680a804001100755404201fc0dc05e028013c08a02f016808003e0190088012000fd06a82ec13a09101df102000fd06a828013b0007e83841a00c905d828013bdac1fc0fc07c0206e815f8aa81c408f0260120058018008003e00e0065540e2021410207f03b00f8070030016808003e01d008dd02aa071013809802780c005e0270100074022008dc04f01f00ec06002f00e806402200baa81c407f030015c09c04c013c06002f01680a004001d00c8046e8071013809803a014005a02000e804802200e0045540e2047c0ec03801800b404001f00e8047841bc0bb05b827c122084e284001fa0e407083781a00c906002bc15809d04c0240109c508003901c20d404f8264109ac0cba1c508003841bc099048f101e80ad04c8216aa071023e06c02680f806002f016803ba01bb4aa81c4030813406002f016808002200eaa81c408f01fc0ec06e02f00e005e01f00c805801c004ba01c408f02440bc02f010007c01d9783880c00488184043e80c205b01f00f007602a010007c01d0007e836c1760a004ef6b07f03e0102061d6065d0e285801f80e004001840bc02000cff030016c09e01f80be000fa07402680b404001d00cf02358197438a0e003e81e403a0198003fc1ec0ee06f030016c0ae04f634057027807e037e046af2e8047813c09c02b015009e037010003b581974ba05540e2844013c09c04800c004001d008f403811974aa81c504001fc0fa06402f01500a003e010007c01dc08cba5540e282000fe07d03701780a003b010007c01d7e0aa81c507082ec16e09f04e026012008401e00e00600110076b032e87140fa079018008003a019008803b5807142000fd07083401800be05d82781300900247142200fc06001f006002000c804401d9781800ba05b00fc03fc507e03841a80c905f02ec16e0a90500270132084e046af2aa04440fa05e02a013c07c02000f8074022004cba5d00e285841c009e01f00c005e020008eb00e283fc1800bf05782000fa07903081780a003e010007c0235501fe0e006002fc15e08003e81e40c806002f00f804001f0070012e807141fe0af04f8070031da8aaa0c0cbc1c40600070030010dda0f807803000ee070035019006fc4078038418009f03800572f071018009c00e74107803000e197818009000855507803000e1c506763706065e31a83032e03038a04e,0x1c9c1c521bf91b931b061a9719d6197f193518d1189217eb1737169016141546149f141213bc12fd1299123311f6117610dc10280fb50f690eed0ea30e640dd70d8e0d2b0cb80c470c080b6e0ac709f90945087707ea074306c5067905d40520049303c502ea0291026c022001ad0156011700e500b30081006b0053002e00160000) else (0x1d60cd05d82b414808ce203fc1f00f5072035019e0add620c0ff07e83e41c80d4067831415209dba009c0480184043ce0c905802a4110087c680ae04801c4063fe0fd06682bc15a09dcbc0c005702400e2031e203fc1f20e4070030015e0ac04f8277880ff07c83941c00cf06002bc15809de203fc1f20e4070033c1800bc05782a413d5f82c205e028013c07c03b01b80c004001f008f101fa0f907282bc15209c04cf101fe0f9072035019e0c9e203fc1f20e405702b413e099e203fc1fa0e4067833415bc407282b413208c0440217880fd072038419e0cd056827c109740aa81c40bf837813e09c04c02381080380100074023fa0ec06e03681aa0d006703341920bbe203f41c80cf064831c13e084fc07c03901a80bb05b82b415209c04c0212bc15a0a904e822f901c20de068033c19a0c505802bc15a0a904e8213f81f20e4070835019e0c506002b413c0980420047d01760b705682a4129dac2000fd07c03b81c80e106f03501a00c505682a413a09804201fb8a0ff07c83901c20d40500212e0140078030010007402200e002f141fe0fd070835013a099cbc55408f04001fe0e406a033c18005e02780f804001f00e80380099782000ff07203781a80cf06002bc09e01f00e8067b819e0be05782b4152084ba05540e205f41c209d01f00e0060011ba05540e205e41c209d01f00e0060011e203fc1dc0de06a0280132091042fe833c1520a004f8274132084cbc12e06002e815c090038813c07c030016e0027812004f0078013fc1a80cf06002ec13e099048e5831415809c04682138a11006002b80a003001000440199782000ff072035019e0c005f82dc15802bcbc10007f83901bc0d4067830017e0b705601b806001f00e803b1a039019e0be048821005c028ed665e0e283f41c80e106a030012208401f80a32f07141c80e1060024410807f01f80a2020f90708300023c404001e40c20550280074033d00b705802a4148088e203f41f20e506682bc152090e203fc1f20e406a033c15209ff907b03541920b8054c001fa0f007203841aa0cc05e02b3c41812d05e028013a07d03d01d00d803e01e00ec07003201500935804001fa0e1068030013c09c04881380439783880c004e81fc0f2061010007c021c20d706a02f816e09f04d02475807101fa0e506002a413c06101f00c005e02d0100046dc10007903a012407c03b01b80c005e02d00b803ae8027813809003e813c09a03b0180080023ca0c905b82a414c099,0x1c391bf01b8c1b741b041ac51a7c1a3d19f419a8192a18ac18211787172316cc1668161115ba15491495141813b4132a12ee124a11a6115d1082101e0faf0f580e7d0dd60d800d000c800c0f0bac0b1f0ad60a730a2a09b9092c085e07f8075e06de06a1063d05f40590052c04e30472045d039e03110291022e017a00d600490000)) else (if page < 25 then (0x38a0f906002f813203a01b55405f02dc1640a904200d803e01900b80138811e070830013206e01800bc04001f00e804401dc409784781c20c004c80c005e02000f807402355038811c07082a4132096010007c03a01100372035019e0c505682a4140091d5e1700b00380100071037014009e04902280c005a02000ff141a80cf066830013c09901700b2aa83e01c00c003881b80bc0490185f80e202bc0a0030016808003e01d008803b880d406783341800a004c824407c0300100074035800b704f0270132094048021f701b00d5068033819a0c9054823011180071010ea033c19a0a9050027c13a0990427e03901bc0db068033c19a0c806002bc1580a004e82641180848003fc1f20e406a033c17da00cf06682a414009d0488212000ff070835419e0a0048f142000e1064030013e09c010f0835419c0cd04882178a100070835018009e04880872e87142e00f804001c40dc064028012406002de283e01800bf05b828013e09004001c406002f016f101fe0e106783341520a004c8244109c20d50548280132091fd070837819e0c906282a41480a004f8274130084e203fc1f00e006a030014009f04ec001c20c905b8280132091e283e01c20cf064830014009f04cf141f00e1067832418009c04880e8043c20c9060027012204e010e002a3e41bc0d4066827c13a0990470213a01c08d5e55406a02000fe079032015009e03e010007c0320048003fc1c80d406782dc15fb80cd05e028013a09a0437101fa0ee07203841920c004c024411c04e010f1018009103e81c00c201e00ef100fa079030808003a019e204001fe0e4057823a000ff070836818009d0288134023c082000ff07e83801aa0c005e02ec0c203e01d807c02200ee204001fe0e4070833e000fd07c83901a80cb06482f3f81f80c004081c4023c507f83901800af04f82040e3c508003f81fa0f9072030015a09e01f80beaa83f81c00c004081c6aa83f01c00c004081c6aa83e01c00c004081c7f01f00e006002040e3fc0f80700300102071ed66340e203f81f003e0160080032014008801f880ff070830015a09f04001c007002000c8023811974aa81c508881b80bc05001f008003e0110077141c80c005782b413e09d04cf101fe0e407003001780af04f82678a0fe07003000bfc08d5e08003f81b80a804f01800bc04c02000f803b8a16007f83901c00c004001c0041d00e0465d2aa07141c006e03201780a003b01800bc04001f0027141c20d006002440e003b01800bc04001fed46af2aa01c80c805402780ec06002f010007c032004,0x1d461cef1c621bbd1b251a8b1a28196718f6188317f6175116ee1671164f15df151414bd145a1403139f135612f2125811b3113510ec10480fd70f800f0f0e910e3b0e260db60ce80c910c3b0ba30b3f0ae80a9e0a2d096c092208be087508110786073a06ee06a206590610057604de043703d303620325027e020d013f00b40000) else (0x1ac038a0ff07e03e41c80e106a033c1800ad04f0260120084038814006000ee203000e3ca0d4067832417c0bb05b82b415209f04e80df880e406482b41560a9e203fc1f20e5064830015809f04e80c3880ff07e03e01c00d4067830013e09a0477101fe0f907203241800ad04f82778813407603001780b404001f008c001fc0e106a833819a0c9e203fc1f20f607203581a80af054827813a098d506682ec15209d04c821b8810007f83901c00ce05e02bc15209ee203d817c0a904c821f00122071e2038419e0a904e824410bfe0e406782dc15e0a90488213880e9072834019a0a90508274119c407f83901c00d4067830013b8009c038f141bc0c005802bc15a099fe07c83901800af0568046aa07142200c0018008003a0110077141f00e006002000f00500180080032011e283781760b7054827c132084e284441c00c004001e40e203801800678a0fd070830015e0ade283501760b705682a413e084ed60fe07c02040e3da838a0c004001c406002d008f141c00c004001fc0f2071037017807c03701800678a0e1060027c138098048f141c20c004f8270132091e283e41bc0c0056824411dc507e83b81bc0c0056824411d1101800b405402000e80680195503880c005682640dc05002780c005e02000e8047880ff07c83381920ad054828013e0900427101fe0fd06a02f01540a904f8212aa071022206e02780c005e02000e8046aa07100a004f01800b404001d00c804401fc407e833c1520a404f8264109c407f838019e0c004f827012008e04000c3880ff070033c18009f04e024011c084aa81c407f838019e0cd064830014009f018008003a019008803b880ff06782bc15209fc681c406f02b815809f04700c004001d00c804400b55038811107f833c13e0840100074032011002f101fe0e104f8244109c506002ec16e0af04cd54037014008a03e01800bc0400170088038014004e283fc1a80d006682ec16e0a904c82138a0ff07203801a80d006602f81760b704e026411c084,0x16f5160015dd154614fc147e13f31382131312bc122411ce1150110610e4108d102a0fb90f550f330edc0e860e130d880d240ca60c5c0bf80bb90b530aae0a570a0009a9094508e1083a07af073e06be063105cd054204c403f603ac0305026b022101d7013000b20000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1652 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8351 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000009200001200108001000020004101001000020000000100000001000000004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8352 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8352 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8352 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8352 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8352 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8352 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8352 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8352 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8352 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8352 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8352 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8352 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8352 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8352 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8352 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8352 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8352 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8352 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8352 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8352 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8352 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8352 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8352 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8352 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8352 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 52, refAt (1600+i.val)<8352 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1652) : refAt i<8352 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8352, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1652) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8352, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1652
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cf0001c000c015f04d90057c07ac015f0bbd0057c2984015f0cc10057c0abc015f0c190057c242c015f039b0057c0e9c015f0b1f0057c21a41639000385fd8000e072a000381c88000e160a000381c68000e0716000383218000e19ca000385818000e1602000380868000e119e0003830b8000e199a000385d88000e187e000381988000e0c36000382fe8000e0cbe000385848000e05be000385868000e18ca000381558000e011e000380958000e000600af8159802be0a4e00af80578076605ba01d9860c80766183a01d9862f80766055e01d9810980766051601d98448807660b4e01d985d580766054601d9804282492015f0ce50057c2c0c015f0b010057c233c015f0bfb0057c186c015f06170057c1854015f02df0057c0e54015f03910057c3334015f0b0d0057c3194015f0b050057c0e34015f038b0057c0e3c015f03930057c02bc03b30bab00ecc030c03b300c500ecc0db403b3013f00ecc050403b3053700ecc0df410d100af8672802be160200af816f802be18ca00af8088802be026e00af81b6802be11da00af8060802be06fa0af48001c339400070b010001c04ac00070bfb0001c0e54000703910001c333400070b0d0001c023c000702ab0001c2c140007038d0001c0e2c000706430001c2c0c0007010d0001c233c000706170001c2ec40007061b0001c17f40007065f0001c2c24000702df0001c319400070b070001c0ea40007061f0001c02bc000702dd0001c306400070c1d0001c317c000702af0001c076400070aff0001c084c000700030136c224404db08f70136c02141755021380958084e011e021382318084e0dde021382b08084e00c2094c80ecc2fec03b30b0300ecc17f403b30b0900ecc197c03b30c5f00ecc1ec403b307ad00ecc169403b3099700ecc1e8c03b3026d0483402be198600af85fd802be160600af8672802be0c3e00af80d2802be072a00af81d4802be160200af8095802be072200af8666802be161a00af8047802be021a00af830b802be176200af8582802be071a00af81c5802be0c8600af81a6802be187e00af8198802be0c3600af816f802be18ca00af80578076615fe01d980558076603b2021382318084e0dde0213809b8084e054e021382b38084e059a040680ecc2c0c03b30ce500ecc2fec03b3039500ecc0e4403b30ccd00ecc2c3403b3008f00ecc2c1403b3038d00ecc0e2c03b30c6500ecc190c03b300ab00ecc2c8403b30b0100ecc04ac03b302ab00ecc233c03b3061700ecc0b7c03b3038f00ecc0e4c03b30b0700ecc02e403b3000300ecc02ec03b3064900ecc0de403b3086900ecc04f411ed00af8661802be17f600af8581802be19ca00af830f802be034a00af81ca802be075200af8580802be025600af81c8802be199a00af8586802be011e00af8582802be071a00af81c5802be0c8600af8086802be119e00af832f802be161200af816f802be18ca00af81c7802be072600af81e4802be0b4a00af83d1802be059200af8057807660c8a01d982af807660e0e01d9809b80766077201d9857c8076615ea01d982b3807660f66054c8057c2fec015f0b030057c3394015f065f0057c1e8c015f0b010057c04ac015f03950057c0e44015f0ccd0057c2c34015f008f0057c0aac015f0b050057c0e34015f038b0057c190c015f08cf0057c185c015f0bb10057c2c24015f05fd0057c1ec4015f07ad0057c330c015f0c650057c2e44015f03290057c14ac015f07a50057c09cc015f02130057c02bc03b3044300ecc265c167500af861f802be17f600af81ca802be072200af8582802be0f3a00af83e2802be086e00af8226802be054600af80ec802be052a00af826d802be015e05e88086c330c021b034d0086c3394021b0b090086c30fc021b0bfb0086c0e54021b03910086c2c14021b0b030086c0434061b04d90186c2f44061b01eb05264043617f6010d81ca804360722010d858280436071a010d81c5804361986010d858180436187e010d8503804360c8a010d83218043619ca010d830e804360c1a010d830b804360bfa010d832f804361612010d858080436199a010d85868043618ca010d81c7804360726010d8047804360256010d867380436021a030d816e80c3610ca030d817280c360a06030d858c80c36107e030d850180c361802030d815780c3611ae0afe8086c2fec021b03950086c0e44021b0ccd0086c2c34021b008f0086c339c021b0ce50086c2c04021b012b0086c0aac021b0b030086c103c021b02b30086c149c021b0b050086c0e34021b038b0086c330c021b0c3f0086c281c021b06450086c185c021b0bb10086c190c021b061b0086c1834021b065f0086c0b7c021b0c650086c2394021b01390086c04dc021b013d0086c0574021b017d0086c2eac021b0b290086c2814021b04630086c003c021b0b190086c23f4021b08310086c0a2c021b03a70086c0c7c021b04fb0086c0c34021b0aff0086c1b9c021b04db0086c02bc021b06690086c15a4021b08050086c1e3c021b010d01e141b9e066206e7825781b9e066e06e780fe81b9e0dce07a28207c3394081f0b090207c2fec081f0b030207c1854081f065f0207c17f4081f02e10207c203c081f07b10207c330c081f0c3f0207c0e54081f03910207c2c14081f061f0207c103c179f04d905e7c07ac179d040f85818103e17f6040f81ca8103e0752040f81c88103e160a040f81c68103e0716040f86618103e187e040f85038103e0c8a040f86728103e1612040f830a8103e0cbe040f82fe8103e05c2040f84078103e0f62040f83d68103e0c1a040f830b8103e1602040f86668103e161a040f86328103e071e040f81c98103e011e040f80958103e0abe040f80308103e026e040f86738103e11ca040f816e8103e10ca040f82738103e13e2040f841c8103e055e040e8673c330c19cf0b030673c30fc19cf0bfb0673c281c19cf0ce50673c185c19cf0b010673c333419cf0bb10673c186c19cf06150673c17f419cf065f0673c339c1611) (ReplayFast.packedGroup 3 0x1863280006160a000181c6800060716000181c7800060726000180e28000612be000184e28000613d20001846c800060eb2000184ea800060c8a0001815780006040e0001857f8000609b60001816e8000609b2000185f9800060052000180958000611ca0001809b80006027a0001823180006140a00018242800060f16000182bb80006000200af847e802be122a00af803581f0a00070ce50001c2c2400070bfb0001c2c0c000705fd0001c1ec40007065f0001c1eb400070b010001c186c0007061d0001c185c000706150001c0e54000703910001c333400070b0d0001c330c00070c650001c30fc00070b050001c0e340007038b0001c0e3c000703930001c190c00070bb10001c04340007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb090057c1854015f06a50057c186c015f05fd0057c330c015f0c650057c30fc015f0b050057c0e34015f038b0057c118c015f05ef0057c0a2c015f094703224000617f6000185818000619ca00018580800060c360001830e800060c2e0001830a800060bfa0001832f8000616120001817080006072a000181c880006199a00018586800061986) (ReplayFast.packedGroup 1 0x15f0bfb0057c2c0c015f0ce50057c187c015f03950057c0ea4015f0b010057c0e44015f0ccd0057c2c34015f00290057c023c015f))))
def a0 : List (Nat × Nat) := [(0,0x1fe0fc070830013e071), (1,0x1fe0fc06002b413c071), (87,0x8803801bc0c8060027c0e202f), (265,0x55403881780a004f01f00bc04001f0088038010004), (883,0x1c507f83901920bb05b82b4152088)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13d816f804f618ca013d8582804f6071a013d81c5804f6071e013d81c9804f6143a013d82e3804f60a12013d8283804f611fa013d805d804f60f86013d824d804f6027604b48086c2fec021b03950086c0e44021b0b050086c0e34021b04dd0086c3334021b0b0d0086c0244021b0ce50086c32bc021b039b0086c0484021b0b090086c2c0c021b06150086c197c021b05fd0086c0b84021b080f0086c2c04021b061b0086c330c021b0c650086c30fc021b038b0086c0e3c021b09ab0086c11ac021b05270086c0eb4021b01370086c0acc021b05c70086c117c021b05cf0086c0a2c021b028d0086c1914021b01cd0086c0d0c021b04530086c271c021b0c610086c06b40f49000f85818003e17f6000f86728003e0c2e000f85808003e199a000f85d88003e072a000f81c88003e160a000f81c68003e0716000f83218003e161a000f80018003e09ba000f80488003e0c36000f83068003e0bfa000f832f8003e1612000f816f8003e18ca000f81c78003e0726000f80958003e001e010d846780436014e010d816e804361832010d860e8043618be010d850e80436055e010d8030804361346010d864281982014f0bfb0053c0e54014f03910053c3334014f0b0d0053c0244014f0b030053c3394014f0b010053c186c014f02df0053c3194014f0b050053c0e34014f038b0053c0e3c014f03930053c26ac014f0caf0053c149c014f039b0053c0484014f046b0053c04dc014f01410053c2874014f05c70053c21a4014f00b903244003e1722000f86668003e0006000f81558003e0866000f86728003e1602000f80958003e1606000f85fd8003e0c2e000f85d88003e072a000f81c88003e160a000f81c68003e0716000f83218003e161a000f826e8003e0122000f85848003e0bfa000f83d88003e0cbe000f83d68003e0c36000f83068003e0c2a000f81708003e1986000f86328003e071e000f81c98003e101e000f80078029e05ba00a785108029e09ce00a783228029e057a00a780478029e075200a782938029e047a00a783388029e19b200a784328029e00c200a7857f8029e13e200a7815782132011f02ab0047c2fec011f03950047c0e44011f0ccd0047c2c34011f00910047c3394011f0b090047c2c0c011f05fd0047c1ec4011f065f0047c1eb4011f0b010047c3194011f0b050047c001c011f055f0047c010c011f00850047c1324011f04db0047c231c011f084f0047c0abc1765000f85818003e17f6000f86728003e0c2e000f85808003e199a000f85d88003e072a000f81c88003e160a000f81c68003e0716000f83218003e161a000f80488003e0c36000f832f8003e1986000f86328003e187e000f85c88003e071e000f84d58003e195e000f82938003e075a000f81cd8003e0566000f80908003e08d6000f809b8003e1756000f82e38003e0b9e000f81458003e0c8a000f81a18003e0b32000f84308003e067206368001c339400070b090001c2fec00070b030001c197c000707ad0001c185400070c3f0001c0e54000703910001c2c14000700030007c003c011f04d90047c081c1779000f80018003e0002000f86618003e069a000f86728003e1612000f85fd8003e1606000f82fe8003e0f62000f832f8003e1602000f81ca8003e0722000f86668003e161a000f86328003e160a000f81c68003e0716000f80478003e0052000f80078029e05ba00a7860c8029e183a00a784688029e18be00a7857f8029e055e00a780358029e010a00a7841a8029e015e00a785028029e06f600a784a48191200d70c1d0035c339400d70b010035c04ac00d70bfb0035c0e5400d703910035c333400d70b0d0035c00a400d7008f0035c2c0c00d7061d0035c185c00d70b910035c0e3c00d703930035c0f2400d708d50035c163c00d7072b0035c246400d7019501cd4003e19ca000f85808003e0256000f85fd8003e072a000f81c88003e199a000f85868003e0052000f80478003e0556000f80018003e0002000f86618003e069a000f861f8003e0662000f85848003e1606000f82fe8003e0f62000f832f8003e0f5a000f830d8003e05be000f86328003e160a000f81c68003e0716000f81c78003e0726000f80868003e0566000f81bd8003e0a4e000f8007801ae00d600a785d58029e106a00a782318029e018a00a784a48029e051600a781b68029e0c8a00a782d38029e027a00a780be8029e140a00a785948029e054600a784348029e0b6e00a784928029e05ae00a7815781a4200d70ce50035c2c0400d7012b0035c2fec00d703950035c0e4400d70ccd0035c2c3400d700290035c023c00d70b030035c183400d702df0035c319400d7038f0035c0e4c00d701370035c23b400d7039b0035c2bd400d70503038f4003e19ca000f85808003e0256000f85fd8003e072a000f81c88003e199a000f85868003e0052000f80478003e0556000f80008003e1612000f85818003e0cbe000f83d68003e0c36000f830e8003e0c2e000f82fe8003e18ca000f85828003e071a000f81c58003e1722000f81c78003e0726000f82218003e11ca000f84688003e1342000f809b8003e027a000f857f8003e09b6000f85d58003e08c6000f80538003e001e006b8242801ae0f16006b82bb801ae0a86006b8174801ae00d601d9847e81f0a021b0ce50086c2c04021b012b0086c2fec021b03950086c0e44021b0ccd0086c2c34021b00290086c023c021b00030086c0004021b0b090086c2c0c021b06150086c1a94021b0cc30086c0d34021b0c3f0086c0cc4021b05fd0086c1ec4021b06170086c0b7c021b0c650086c2c14021b038d0086c0e2c021b038f0086c0e4c021b03a90086c187c021b01a50086c02bc021b00430086c0214021b01110086c04dc021b08e50086c159c021b03790086c30f4021b02cd0086c02ec021b00b70086c1914021b04070086c111c021b02a70086c0bc4021b06ef0086c27e4021b046f0086c2404021b02af0086c136c021b02a30086c0bac021b03870086c09bc0d79) (ReplayFast.packedGroup 3 0x12100bec2fec02fb039500bec0e4402fb0ccd00bec2c3402fb009100bec339402fb0caf00bec2c2402fb0b0300bec185402fb065f00bec17f402fb02e100bec203c02fb061700bec2c0402fb0bb100bec2c1402fb038d00bec0e2c02fb064300bec1ec402fb061d00bec183402fb0cc300bec319402fb038f00bec0e4c02fb03a900bec187c02fb024b00bec04f402fb006100bec01ec02fb013700bec05b402fb083300bec12d402fb0a1700bec149402fb063d00bec0e9c02fb067300bec0e2402fb0b9f00bec1f5c02fb04f900bec1a6402fb02af00bec27940c89013d85fd804f6072a013d81c8804f6199a013d8586804f60122013d8581804f619ca013d8580804f60c36013d830e804f60c2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b832f8026e0f5a009b830d8026e18ca009b861f8026e195e009b81cd8026e0242009b81888026e021a009b80938026e0252009b80638026e02fa009b81598026e0a4e009b83388026e16ee009b80308026e00f6009b80b68026e054e009b84c78026e0956009b81828026e055e009b80ff8026e0916009b82388026e01360afe80bec0c4402fb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9b80078026e09b2009b834b8026e0c2e009b85808026e199a009b85d88026e071a009b81c58026e0c86009b85868026e0006009b826e8026e0122009b82fe8026e0f62) (ReplayFast.packedGroup 0 0x9b85fd8026e1606009b86728026e0c2a009b85848026e072a009b81c88026e160a))))))
def a1 : List (Nat × Nat) := [(1,0xff07e030015a071), (7,0x1fe0fc06002780e202f), (53,0x12e07e038018008103880f807602f), (71,0x2000ff06001c40b004901780b403e019), (77,0x3fc1f80e10600278100071), (83,0xfc0700300100071037017805a00e), (158,0x44018008003881b00d406602480f005a00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38f0053c0e4c014f00c50053c1a3c014f00bf0053c0304014f00cd0053c13f4014f0317045c4026e0006009b86728026e1606009b85808026e17f6009b81ca8026e0722009b85828026e071a009b81c58026e0c86009b84678026e0c2e009b86668026e1762009b85848026e0bfa009b86618026e187e009b81708026e0cbe009b80008026e17f2009b830d8026e05be009b85868026e18ca009b841a8026e08be009b82318026e0516009b804d8029e09b200a780958029e011e00a7816e8029e183600a783728029e055e0890804dc30fc01370331004dc330c01370001004dc0d3c01370bfb004dc2c0c01370ce5004dc185401370bd1004dc07ac01370bf1004dc28fc01370695004dc187c01370bf503e84023e1606008f85fd8023e19ca008f830b8023e1602008f86668023e1762008f86328023e072a008f81c88023e161a008f830d8023e08c6008f822f8023e0006008f85828023e071a008f81c58023e0c86008f84678023e1612008f82fe8023e1986008f861f8023e05c2008f832f8023e0002008f85fc8023e05be008f80958023e00d6008f82938023e0a0e008f86378023e0176008f81ee8023e06f2008f81768023e027e08468035c339400d70b030035c2c0400d708cf0035c2fec00d706170035c185400d702df0035c0e5400d703910035c333400d70b0d0035c319400d70b050035c0e3400d7038b0035c0e3c00d703930035c030c00d700c50035c0db400d7013f0035c050400d705370035c0df410d1000386728000e1612000385fd8000e1606000382fe8000e19860003861f8000e05c20003832f8000e0002000385fc8000e0f62000383d68000e16020003830d8000e0c1a0003830b8000e0c2a000381ca8000e0722000386668000e161a000386328000e160a000381c68000e0716000381c78000e0726000385008000e101e000384708000e1786000381418000e0c86000385d88000e055e000383228000e0006006b826e801ae0122006b8007801ae00c2006b84f8801ae074e006b80358023e09b2008f84938023e16b6008f826d8023e0e0203a88035c339400d70b090035c2fec00d70b030035c17f400d70cc30035c30fc00d702e10035c197c00d700010035c2fe400d7060d0035c319400d70bc30035c238400d702af0035c185c00d703950035c0e4400d70b050035c0e3400d7038b0035c2c0400d70a010035c0e3c00d703930035c333400d70b0d0035c190c00d70bb10035c191400d700030035c137400d7000f0035c018400d709f10035c0e9c00d701370035c024400d702830035c185400d7080f0035c1ec400d7024d0035c112400d702bd0035c04ac00d7008f0035c1d540a4d000f85fd8003e072a000f81c88003e199a000f85868003e0122000f86728003e1602000f86328003e1606000f82e78003e0eca05268001c000400070bfb0001c2c0c00070ce50001c17f400070b090001c197c000708e10001c0abc000702830001c330c00070bc30001c1854000702e10001c203c00070b010001c280400070c3f0001c2fe4000707b10001c1eb4000702db0001c1874000703950001c0e4400070ccd0001c2c3400070c650001c2c140007038d0001c0e2c0007038f0001c0e4c00070cb50001c2f24000704d90001c2fcc000705030001c2c640007052305014000617f6000185818000619ca000182fe800060cbe00018584800061602000181ca8000607220001866680006161a0001863280006160a000181c68000600060001826e80006012200018007800060002006b804d801ae05ba006b8611801ae1832006b860e801ae11a2006b862f801ae09b2006b850e801ae15fe006b8157801ae010a006a804dc003c01370001004dc2fec01370395004dc0e4401370ccd004dc2c3401370b05004dc0e3401370003004dc137401370091004dc2c0c01370ce5004dc2c040137061b004dc2c2401370caf004dc0e6c01370121004dc026c014f01370053c11ac014f049d0053c032c014d009b85fd8026e072a009b81c88026e160a009b81c68026e0006009b826e8026e199a009b85868026e0122009b86728026e195e009b81cd8026e0242009b80078026e0002009b85848026e1606009b830a8026e0d4a009b82fe8026e0f62009b85808026e0c36009b86618026e0536009b86328026e187e009b81c58026e071e009b81c98026e13d6009b850e8026e0192009b80148026e0196009b84348026e09b2009b82358026e1636009b80a082d0a001f0bfb0007c0e54001f03910007c3334001f0b0d0007c2c14001f038d0007c000c001f04dd0007c0244001f0b030007c3394001f06170007c17f4001f065f0007c2c24001f0b010007c3194001f038b0007c190c001f0bb10007c003c013704d9004dc026c021b08cf0086c029c021b02dd0086c3074021b09ed0086c30e4021b0a1d0086c2bfc021b04db0086c01840e4900a785fd8029e072a00a781c88029e199a00a785868029e012200a785818029e19ca00a785808029e0c3600a786328029e195e00a78053804360736010d8093804360252010d8090804360622010d839480436021a013d8293804f60bae06708086c3394021b0b010086c04a4021b01270086c2fec021b03950086c0e44021b0ccd0086c2c34021b00910086c2c0c021b061b0086c2c24021b02df0086c3194021b013d0086c0444021b01370086c1cb4021b00b701b74026e17f6009b81ca8026e0722009b85828026e001e009b826c8026e1606009b86728026e0c2e009b85808026e199a009b85d88026e071a009b81c58026e0c86009b85868026e0006009b826e8026e0122009b85848026e0bfa009b83d88026e0c36009b83068026e0c2a009b832f8026e05c2009b86618026e18ca009b81c78026e0726009b84078026e0136010d816e804361442010d82738043613da010d861c804360c8a010d815e8043609b6010d859380436018e010d81d4804360a4e010d811e804360ce2010d84328043600c209f08063c001c018f05ef0063c010c0991) (ReplayFast.packedGroup 4 0x4dc2fec01370395004dc0e4401370b05004dc0e34013704dd004dc000c01370ce5004dc2c2401370b03004dc17f401370cc3004dc30fc013702e1004dc197c01370001004dc2fe40137060d004dc185c01370b01004dc333401370b0d004dc3194013702a5004dc0e2c0137038f004dc0e4c01370643004dc2ec4013708cf004dc026c021b00610086c0214021b010d0093c0b74024f0c1b0093c1b94024f02af0093c1984024f01210093c1364024f0a230093c0814024f003b026d404860256012183a980486129a09248086c026c021b01370086c0444021b00cf0086c000c021b0ce50086c2c0c021b0b010086c2fec021b03950086c0e44021b0b050086c0e34021b038b0086c190c021b08cf0086c185c021b0ccd0086c2ec4021b0b090086c17f4021b0cc30086c30fc021b02e10086c197c021b00010086c2fe4021b061b0086c3194021b00bf0086c04ac021b01270086c04a4021b04d90086c1ca4021b099d0477402fe000600bf8672802fe161200bf85fd802fe160600bf82fe802fe198600bf861f802fe05c200bf832f802fe000200bf85fc802fe160200bf830d802fe05be00bf81ca802fe072200bf8666802fe161a00bf8632802fe08da00bf8053802fe0a4e00bf83ab802fe016e00bf82b182bc2014f0bfb0053c2c0c014f0ce50053c2c04014f061b0053c11b4014f046b0053c0b7c014f03950053c0e44014f0ccd0053c2c34014f0c650053c2e44014f))
def a2 : List (Nat × Nat) := [(0,0x7f83f0180071), (1,0x7f8384180071), (7,0x440180071016807c03200e), (53,0x2200e006002000e206e02680c003e00d), (71,0x8803fc18009e04001c406002f), (77,0x1fe0c004f01c406002c), (83,0x5c029c0e006002000e206e02f013406000e), (95,0x5c02c014e07f8300100071037017806000e), (99,0xe205802480dc06002000f806402200e), (144,0xaa812e08f01c40bc04f01f00c005e02000f804401c004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce50034c2c0400d3061b0034c187400d3038f0034c0e4c00d303c90034c145400d3039d0034c1b3400d3072b0034c24cc00d30a2901f34000e19ca000380008000e1606000385808000e17f6000381ca8000e0722000385828000e071a000381c58000e0c860003847f8000e0c2e000386668000e1762000381c78000e07260003830e8000e0bda0003830d8000e05be000385868000e18ca0003822f8000e08c600038001801a600d600698293801a60a0e0069805d801a601720069805a801a608da0069809f801a6028200698066801a60c9200698176801a610d203dc8001c319400070bfb0001c0e54000703910001c333400070b0d0001c2c0c00070ce50001c2c040007061b0001c185c00070bb10001c117c00070cc30001c0d34000700010001c2c140007038d0001c0e2c000706430001c23fc0007038f0001c0e4c0007061d0001c17b40007060d0001c2c24000702df0001c30fc00070a070001c1914000705cf0001c2814000705270001c2c64000700c50001c0e740007046b0001c04e4000708330001c1a64000703890001c18f4000702fb0001c165400070c090001c136400070bd10001c07ac1499000185fd80006160600018672800060bfa0001832f800061612000185808000605c2000181ca8000607220001866680006161a000186618000618ca0001861f800060002000385fc8000e0006006980348023e0122008f8047802be015e00bf816e802fe184600bf860d802fe0dca00bf8468802fe143a00bf8157802fe010a0bb28057c2fec015f03950057c0e44015f0b050057c0e34015f038b0057c30fc015f0cc30057c3394015f0b090057c2c0c015f06150057c0004015f008f0057c049c015f06450057c1a94015f0ccd0057c2c34015f00690057c0244015f00030057c17f4015f02e10057c197c015f0bf90057c1ec4015f0b010057c186c015f0c650057c0e3c015f03930057c32ec015f010d0057c27ac015f0a1d0057c0324015f00cb0057c21a4015f08030057c31bc015f06490057c149c015f014101eb4023e17f6008f81ca8023e0722008f86668023e161a008f80348023e0122008f80018023e19ca008f85848023e1606008f82fe8023e1986008f861f8023e05c2008f832f8023e0002008f85fc8023e0c2e008f85808023e18ca008f85828023e071a008f81c58023e0c86008f85d88023e119e008f8047802be05ba00af860d802be0dca00af850e802be055e00af8030802be010a00af8090802be09b200af84f6802be187200af857f802be0e4a04da8047c000c011f0ce50047c2c0c011f0b010047c2fec011f03950047c0e44011f0b050047c0e34011f038b0047c190c011f08cf0047c185c011f0ccd0047c2ec4011f0b0d0047c01a4011f00910047c2c24011f05fd0047c330c011f0c3f0047c0b84011f065f0047c0004011f0bf90047c1eb4011f061b0047c1874011f060d0047c1854011f02df0047c3194011f038f0047c0e4c011f0caf0047c0e9c011f008f0057c0184015f007b0057c033c015f01110057c04dc015f010d0057c02fc015f09330057c28a4015f09d70057c1914015f07290057c279c015f04d90057c0ddc015f06490057c240c015f03a90057c1a5c015f00c30057c0af4015f01230057c1074015f097d0057c0a9c015f02950057c12ac015f02af03304023e19ca008f85848023e17f6008f85818023e0bfa008f86618023e187e008f81708023e0cbe008f80008023e17f2008f81ca8023e0722008f86668023e161a008f80348023e0122008f86578023e074e008f80018023e1602008f85828023e071a008f81c58023e0c86008f84678023e0c2e008f85d88023e069e008f83d68023e0c36008f830a8023e05be008f86328023e071e008f81c98023e143a008f82e38023e0eca008f80078023e011e00af822f802be0a4e00af81d6802be120a00af8322802be09b200af8146802be017600af805c802be022e00af80ad802be068600af839c802be0d2e00af8211802be053200af8169802be08e200af835f802be08ea00af8157802be09b600af814a802be0f7a01f28034c000400d30bfb0034c2c0c00d30ce50034c185400d3065f0034c333400d30cc30034c30fc00d303950034c0e4400d30b050034c0e3400d304dd0034c0cc400d300690057c0ab4015f0bef0057c1b54015f0bd10057c2fc4015f07a30057c1a54015f061f004dc066417e9006985fd801a6072a006981c8801a6160a006981c6801a609ba00698001801a619ca00698584801a61606006982fe801a619860069861f801a605c20069832f801a60002006985fc801a60f5a0069830b801a60c2a00698580801a6199a00698586801a618ca006981c5801a6013600698093801a60c8a00698094801a609b200698014801a6025600698057801a605ba0069860d801a60dca00698468801a6134200698502801a6055e0069857f801a609b600698042801a60ea600698492801a600f20069803480f72015f0bfb0057c0e54015f03910057c2c14015f0c3f0057c3394015f0b090057c2c0c015f06150057c197c015f07ad0057c04a4015f04d90057c0e34015f038b0057c330c015f00010057c049c015f06450057c0434015d0129810382ef2024f01c305da404360006010d8672804361612010d85fd804361606010d82fe804361986010d861f8043605c2010d832f804360002010d85fc804361602010d830d80436072a010d81c880436199a010d85868043618ca010d865d8043606160cb68057c3394015f0b010057c04ac015f0bfb0057c0e54015f03910057c3334015f0b0d0057c00a4015f00030057c2c24015f0b030057c17f4015f0cc30057c30fc015f02e10057c197c015f00010057c2fe4015f07b10057c186c015f06150057c0b7c015f0c650057c2c14015f038d0057c0e2c015f038f0057c0e4c015f08350057c117c015f00af0086c250c021b00c30086c2514021b00c50086c1914021b046b0086c2814021b0cbb0086c0504021b08690086c03ac0905) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa70034c149c00d302b30034c02dc00d300b30034c192400d300cd0034c0c64117500398581800e6071e003981c9800e617f600398672800e60c3a00398580800e60002003982f6800e60c3600398001800e6026e00398235800e6072a003981c8800e6160a003981c6800e6071600398321800e611fe00398632800e60c2e00398666800e6176200398030800e6106600398042800e603060039830a800e60bfa0039832f800e6161200398170800e6161a00398661800e6187e00398503800e60c8a003985e6800e611ca0039865a800e609b200398034800e60162003982dd800e60d7600398239800e60f1e0039823c800e60b1200398177800e6007207368034c000400d30bfb0034c2c0c00d3) (ReplayFast.packedGroup 2 0x70ce50001c000400070b030001c2c0400070bfb0001c0e54000703910001c2c140007038d0001c0e2c000706430001c23fc000706170001c333400070bb10001c0e3c000703930001c1874000705ed0001c186c000702df0001c319400070b910001c000c007300cf001cc044400730137001cc11ac0073046d001cc00e400d3))))
def a3 : List (Nat × Nat) := [(0,0x3fc180071), (1,0x1800ad04f02000e2030), (77,0xe706482c0152087), (147,0x3f419e0a904f8274132084)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce5001cc2c2400730bfb001cc2c0c007305fd001cc000c007307a7001cc330c007301c5001cc2e4400730001001cc257c007308c1001cc0b6400730615001cc197c007302e1001cc203c00730395001cc0e4400730ccd001cc2c3400730b05001cc0e340073000f001cc137400730caf001cc23a40073039d001cc0e2c007309c5001cc1914007309e9001cc0e3c00730393001cc187400730b01001cc17b400730c65001cc00a400730c51001cc275c007309ab001cc136c0073015d001cc131c0a4d000f85fd8003e19ca000f85818003e1612000f86618003e13d2000f81578003e072a000f81c88003e160a000f81c68003e0716000f830a8003e138a000f83228003e1722000f80008003e0bfa000f83d38003e12be000f80e28003e1182000f85808003e05c2000f86668003e161a000f86328003e187e000f81988003e196a000f86258003e09b2000f81d48003e0c3e000f80038003e0e7a000f815381bba000700010001c2fec00070b030001c3394000706150001c17f40007065f0001c2c24000702e10001c0e54000703910001c333400070b0d0001c330c00070c3f0001c2c14000700390001c0b7400070c250001c0d3c0007000f0001c305c000703450001c195c000707e90001c000c00d704d90035c1ea400d706970035c01a400d7061f0035c309c00d704b70035c085c00d702190115401a6069e00698128801a610820069821e801a610da0069810d801a6043a022a8001c2fec000703950001c0e4400070ccd0001c2c3400070ce50001c2c0400070b050001c0e34000700030034c137400d30c650034c2c0c00d300010034c00e400d3000f0034c307c00d30a1d0034c021400d300610034c305c00d306570034c330c00d30c250034c0d3c00d302dd0034c0e2c00d306430034c23fc00d306170034c2ec400d306150034c197c00d30c3f0034c0aac00d301210034c0abc00d30b390034c02ac00d30b410034c2bfc00d30c7f0034c21ac00d303370034c191400d307a30034c31f400d3027b0034c11d400d3029904164003e0002000f85fd8003e072a000f81c88003e199a000f85868003e0072000f86128003e05ba000f85828003e071a000f80018003e09ba000f85818003e19ca000f830b8003e1602000f85d88003e0716000f83218003e0c1a000f830a8003e0bfa000f832f8003e1612000f81708003e1986000f86328003e187e000f81c78003e0726000f84078003e0f6e000f85108003e09ce000f83228003e057a000f8007801a6008600698030801a600d2006b826c801ae16b6006b81d4801ae000e006b8063801ae088e006b826d801ae052a006b80e9801ae13b2006b8658801ae1072006b84f8801ae055e06628034c2fec00d303950034c0e4400d30b050034c0e3400d3038b0034c190c00d30b030034c339400d306170034c2c0400d30ccd0034c2ec400d300030034c137400d306150034c0b8400d30b090034c17f400d307b70034c00e400d302dd0034c330c00d3065f0034c288400d306450034c003c00d301370034c018400d300010034c2c3400d30c250034c23fc00d3038f0034c0e4c00d3061d0034c17b400d3061b0034c0b7c00d30c650034c30fc00d303c90034c145400d30b070034c0aac00d306690034c136c00d309d90034c32c400d302e50034c2c6400d309ef0034c20fc00d30b750034c02ac00d306cd0034c2bfc00d307550034c226c00d30a8301d6400e617f6003981ca800e6072200398582800e6071a00398001800e609ba00398581800e619ca0039830b800e6160200398666800e61762003981c5800e60c86003981c7800e607260039830e800e60002003982f6800e60c360039816f800e6161a00398632800e6135600398293800e6007200698034801ae0222006b809b831ca00d300390034c339400d30bfb0034c2c0c00d30c650034c0e5400d303910034c2c1400d3038d0034c000c00d304dd0034c333400d30b0d0034c185c00d30b010034c2ec400d3038f0034c0e4c00d3061d0034c000400d305ed0034c26ac00d305270034c32bc00d3039d0034c0e2c00d306430034c186c00d302df0034c287400d305c70034c21a400d300bb0034c02e400d305810034c050408d9003985fd800e61606003981c7800e618ca003981ca800e6072200398582800e6071a00398001800e609ba00398666800e6161a00398672800e60c2e00398580800e61762003981c9800e60c3a00398000800e60bda003984d5800e6075a00398293800e60c3600398661800e600720069809b801a614be0c52801cc2fec00730b03001cc3394007305fd001cc2c24007307b7001cc0e5400730391001cc2c140073038d001cc000c007304dd001cc185c00730b01001cc333400730bb1001cc0e2c00730643001cc00040073061b001cc2c3400730cc3001cc319400730b91001cc171c0073000f001cc117c0073028b001cc1914007301cd001cc166400730861001cc0d3c1181000386728000e0002000385818000e1602000385fd8000e072a000381c88000e160a000381c68000e0716000383218000e11fe0003830b8000e199a000385d88000e071e000381c98000e0c3a000382f68000e0cbe000385868000e1986000386328000e187e00038001800e605ba00398612800e600720069860b801a6183e0069832b801a6197e00698315801a609b20069830f801a6184200698439801a60c8a0069838d8281200730001001cc2fec00730395001cc0e4400730ccd001cc2c3400730003001cc3094007302dd001cc2c0c00730ce5001cc185c00730b01001cc2ec400730b05001cc0e340073038b001cc190c00730615001cc17f40073065f001cc2c24007302e1001cc330c00730c65001cc30fc00730b07001cc203c007307b7001cc281c007304e7001cc32d400730645001cc2f34007302bd001cc136400730cb1001cc2c64007309ef001cc2814007302af001cc2ce4007300ab001cc2d0400730043001cc2bfc00730337001cc2cac00730c7d001cc001c088d) (ReplayFast.packedGroup 3 0x4dd001cc32bc007308e9001cc00e400d700c90035c26ac00d705270035c001c00d7066702f7400e6000200398672800e617f6003981ca800e6072200398666800e6161a00398582800e6071a00398001800e6001e0039826e800e6195e003981ce800e6161200398581800e60bfa003983d3800e61986003980e2800e61722003984af800e611820039816c800e60c2a0039832f800e605c200398407800e611d20039814d800e60072006b826c801ae12a6006b826d801ae028a006b84f4801ae055e006b81c5801ae138a006b8322801ae071e006b81c9801ae0c3a006b8580801ae0bda006b830d801ae05be006b8632801ae104e006b8356801ae0246006b80c2801ae0322006b84228149a0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbfb0007c2c0c001f05fd0007c000c001f07a70007c0e3c001f03930007c1874001f0b010007c0004001f05ed0007c1854001f065f0007c0b84001f03950007c0e44001f0ccd0007c2c34001f0cc30007c3194001f0b050007c0e34001f038b0007c2e44001f095f0007c203c001f01c50007c2714001f08c10007c1914001f02d90007c003c0073) (ReplayFast.packedGroup 0 0x1f0ce50007c2c24001f))))
def a4 : List (Nat × Nat) := [(1,0x6002780e2030), (7,0xe106002000e2030), (52,0x8003f41f20f407703801bc0cf066831413a08e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x383d48000e0d2e0003826e8000e0662000381a68000e17a2000384dc8000e149a0003834a8000e12c6000380ea8000e083e000380ee8000e0f460003810a8000e01360003830f8000e0c22000383098000e034a000383dd8000e147e000383d38000e043e0003821d8000e0c4603da8000c000400070bfb0001c2c0c00070ce50001c1854000705fd0001c197c00070b090001c0b84000703950001c0e4400070ccd0001c2c3400070cc30001c30fc000700030007c1e9c001f06a50007c003c011f02dd0047c3094011f034f0047c287c011f0c170047c0d14011f06570047c00e4011f061f0047c0944011f00690047c0fbc011f066d0047c1b14011f079d0218400e6068a003981a7800e60f4e00398613800e6096e0039822a800e604320039811b800e6042e003983d2800e60456003980dc800e6048600398362810ba001f0ce50007c2c24001f0bfb0007c2c0c001f06150007c000c001f06a50007c17f4001f07a70007c0e3c001f03930007c1874001f0b010007c0004001f05ed0007c0e54001f03910007c3334001f0b0d0007c330c001f0c650007c30fc001f0b050007c0e34001f038b0007c0f24001f000f001cc302c007300390047c1374011f0caf0047c0e74011f008f0053c1914014f00a70057c27ac015f01830057c0444015f01370057c1464015f090d0057c1ecc0e4100a780008029e19ca00a785fd8029e072a00a781c88029e199a00a785868029e160a00a781c68029e007200a7826e8029e195e00a781ce8029e001e00a786058029e161200a785818029e0c2a00a780018029e0d4a00a781c78029e072600a7830e8029e160200a782f68029e0c3600a7830b8029e0cbe00a7816f8029e18ca00a7861f8029e071600a780148029e0a2600a7826c8029e10d200a783d48029e014e00af832b802be015e00b3815b802ce002e00b38091802ce07ae00b382fc802ce0c3e00b3809d802ce028200b3820e802ce0e5e00b38153802ce057a00b38255802ce111200b38157802ce05a604b88057c330c015f00010057c2fec015f03950057c0e44015f0ccd0057c2c34015f0ce50057c2c04015f0b030057c185c015f05130057c029c015f063f0057c0d3c015f06570057c2c14015f038d0057c0e2c015f038f0057c0e4c015f000f0057c21a4015f00290057c023c015f06450057c00e4015f04dd0057c32bc015f039d0057c302c015f0b090057c17f4015f00030057c1e9c015f061d0057c17b4015f061b0057c0b7c015f029b0057c3194015f05270057c0eb4015f00070057c264c015f00e90057c17d4015f02510057c044c015f01410057c111c015f046b0057c0a54015f02cd0057c1934015f042b0057c0abc015f02d7023c4029e17f600a781ca8029e072200a785828029e071a00a781c58029e160600a781c78029e072600a780078029e10d200a780478029e0c8a00a7801c8029e09ba00a786728029e000200a786058029e0c3a00a785808029e0bda00a7830d8029e199a00a785868029e18ca00a7865d8029e18de00a784018029e0a4e00a783248029e028203d68047c0004011f0ce50047c2fec011f03950047c0e44011f0ccd0047c2c34011f0b050047c0e34011f00390047c1374011f0caf0047c0e74011f000f0047c000c011f0b030047c0e3c011f03930047c1874011f0b010047c17b4011f06150047c17f4011f065f0047c2c24011f0cc30047c3194011f0c3f0047c2e44011f01c30047c2924011f01270047c318c011f02af0047c18fc011f08e50047c0e6c011f03ad0047c2274011f014102e6400e6001e00398672800e61612003985fd800e616060039830a800e6000600398352800e60bfa003983d3800e6000200398580800e60c360039832f800e6072a003981c8800e6199a00398586800e6198600398632800e6187e00398582800e6071a003981c5800e600d600398322800e6011e0039865d800e6007200a7865f8136200730bfb001cc0e5400730391001cc2c140073038d001cc0e2c00730c3f001cc330c00730b03001cc339400730615001cc000c00730b09001cc17f4007307a7001cc1a940073006b001cc1914007300390053c0004014f000f0053c302c014f038f0053c0e4c014f061d0053c2c04014f05ed0053c186c014f02df0053c3334014f0b0d0053c2e44014f00af0053c033c014f01370053c11ac014f046d0053c029c016705270059c0acc016707070059c02cc016b08bb005ac0c64019900af8000802be17f600af81ca802be072200af8666802be161a00af8632802be160600af8672802be160200af830d802be001e00af8582802be071a00af81c5802be187e00af8661802be0c2a00af8001802be161200af82fe802be0f4e00af8352802be00d600af8322802be011e00af865d802be0c7e00af801c802be071e00af81c9802be0c3a00af82f6802be05be00af841a802be08be00af8502802be128600af8434802be018a00af8061802be08d600af80a08221a011f0bfb0047c0e54011f03910047c2c14011f038d0047c0e2c011f0c3f0047c330c011f0b030047c3394011f06150047c000c011f0b090047c17f4011f07a70047c1a94011f006b0047c1914011f00390047c0004011f000f0047c302c011f038f0047c0e4c011f061d0047c2c04011f05ed0047c186c011f02df0047c3334011f0b0d0047c3194011f030b0047c32dc011f045f0047c2814011f05ef0047c21a4011f08030047c149c011f06490047c0314011f01410235401ae0652006b80e1801ae116e006b84d7801ae036a0694801cc339400730001001cc003c00730c0b001cc000c00730b03001cc0e3c00730393001cc2fec0073061d001cc2c04007305ed001cc185c00730615001cc197c00730b09001cc0e5400730391001cc333400730b0d001cc330c00730c3f001cc2c140073038d001cc0e2c00730029001cc144c007304d9001cc2c64007301eb001cc1fbc00730c0f001cc32fc00730203001cc0e74007303a7001cc0abc00730645001cc32b409b5) (ReplayFast.packedGroup 4 0xcc2c0c00330bfb000cc0e5400330c41000cc0ea400330c3f000cc0a7c00330c4d000cc0e3c003303b5000cc1edc00330231000cc0e4400330b05000cc0e340033038b000cc19040033081f000cc1364003306b7000cc000400330b91000cc157400330af3000cc1dbc003304dd000cc0e8c003303a1000cc0e7c00330393000cc1cfc003302db000cc25ec0033031f000cc000c00330b85000cc003c003302cf000cc2edc0033069b000cc313c003308c3000cc089c0033032702024003e0002000f85c88003e0aba000f85798003e063e000f85fd8003e072a000f81c88003e160a000f861f8003e103e000f826c8003e0d6e000f81c68003e0ede000f826e8003e054a000f84148003e0f36000f83c08003e073e000f85878003e1606000f81c78003e0726000f81e48003e08ca000f82c58003e011a000f80bb8003e0a62000f820e8003e00ae03d08001c0e7c000700010001c2e440007055d0001c2bcc000703090001c2fec000703950001c0e4400070b050001c0e3400070c3f0001c1dbc000704dd0001c207c000704d90001c0a94000708290001c1e6c000707810001c2bb400070b0b0001c0e2c0007002b0001c00bc000703f10001c1ad4000702f90001c00640a790001861f8000617f6000181ca8000607220001858280006071a000185818000619860001866680006161a000186728000605c200018584800060cbe000182fe800060c2a000180008000e055a000385f78000e0122))
def a5 : List (Nat × Nat) := [(0,0x180071), (1,0xe20300122074018007c03a00f), (7,0x71018009104001f40dc030010807402c00e), (12,0xe203fc1c20c004e026412208002700c004201f), (28,0x10007e83e41e80e406a033c1920c5054827c13a08e), (53,0x6f02b415209f04e826411c084)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb910048c157401230af30048c0c2401230bfb0048c0e54012303910048c2c140123038d0048c30fc0123076f0048c13740123081f0048c1364012302a50048c20a4012307810048c2bb401230b0b0048c0e2c0123002b0048c1d6c012306b50048c01f408fd001985fd80066072a001981c880066160a0019861f80066103e0019826c800660d6e001981c6800660ede0019826e80066054a00198414800660746001985c8800660002001985858006607160019858180066071e001982ad8006614e600198023800660c8a001980e880066189a0019863580066075a0019800d800660ba20019837680066100e05868007c2fec001f03950007c0e44001f0b050007c0e34001f038b0007c190c001f039f0007c0004001f0b910007c2c34001f055d0007c2bcc001f03090007c30fc001f076f0007c1374001f081f0007c1364001f02a50007c20a4001f079b0007c1e04001f03a30007c19dc001f0b0f0007c2c0c001f038f0007c0e4c001f03c90007c003c0033029b000cc1d8c00330b17000cc1d2c003300190048c00cc012300570048c2b94012309ff0048c2bdc0123031f0048c023c0123012d0048c04c4012303e70048c0bf4012305ad0048c18cc012303bf0048c055c012301630048c22c401230569026a4023e17f6008f81ca8023e0722008f85828023e187e008f840f8023e09b2008f835b8023e0002008f85c88023e0aba008f85798023e071a008f83b78023e09ba008f81528023e1052008f83cd8023e0746008f81cf8023e161e008f85818023e071e008f81c98023e0792008f82328023e0b16008f80468023e02ee008f82d68023e0ada03e6800cc1d8c0033029f000cc0e7c00330001000cc2e440033055d000cc2bcc00330309000cc2fec00330395000cc0e4400330b05000cc0e3400330c3f000cc1dbc003304dd000cc207c003304d9000cc0a9400330829000cc1e0400330b0f000cc2c0c0033038f000cc0e4c003303c9000cc1454003303b5000cc08c400330ccb000cc1a6c00330c5d000cc230c0033028d000cc0064011f005f0047c1674011f01450047c1c14011f059b0047c0174011f02cf0047c155c011f02c70047c0bf4011f03210047c30d4011f047f0047c0ea4011f01570261401760002005d85c8801760aba005d85798017617f6005d81ca801760722005d858280176187e005d840f8017609b2005d83b780176054a005d8414801760cee005d858180176071e005d81c9801760ab2005d802e8023e01ce0538802fc2fec00bf0b03002fc0e3c00bf03ad002fc000400bf0b91002fc157400bf0af3002fc0e5400bf0391002fc2c1400bf038d002fc30fc00bf076f002fc137400bf081f002fc136400bf02a5002fc20a400bf039f002fc19dc00bf0393002fc1cfc00bf02db002fc24b400bf097b002fc1da400bf031f002fc2ae400bf041d002fc040400bf00f5002fc055c00bf0569026a40066187e00198665800660ede001981188006617220019814f80066103e0019834d800661186001980d0800660d2a0019814480066051a001981cf800660002001982ae8006615e6001981848006617f6001981ca800660722001985828006609b20019835b80066071a0019826e80066054a00198414800660f36001983c080066074a001981d1800660cee00198576800661606001981c78006607260019839f80066161e00198585800660716001981e48006600be00198015800660d6a001984898006608fe0019829e800660316001981688006606460019818f80066064200198431800660aae05f68007c0a7c001f0bfb0007c0e54001f03910007c2c14001f038d0007c0e2c001f06430007c30fc001f076f0007c1374001f081f0007c1364001f00010007c2e44001f0b030007c0e3c001f03930007c0f24001f05150007c1904001f089f0007c3134001f00190007c00cc001f000f0047c166c011f00550047c167400af010f0531401561606005581c7801560726005585c88015600020055839f801560ca2005583e0826d2001f039f0007c0004001f0b910007c1574001f0af30007c0c24001f0bfb0007c0e54001f03910007c2c14001f038d0007c30fc001f076f0007c1374001f081f0007c1364001f02a50007c20a4001f079b0007c1e04001f0b0f0007c2c0c001f038f0007c0e4c001f03c90007c0c7c001f00530007c003c00ab012d002ac04c400ab0531002ac0f9c00ab02fd002ac16b400ab0175002ac0efc00ab005501e84014e17f6005381ca8014e0722005385828014e187e0053840f8014e09b20053835b8014e0002005385c88014e0aba005385798014e071a005383b78014e09ba005381d18014e0742005381cf8014e16060053814a8014e170a005383a280ea200330c3f000cc0a7c00330c4d000cc0e8c00330bfb000cc0e5400330391000cc2c140033038d000cc0e2c00330641000cc011c0033039f000cc000400330b91000cc157400330af3000cc0c240033076f000cc13740033081f000cc1364003302a5000cc20a40033079b000cc1e04003303a1000cc2c3c00330b03000cc0e3c00330393000cc0f2400330515000cc0ed400330c41000cc08c4003307b7000cc0ea4003300190029c167400a701450029c1c1400a705e70029c166c00a704e30029c0af400a700570029c017400a705570029c0bf400a7011d0029c0c8400a704230029c055c00a703c10029c014c08fd005d81cf801760002005d85c8801760aba005d857980176028a005d81848017617f6005d81ca801760722005d858280176187e005d840f8017609b2005d835b801760ede005d8152801761052005d833b801761606005d81c7801760726005d8232801760ab2005d80ac801760f060538802bc0e7c00af0001002bc2e4400af055d002bc2bcc00af0309002bc2fec00af0395002bc0e4400af0b05002bc30fc00af081f002bc136400af076f002bc0a9400af0829002bc2c3c00af0b03002bc0e3c00af0393002bc0f2400af005d002bc000c00af0555002bc0c8407cd) (ReplayFast.packedGroup 3 0x76b0008c02040023008b0008c1bb4002305ad0008c00440d81005d80078017617f6005d81ca801760722005d858280176071a005d81c5801760c86005d8000801761722005d8586801760aba005d857980176187e005d83b78017609ba005d840f8017609b2005d8152801761052005d83c080176073e005d833b801761606005d81c7801760726005d839f80176161e005d81e4801760a2a005d8118801760032005d858880176162e005d80e7801761996005d834d8017618ba005d846180176051a005d80d08017600be005d834a801760b3a005d8144801760f1a005d8274801760122005d802e8029e0aae00a7817e8029e064200a7823f8029e02ae087c8048c0e7c0123003b0048c00040123))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3910008c2c140023038d0008c30fc0023076f0008c13740023081f0008c1364002300570008c2b94002300330008c1adc0023055d0008c2bcc002302a50008c20a4002303a30008c0e7c00230aed0008c2bac00230b0b0008c0e2c0023055b0008c011c002308810008c1914002301d10008c3134002300550008c2bdc0023031f0008c014c0023) (ReplayFast.packedGroup 0 0x230b910008c000400230bfb0008c0e540023))))
def a6 : List (Nat × Nat) := [(7,0xe2038418009e04000c0042010), (8,0x3880e1060024410004f018008003e01d), (12,0x1c4070833c180091018008003e01d), (42,0x3880ff07e83841a80c0), (43,0xe202000fe04f01800bc05a01f), (46,0xe2038419e0c004f0200060010), (71,0x1c4060024410007d03700c002c00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0f0019c2c2c006703930019c0f24006709ff0019c2bdc006707690019c0c7c00670b530019c00cc00a702cf0029c04b400a701310029c0f9c00a702c70029c0bf400a705ad0029c264400a70b8f0029c0b0c00a700a105bc400ce17f6003381ca800ce072200338582800ce187e0033840f800ce09b20033835b800ce0002003385c8800ce0aba00338579800ce071a003383b7800ce09ba00338152800ce1052003383cd800ce0746003381cf800ce161e00338581800ce071e003381c9800ce079200338232800ce0b1600338046800ce114e003382d680f9a00330bfb000cc0e5400330391000cc2c1400330c3f000cc207c003304d9000cc1adc00330001000cc2e440033055d000cc2bcc0033038d000cc1dbc003304dd000cc0a9400330829000cc0e8c003303a1000cc0e7c0033038b000cc2bf40033063d000cc0e2400330b0f000cc2c2c00330b03000cc0e3c00330393000cc0f2400330515000cc156c00330047000cc1914003301d1000cc313400330c47000cc0ea400330709000cc00640067059d0019c043c006706bb0019c022c0067008d0019c0294006704770019c1684006708230019c22cc006703e70019c0bf4133d001985fd80066072a001981c880066160a0019861f80066103e0019826c800660d6e001981c6800660ede0019826e80066054a00198414800660f02001981d2800660746001981d08006617220019800080066161e0019858180066071e001981c98006607920019802a800660f82001984cb8006615ee001981678006608ca0019804680066014a001982d6800660706001980b080f9a002302dd0008c157400230c3f0008c1dbc0023081f0008c0e94002303a30008c0e8400230b030008c0e3c002303930008c2e44002300010008c1cfc00230bfb0008c0e54002303910008c0ed4002302310008c004400330b11000cc1d8c003301cf000cc332c0033069b000cc230c003301a1000cc1a5400330197000cc075c003300190019c2db40067024d0019c2dcc00670b6f01f240066039e001983b1800660462001982ae800660742001981a08006607da001983288006604ae001986148006618b6001983618006612f200198212800661072001981ab807d200230b030008c0e3c00230bfb0008c0ed4002302310008c0e54002303910008c2c140023038d0008c0e2c002306430008c0b7400230c3f0008c207c002304d90008c1adc0023076f0008c1374002302a50008c20a40023055d0008c0e94002303a10008c0e4c00230b910008c00040023073f0008c2c2c0023029b0008c156c002300190008c19140023029f0008c2e3400230c4d0008c23cc00230af70008c2db4002307b70008c265c002303ad0008c0b3c0023066b0008c023408c9000380078000e05ba000380008000e1722000385fd8000e072a000381c88000e161a000382ae8000e15e6000385828000e071a0003861f8000e0ede0003826e8000e103e0003826c8000e074a000381d18000e1616000381c58000e1606000381c78000e0726000381e48000e0a2a000380198000e076a000381188000e00060011818f800460b360011856f800460c8a001182ad800461622001180e780046049a001185b98004616de03e48001c2fec000703950001c0e4400070b0d0001c2c0c0007038f0001c2c1400070c3f0001c207c000704d90001c00cc000703b50001c08c40007002f0001c2e44000700010001c2bb40007038d0001c1dbc000704dd0001c0e2c0007002b0001c1ad400070b0b0001c0fc40007028f0001c0e7c0007055d0001c2bcc000703090001c0a94000708290001c1e6c000707810001c000c00230b110008c2c5c002301cf0008c0bd4002308c30008c0a340a79000f85fd8003e072a000f81c88003e160a000f861f8003e161a000f840f8003e09b2000f835b8003e0002000f85c88003e0aba000f85798003e0ede000f81528003e1052000f81cf8003e0cee000f81c68003e0716000f85818003e071e000f81c98003e0792000f828a8003e001e0011814e8004614ee0011847d800461626001183e780046076a001180088014e00a6005d82cd8017600ae005d82ce801760d76005d80c68017602b2005d8357801760e820544802bc194c00af0b03002bc0e3c00af0393002bc2e4400af0001002bc1cfc00af025b04da4014e073e005380008014e1722005382ae8014e15e6005381848014e17f6005381ca8014e0722005385828014e187e0053840f8014e09b20053835b8014e071a005383b78014e09ba005381528014e1052005383cd8014e0f02005381d18014e0cee005385878014e1606005381c78014e0726005381e48014e063e005382bf8014e09d2005380298015e025a005780988015e07ce0057817e8015e077e05ac8029c000400a70b910029c157400a70af30029c0c7c00a7039f0029c0c2400a70bfb0029c0e5400a703910029c2c1400a70c3f0029c207c00a704d90029c1adc00a7076f0029c0a9400a708290029c0e8400a704650029c023c00a701590029c0254091d0011858180046071e001185fd8004611f6001181da800460002001185c8800460aba0011857980046072a001181c880046160a001181c680046187e001183b78004609ba0011840f8004609b200118152800461052001181d2800460742001181cf800461616001181c98004607920011828a80046005a00118018800460bf6001181ec800460b42001185ae800461912001180c58004605860011835781672001f0bfb0007c0e54001f03910007c2c14001f038d0007c30fc001f0b0d0007c1dbc001f04dd0007c207c001f04d90007c0a94001f08290007c0e8c001f039f0007c2e44001f00010007c2c3c001f038b0007c2c0c001f038f0007c0e4c001f03c90007c190c001f000f0008c0174002303b50008c00cc002300570008c2b94002300110029c2c4400a70b170029c27fc00a7003b0029c2bdc00a7008f0029c04b400a701310029c0f9c00a705ad0029c18cc00a700810029c0234100d) (ReplayFast.packedGroup 4 0xc3f0008c207c002304d90008c1adc0023038d0008c1dbc002304dd0008c0a94002308290008c1e6c002307810008c0e94002303a10008c2bb4002303930008c1cfc00230b0b0008c0e2c002303c90008c14540023028f0008c00b4002300310008c17ec002300370008c22f4002303d90008c1ad4002305a10008c2d7400230c890008c062c002303bf0008c0b0c0023059d0008c2db4002302d10008c052c0023034b0008c091c002304270008c0b5c06e5000380078000e05ba000381cf8000e0002000385c88000e17f6000381ca8000e0722000385868000e0aba000385798000e0612000385828000e187e0003840f8000e09b20003835b8000e071a000383b78000e09ba000381528000e1052000383c08000e074a000385858000e0716000385818000e071e000381c98000e07920003828a8000e0c86000380018004600220019800c800ce16220033858b800ce0f9a0033801d800ce075a003380198014e0b3a005380998014e0292005380878014e0d76005380458014e011a005385a78014e0d6603f48019c2fec00670b030019c0e3c006703a50019c0e54006703910019c2c140067038d0019c0e2c006706430019c006400670b110019c1f34006703ad0019c073c006707630019c0d240067039f0019c000400670b910019c157400670af30019c0c2400670c3f0019c207c006704d90019c1adc0067076f0019c1374006702a50019c20a40067079b0019c1e04006703a30019c0e840067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x38f0008c2fec002308fb0008c0ed4002301cb0008c000400230b910008c2c4c002302dd0008c0e7c0023055d0008c2bcc002303090008c0e54002303910008c2c140023) (ReplayFast.packedGroup 0 0x8c2c0c0023))))
def a7 : List (Nat × Nat) := [(1,0x3880e10600278060010), (7,0x3880e10600200060010), (8,0x1c4070830013e09104080c003a00f), (43,0x3880ff07e838418009f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b83f28006e03de001b83d28006e067e001b83da8006e048605508007c0e7c001f00010007c2e44001f0bfb0007c0e54001f03910007c2c34001f055d0007c2bcc001f03090007c000c001f0afb0007c2d2c001f0b050007c0e34001f038b0007c190c001f0b030007c0e3c001f03930007c19dc001f0b0b0007c30fc001f076f0007c1374001f081f0007c1364001f06b70007c2994001f0b170007c2a6c001f07630007c1d2c001f00eb0007c003c0037002b000dc0064003702a5000dc20a400370781000dc2c3c003703c9000dc0b8c0037001b0016c0ed4005b08190016c04b4005b01310016c2d34005b03e70016c1e5c005b02fd0016c0c540901002b85c8800ae0002002b833b800ae1606002b81c7800ae0726002b803e800ae0102002b832a826a200370b03000dc0e3c00370393000dc0f2400370515000dc000400370b91000dc2fec00370395000dc0e4400370b0d000dc000c00370afb000dc2c140037038d000dc0e2c00370643000dc19dc00370b0b000dc30fc0037076f000dc13740037081f000dc1364003706b7000dc2d2c00370a65000dc2c5c0037039f000dc2a6c00370763000dc1d2c00370011000dc166c0037055d000dc2bcc00370b8b000dc2b94003703a5000dc0d24003702a5000dc20a4003703a1000dc0d0400370781000dc0fb40037001b0015c0dac0057024f0015c29140057075d0015c0a84005702cd02404006e074a001b85c88006e0002001b85fd8006e072a001b81c88006e161a001b80018006e15f6001b85a58006e0aba001b85798006e160a001b81c68006e187e001b83b78006e09ba001b840f8006e09b2001b835b8006e1536001b81c58006e0c86001b85c58006e15ca001b85818006e071e001b81c98006e0792001b828a8006e0cee001b85858006e14ca001b858b8006e073e001b83b18006e0e96001b80088006e0b36001b813c8006e0032001b81678006e01d6001b83288006e0692001b81528006e1052001b83c08006e198a001b83d88006e06d2001b841e8006e127e001b82168006e075a001b81498006e05a6001b81fa8006e060a0702800cc003c00330001000cc2e4400330bfb000cc0e5400330391000cc2c340033055d000cc2bcc00330003000cc2bec00330b03000cc0e3c00330393000cc19dc00330b0b000cc2c140033038d000cc30fc0033076f000cc13740033081f000cc1364003306b7000cc2d2c0033038b000cc190c00330a65000cc2c5c003300eb000cc0e7c00330a9b000cc1d8c0033074b000cc0c24003302a5000cc20a4003303a5000cc0e8c00330465000cc1c340033008b000cc1954135100118000800461722001182ae8004615e6001180758004617f6001181ca800460722001185a580046073e0011818480046160a0011861f80046103e0011826c800460d6e001181c6800460ede0011826e800460cee001185878004616160011858180046071e001181c98004614fe0011818f8004602a2001180aa8004615ba0011832a81c62001f00010007c2e44001f0bfb0007c0e54001f03910007c2c34001f055d0007c2bcc001f00030007c2bec001f0b030007c0e3c001f03930007c19dc001f0b0b0007c2c14001f038d0007c30fc001f076f0007c1374001f081f0007c1364001f06b70007c2d2c001f038b0007c190c001f0a650007c2c5c001f00eb0007c0e7c001f0a9b0007c1d8c001f074b0007c2e2c001f0ae50007c0e94001f03490007c0c24001f02a50007c20a4001f079b0007c1e04001f0aed0007c00ac001f002f0007c0fc4001f075b0007c1ad4001f02f50007c01f4001f01510007c05bc001f03f50007c1204001f03bd0007c28b4001f03ad0007c0b34001f02d10007c09440eb9000385fd8000e072a000381c88000e160a0003861f8000e161a0003840f8000e09b20003835b8000e0002000385c88000e0aba000385798000e0ede000381528000e1052000381d28000e1606000381c78000e07260003839f8000e071a000381c58000e07920003828a8000e001e0003816e8000e00060011814e8004614ee0011847d800460f9e001181da8004600220019800c8006e0b3a001b85b68006e0266001b80a48006e0d76001b81a58006e031a001b800d800b60586002d83dc800b606e6002d8123800b606d6002d816b8109a00370bfb000dc0e5400370391000dc2c1400370c3f000dc207c003704d9000dc1adc00370b03000dc0e3c003708fb000dc0ed40037076f000dc0a9400370829000dc000400370393000dc0f2400370515000dc2e4400370019000dc1674003706bb000dc04cc003701cb000dc0e94003703a1000dc2d740037002d000dc22f400370601000dc006c006303ad0018c08d40063024902254006e187e001b83b78006e17f6001b81ca8006e0722001b85828006e054a001b84148006e071a001b826e8006e011a001b82d08006e103e001b826c8006e0d6e001b80008006e1722001b82ae8006e15e6001b83cd8006e0746001b81cf8006e0716001b857e8006e0c7a001b81c48006e161e001b85818006e071e001b81c98006e0792001b800d800c6083a0031808f800c607ce003182c5800c60d5200318024800c6017a04be8016c0e94005b034b0016c30fc005b076f0016c2e44005b0c570016c0cbc005b036b0016c24fc17250019858180066071e001985fd8006611f6001981da800660002001985c8800661626001981cf800660aba00198579800660612001981ca8006607220019858280066187e0019840f8006609b20019835b80066071a001983b78006609ba00198152800661052001983cd800660f02001981d18006615da001985758006619120019802b80066050e0019857b80066063e0019800c800b6075a002d800d800b60206002d8335800b60a7a002d803f800b6011a002d817e800b60912002d802481b020033025b000cc3224003301cb000cc23ec00330653000cc0e94003303a3000cc0e8400330235000cc315c0033044b000cc1f2c00330b89000cc07e40f0d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf3000cc30fc0033076f000cc13740033081f000cc13640033039f000cc19dc00330b0b000cc2c0c0033038f000cc0e4c003302e3000cc0aec003304d3000cc29a40033005b024c4003e17f6000f81ca8003e0722000f85868003e0002000f85c88003e0006000f857d8003e1696000f85828003e187e000f840f8003e09b2000f835b8003e0aba000f85798003e071a000f83b78003e09ba000f81d08003e0682000f81d28003e0746000f81cf8003e0716000f85818003e071e000f81c98003e0792000f828a8003e0c86000f854d8003e1716000f81a48003e15ca000f83288003e0032000f81678003e001e001b816e8006e0326001b82cd8006e04f2001b85b98006e102e001b82148006e04ee) (ReplayFast.packedGroup 2 0x6e0f5e001b81d28006e0742001b81cf8006e04ee001b80f88006e0f4a001b80df8197200330bfb000cc0e5400330391000cc2c140033038d000cc0e2c0033000f000cc0a74003307cf000cc29dc003302f3000cc2c3400330001000cc2e4400330003000cc2bec00330b4b000cc15740033))))
def a8 : List (Nat × Nat) := [(1,0x1c40708300060010), (7,0x1c40600278060010), (8,0x1c4060024410007d030807c032016), (12,0x3880d50600168060010), (13,0x3880ff07b835013e08e), (21,0x71025a0c0030816007002000f806402c00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38f0019c0e4c006703c90019c2fec006703950019c0e4400670b050019c0e340067038b0019c19dc006700030019c20ec00670b0b0019c03740067070b053e400c60ca200318198800c6127a003181d2800c6068e003181d0800c6034a00318259800c617fe00318251800c60f4600318669800c604ea0cce800cc000400330b91000cc2bbc00330bfb000cc0e5400330391000cc2c140033038d000cc0e2c00330645000cc19bc00330b03000cc0e3c00330393000cc0f2400330677000cc000c0033083b000cc0e8c0033073f000cc2c2c00330c3f000cc1454003300190018c1b24006309310018c16cc00630afb0018c0ea400630a990018c2a541525001980018006617f6001981ca8006607220019858280066071a001981c5800661722001980008006615fa0019831e8006607120019858180066071e001981c98006607920019833b8006610760019833780066159a0019857780066004a001981d180066073e0019858580066187e0019816a8006606120019800c800c615f6003182f2800c6152a0031849c800c614fa00318032800c602e6003181d6800c614da00318516800c6051a00318533800c6125e0031815380f7a0033039f000cc0c24003302d5000cc0e8c00330047000cc000c00330bfb000cc0e5400330391000cc2c140033038d000cc0e2c00330b91000cc000400330afd000cc18f400330389000cc2c0c0033038f000cc0e4c003303c9000cc19dc0033083b000cc19bc00330acd000cc0e9400330aef000cc0d1c00330c3f000cc0cc400330645000cc0e8400330341000cc1e04003303ed000cc1cfc00330b0f000cc145400330399000cc003c003302cf000cc00640063059d0018c1ae4006301330018c0514006305e70018c155c0063012f0018c0f4c006303b50018c0b1c006303210018c19f40063087d0018c243c006304c30018c0af4006302cb0018c0ea4006309350018c067c006304af0018c08bc00630ce10018c1f44006303b30018c106c0063068b0018c140406a1001985fd80066072a001981c880066160a001981c6800660716001983228006600620019816280066073e0019818480066074600198023800660006001985c88006600020019857e800660c7a001981c4800661606001981c7800660726001981e4800660cee0019841d800660cde0019856680066187e0019819880066004a001981d0800660682001984548006615ee0019818f80066003200338017800ce08ce003381f4800ce098600338151800ce0596003381d4800ce033e04388018c2c0c0063038f0018c0e4c006303c90018c2fec006303950018c0e4400630b050018c0e340063038b0018c2e44006300010018c19dc006300030018c20ec0063008b063c400be0126002f804a81dda0033039f000cc262c0033031f000cc0b6c003302d5000cc0e8c00330047000cc0e9400330347000cc0fb4003303a1000cc2e4400330001000cc19dc00330b0f000cc30fc00330bfb000cc2c0c0033038f000cc0e4c003303c9000cc0c6c0033009f000cc020c003303e7000cc0ff4003302c7000cc2b84003303b5000cc121c00330135000cc0064005f0bfd0017c1824005f02930017c15e4005f04d50017c00b40b810019818f80066073e0019818480066074600198023800660cde001981d080066172200198000800660cee0019858180066071e001981c98006605c60019800c800be005a002f8269800be0b26002f82e4800be012a04688016c0e7c005b03090016c19bc005b037f0016c02640dd10019818f800660612001985c88006600020019833b800661606001981c780066072600198171800660b82001982478006609a60019804a800660b92076a8007c000c001f00250007c19bc001f0b030007c0e3c001f03930007c0f24001f0bfb0007c0e54001f03910007c2c14001f038d0007c0e2c001f0b910007c0004001f06770007c20ec001f03a30007c2c2c001f0c7b0007c0194001f008b0007c25b4001f04650007c1214001f00790007c223c07b9000381d28000e1722000380008000e0cee000385818000e071e000381c98000e0e7e000385858000e187e000385fd8000e072a000381c88000e160a000381c68000e0716000381e48000e0a2a000385868000e103e000383b78000e0aba0003826c8000e09ba000385798000e0006000f857d8003e1696000f800780066053a0019853b800660f9e00198075800661866001982cd80066005e0019816e80066168a0019813c80066005a00198167800660c0a001985be8006605860019812e800660576001981b5800660032003181da800c614d200318254800c601e60031808a800c6075a0031806980dd2005b00010016c2e44005b0bfb0016c0e54005b03910016c2c34005b055d0016c2bcc005b00030016c2bec005b0b050016c0e34005b038b0016c003c005b0a770016c03ac005b029d0016c1f3c005b0b4b0016c30fc005b076f0016c1374005b081f0016c1364005b03a30016c29ac005b06cf0016400be1606002f81c7800be0726002f81e4800be0a2a002f8000800be1722002f8007800be053a002f8001800be15f6002f85fd800be072a002f81c8800be161a002f8582800be071a002f81c5800be0f9e002f8619800be0b36002f82ae800be15e6002f853b800be01d6002f83f3800be0ca6002f83e4800be1696002f861f800be103e002f826c800be0d6e002f83b7800be054a002f8414800be074a002f81d0800be073e002f856d800be1566002f813c800be0032002f83d7800be005a002f8167800be085a002f813b800be03e2002f83d2800be037e03e08016c0004005b0b910016c2fec005b03950016c0e44005b0b0d0016c1574005b0af30016c000c005b0afb0016c2c14005b038d0016c0e2c005b000f0016c29dc005b00eb0016c0a74005b07cf0016c2d2c005b0c3f0016c1dbc005b04dd0016c207c005b04d90016c19dc005b0afd0016c2c2c005b0b030016c0e3c005b03930016c29ac005b0a750016c03f414d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xafb0018c0b4400630031001bc1b24006f05b3001bc195c006f0367001bc0d94006f03a9001bc2a64006f09fb001bc2bdc006f070b001bc0ed4006f04ed001bc2064006f05dd001bc13fc09a9003183ea800c6055600318581800c6071e003181c9800c60792003185fd800c6072a003181c8800c6160a003181c6800c60716003185c8800c600020031833b800c600060031841d800c60e7e0031816a800c60066003181d6800c613ea0031835c800c61722003183ea800c613ea00318221800c6034a0031861f800c606620031849e800c6074a003181a3800c60746003181d0800c6073e00318328800c6006200378518800de03ee003784a88128a006700010019c2e4400670afb0019c2c0c0067) (ReplayFast.packedGroup 2 0xcc2fec00330395000cc0e4400330b05000cc0e340033038b000cc191400330b03000cc0e3c00330393000cc0f2400330b91000cc000400330677000cc000c0033083b000cc0e8c00330b0b000cc30fc00330515000cc0b8c00330aef000cc0cc4003300190018c2c44006307d50018c24f40063))))
def a9 : List (Nat × Nat) := [(1,0xe20300060010), (7,0x3880e106002640dc03001780b003e01d), (12,0xe2030010003001780b003e018), (22,0xe201e40b2057013008003e01a), (23,0x2dc0ee03e01b80c005e02a010007c034011), (25,0x1c4070030010007902680c005e01f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a3001dc0e8400770c3f001dc1f54007709a7001dc190400770047001dc004c00770033001dc00ec00a706ed0029c328c00a7076b0029c118400a704c10029c0a5400a700950029c0a2c00a703a90029c0fa400a7023f0029c0b2c0b79003b81d1800ee0f02003b83cd800ee0006003b81cf800ee0612003b818f800ee0066003b816a800ee0cde003b8581800ee071e003b81c9800ee0792003b85fd800ee072a003b81c8800ee160a003b81c6800ee0716003b85c8800ee0002003b833b800ee1076003b81d2800ee0742003b8585800ee00ea003b803b800ee013e003b81fe800ee0076005380298015602e6005585af801560b560b148029c011c00a70b910029c000400a706770029c2c2c00a70b030029c0e3c00a703930029c245c00a706bf0029c0dfc00a701710029c261409a9003b818f800ee0612003b85c8800ee0002003b833b800ee1606003b81c7800ee0726003b8247800ee0b82003b804a800ee09aa003b82e481daa00670b910019c000400670aed0019c2c2c00670bfb0019c0e54006703910019c2c140067038d0019c0e2c0067001d0019c0084006703ff0019c1ad40067096d0019c0be40775001985fd80066072a001981c880066160a001981c680066071600198321800660cde0019858180066071e001981c9800660792001985c88006600020019833b8006600060019841d800660e7e0019858580066187e0019828a8006605560019800c800ce052e003384c4800ce162200338019800ee0d92003b8498800ee15f6003b801d8014e0fd6005382ce8014e156a005385c382a4200770001001dc2e4400770b03001dc0e3c00770393001dc1cfc007703c9001dc2fec00770395001dc0e4400770b05001dc0e340077038b001dc19dc00770003001dc20ec00770643001dc006400770033001dc24c400770afb001dc0e7c0077003b0029c009400a70b0f0029c2c2c00a70af70029c014c00ab04dd002ac29e400ab0aad002ac208400ab006304414014e1606005381c78014e0726005385c88014e00020053839f8014e0792005385fd8014e072a005381c88014e160a005381c68014e07160053833b8014e00060053841d8014e0d720053857b8014e0c860053800c8014e0066005384988014e15f60053828a8014e0d92005380128014e0cde005383c08014e07460053861f8014e06620053801b8014e00a6005580708015601ca0055826a8015602c60b488029c000400a70b910029c2c0c00a7038f0029c0e4c00a7073f0029c0f2400a70bfb0029c0e5400a703910029c2c1400a7038d0029c0e2c00a706770029c000c00a7083b0029c00cc00a709310029c2bec00a705150029c1b2400a7039f0029c00ec00a700250029c19bc00a70b0b0029c30fc00a706e30029c208400a700630029c022c00a701170029c132400a704670029c284c00a7028b0029c0a8c0b4d003785fd800de072a003781c8800de000600378582800de071a003781c5800de0c86003785c8800de000200378585800de052e003784c4800de1622003781cf800de007600378183800de004a00378337800de1606003781c7800de0726003781e4800de0cee0037841d800de074a003781d1800de187e0037803c800de013a00378299800de12220037839a800de0ea200378031800de01160037854c800de13e6003781da800de14760be28019c2fec006703950019c0e44006700030019c2e44006700010019c2c2c00670b050019c0e340067038b0019c0a5c006709890019c2c440067039f0019c00ec006700250019c2c0c0067038f0019c0e4c006703c90019c19dc0067083b0019c2c3c006702d50019c00dc00670afb0019c00cc00a700eb0029c2b0400a703ad0029c1b8c00a70053002ac27d400ab04dd002ac2ab400ab09c1002ac021c1105005385c88014e00020053833b8014e1606005381c78014e07260053857b8014e145a005380aa82082006f02d5001bc2fec006f0395001bc0e44006f0003001bc2e44006f0001001bc2c2c006f0b05001bc0e34006f038b001bc0a5c006f0989001bc2c44006f039f001bc0c1c006f0025001bc19bc006f03a5001bc0e8c006f03a1001bc19dc006f0b03001bc0e3c006f0393001bc1cfc006f0b0f001bc0f24006f0515001bc2b54006f0bb9001bc2b5c006f00370029c166c00a709ff0029c167400a707410029c278400a705390029c155c00a706fd0029c0c8400a704e9043e400de0002003785c8800de1606003781c7800de0726003781e4800de1616003781cf800de060e003785fd800de072a003781c8800de000600378582800de071a003781c5800de052e003784c4800de162200378587800de0cde00378569800de15de003785dc800de17760037856a800de004a003781d1800de07420037833b800de063e00378018800de08ce00378049800de091e00378274800de09c20037805181e420063031f0018c30fc006303310018c0e94006303490018c1e04006303a30018c2fec00630b030018c0e3c006302a70018c027c006307850018c122c006303ad0018c0b34006301a50203400660556001985fd80066072a001981c880066160a001981c680066071600198321800660006001981488006617220019800080066161e0019858580066187e0019858180066071e001981c98006607920019828a800660c8a0019800c800c610120031857d800c6006200378364800de1016003781d4800de136e0037803d800de010a09c08018c000400630b910018c000c00630bfb0018c0e54006303910018c2c140063038d0018c0e2c006306450018c190c006300190018c202400630afb0018c0a4400630b7b0018c0e8c0063006f0018c2c0c0063038f0018c0e4c006303c90018c2c3c00630b0b0018c29e4006300250018c19bc006306770018c20ec006307810018c0e7c00630c3f0018c0b5400630ac10018c2704006306470018c022c006301590018c222c006307190018c1c9400630a2d0018c2b94006302bb0018c042400630b870018c29040769) (ReplayFast.packedGroup 3 0x5d81c7801760726005d80aa8017602e60a2c802ac19bc00ab03a5002ac0e8400ab0b91002ac000400ab0677002ac2fec00ab0b03002ac0e3c00ab0393002ac26a400ab0627002ac0aec00ab0a3901da4014e187e005381528014e17f6005381ca8014e0722005385828014e0efa0053826c8014e0f36005383c08014e074a005381d18014e0742005385818014e071e005381478014e004e005380198014e185e005381da8014e16220053851c8014e06920b7e801dc0c7c0077039f001dc0c240077066f001dc2c0c0077038f001dc0e4c007703c9001dc2fec00770395001dc0e4400770b05001dc0e340077038b001dc2e4400770001001dc19dc00770003001dc20ec0077079b001dc1e040077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a1001dc30fc007704d9001dc074c007702a5001dc1df40077066f001dc1e04007703a5001dc0e8c0077039f001dc0b5400770309001dc0c7c0077003b002ac2bec00ab0443002ac014c00ab005d002ac13bc00ab09a9002ac015400bf04f1002fc0aec00bf00fb002fc028400bf0a39002fc160c00bf00d901da401760002005d85c8801761606) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x393001dc2e4400770001001dc1cfc007703c9001dc2fec00770395001dc0e4400770b05001dc0e340077038b001dc19dc00770003001dc20ec007706b9001dc2bdc0077) (ReplayFast.packedGroup 0 0x770b03001dc0e3c0077))))))
def a10 : List (Nat × Nat) := [(12,0x3880c004f020006002f), (24,0x1c40be030015a09d04001f40f202b), (25,0x3000e803c01d80e006402d00f807402200f), (27,0x7101fe0f906002b413c06101800bc056019), (29,0x1c407e030013208003c80c005c01f), (41,0x7102000ff06002640e8038017007c02200f), (46,0x38811f07e03e0180061)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a30010c1cfc004305150010c2bdc004306b90010c01bc004306c90010c24c40043026f0010c2bec0043043b0010c2a9c004303a90010c2e54004302650010c0084011b008d0047c018c011f00610047c05cc011f05af0047c1bfc011f062d0047c16fc011f04d10047c0eb4011f07430047c1a7c19a9008d858180236071e008d81c9802360792008d85fd80236072a008d81c880236160a008d81c6802360716008d85c8802360002008d833b802361076008d85858023613a6008d80b78208200430bfb0010c0e54004303910010c2c140043038d0010c0e2c004306430010c2e44004300010010c2c2c004309890010c2c4400430c3f0010c1dec00430b030010c0e3c004300270010c0074004300210046c0ed4011b03d90046c2fac14b5006f8000801be1722006f857b801be17f6006f81ca801be0722006f8582801be071a006f81c5801be073e006f801d801be0e96006f8322801be187e006f8152801be0032006f83be801be0c86006f8581801be071e006f81c9801be0792006f833b801be0006006f841d801be0f36006f83c0801be1616006f816a801be063e006f802a801be00de008d857d80236158e008d802e8208200df039f0037c1e0400df079b0037c000c00df0bfb0037c0e5400df03910037c2c1400df038d0037c0e2c00df06430037c30fc00df02a50037c006400df077d0037c00ec00df06450037c0c7c00df00550037c0b5400df0b910037c000400df0b0b0037c262400df0b110037c0c1c00df074b0037c19bc00df0b030037c0e3c00df03930037c0f2400df06770037c20ec00df03a30037c2c3c00df0bbb0037c2ee400df056d0037c15a400df006f0046c2444011b00630046c0264011b06030046c1354011b01630046c16ac011b03e70046c2c54011b068901f4401be0746006f82b6801be063e006f816a801be073e006f8183801be0f36006f83c0801be1722006f8000801be0cee006f8587801be1606006f81c7801be0726006f81e4801be0a9e006f8525801be07ce006f858a801be09d2006f838980fa200ab0307002ac2e4400ab0001002ac2bb400ab0b0b002ac2fec00ab0395002ac0e4400ab0b05002ac0e3400ab038b002ac007400ab0021002ac0ffc00ab06b5002ac25dc00ab02f501de400ee17f6003b81ca800ee0722003b8582800ee0032003b826c800ee071a003b81c5800ee0c86003b8581800ee071e003b81c9800ee0792003b85c8800ee0002003b833b800ee0006003b841d800ee0e7e003b861f800ee0a2a003b801d8015600aa006f8364801be1262006f83f5801be06ca006f857d801be1562006f819a801be127a0be4802ac0e8400ab0c3f002ac2fec00ab0395002ac0e4400ab0b05002ac136400ab01d3002ac0a9400ab077d002ac2c0c00ab038f002ac0e4c00ab03c9002ac0e3400ab038b002ac2e4400ab0001002ac19dc00ab0003002ac20ec00ab0b0b002ac0b5400ab00550037c2bec00df005f0037c01bc011b00650046c0184011b01550046c26dc011b062d0046c0ea4011b03ad0046c2e04011b0a870046c2864011b06410046c004c14d9006f8000801be1722006f857d801be05aa006f81d2801be0696006f8337801be1606006f81c7801be0726006f81e4801be17f6006f81ca801be0722006f8582801be071a006f81c5801be0cee006f8001801be1076006f81d1801be0742006f81cf801be187e006f84d4801be0576006f8037802361622008d81948023600ee008d81da802360102008d85408023606d2093e8040c28cc198900778000801de17220077857d801de1606007781c7801de0726007781e4801de17f6007781ca801de072200778582801de071a007781c5801de0cee00778001801de1076007781d1801de073e00778585801de05c60077806c801de103200778551801de0a0a09368037c0c2400df0b910037c000400df06770037c2c2c00df0b030037c0e3c00df03930037c1a1400df076b0037c054c00df009504004017e0742005f861f8017e17f6005f81ca8017e0722005f85828017e09b2005f80e98017e0cca005f83bd8017e054a005f83be8017e1606005f81c78017e0726005f81e48017e071a005f81c58017e1722005f80008017e0cee005f80018017e1076005f81488017e0f02005f81d28017e1616005f80138017e003a005f80108017e07fe005f81da8017e07b2005f84498017e0752005f854c8017e136e005f82868017e00c2005f80c18017e00f6005f81538017e14f6005f848e82b9200ab039f002ac0c2400ab03a1002ac30fc00ab01d3002ac19bc00ab0b03002ac0e3c00ab0393002ac0f2400ab0bfb002ac0e5400ab0391002ac2c1400ab038d002ac0e2c00ab0b91002ac000400ab0677002ac000c00ab083b002ac1e0400ab03a3002ac1cfc00ab0b0b002ac145400ab07d5002ac269c00ab09b3002ac190400ab0145002ac011c00ab0013002ac2d7c00ab03f7002ac015400bf0469002fc1afc00bf0295002fc14e400bf05d3002fc0c8c00bf06e1002fc139400bf0875002fc0af400bf028b002fc0b2c0b79005581cf80156061200558337801561606005581c7801560726005581e48015617f6005581ca8015607220055858280156071a005581c580156172200558000801560cee0055841d801560f36005583c08015607460055858580156003a0055801980156122e0055819180156030e0ad8801dc0e8400770c3f001dc2fec00770395001dc0e4400770b05001dc0064007704d9001dc074c00770665001dc1dec007702a5001dc1df40077038d001dc0e2c00770643001dc19bc00770b03001dc0e3c00770393001dc0f2400770b91001dc000400770677001dc000c0077083b001dc0e8c0077073f001dc2c2c00770515001dc2bdc007706b9001dc00ec00ab06c9002ac24c400ab0529002ac09bc00ab0afb002ac0ea400ab0a99002ac333c00ab08ad002ac26dc00ab0059002ac018400ab016d002ac2a8c00ab0685002ac208400ab03b5002ac2c4400ab0a09002ac2fac0f59) (ReplayFast.packedGroup 3 0x6f81ca801be0722006f8582801be071a006f81c5801be1722006f8000801be0cee006f8001801be1076006f83cd801be0746006f8587801be1616006f828a801be1772006f856b801be1366006f83a0801be028a006f829c801be15b2006f81b8801be08f6006f837e801be0132006f80b2801be079e006f8274801be07ce006f81908123a00430bfb0010c0e54004303910010c000c00430b050010c0e340043038b0010c190c00430b910010c000400430b0b0010c00ec004309890010c2c440043039f0010c1d2c004306450010c30fc004302a50010c00640043077d0010c136400430b030010c0e3c004303930010c0f24004306770010c20ec004302910010c0e84004303410010c0e940043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c90046c2fec011b03950046c0e44011b0b050046c0e34011b038b0046c2e44011b00010046c19dc011b00030046c20ec011b079b0046c1e04011b03a50046c0e8c011b0b0b0046c0ffc011b00550046c181c011b02f50046c0c8c011b009d0046c16c40e61006f81cf801be060e006f8337801be1606006f81c7801be0726006f81e4801be17f6) (ReplayFast.packedGroup 0 0x46c03ac011b039f0046c0c1c011b066f0046c2c0c011b038f0046c0e4c011b))))
def a11 : List (Nat × Nat) := [(16,0x3880fc0600278100030), (29,0x3880c004f0264100030), (42,0x18007401e00dc06402d00f806402200f), (47,0x1c406002640f206101800b803e00f), (55,0xe203f41c20c00578274100079018007c032016), (59,0x1c408f038018008002780c003e00e), (64,0x3880ff07e83801a80cf06002bc13a099), (70,0x3880c003c818406002d00f806402c00f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d803a801b60a66006d81ee801b60e6a006d8230801b600da006f815c801be185a006f8146801be07ce006f8361801be075a006f8163801be0f82006f8125801be0412067a8029c2fec00a703950029c0e4400a70b050029c0e3400a7038b0029c191400a706430029c2c0c00a7038f0029c0e4c00a703c90029c2e4400a700010029c19dc00a700030029c20ec00a702910029c0e8c00a7039f0029c2bf400a7063d0029c0e2400a70b0b0029c170c00a707890029c0c0c0add003b85c8800ee0002003b8585800ee0032003b857b800ee0326003b857d800ee0006003b81cf800ee0612003b85fd800ee072a003b81c8800ee160a003b81c6800ee0716003b8321800ee0cde003b8015800ee1312003b8588800ee15a2003b81d2800ee0692003b83c0800ee0f36003b861f800ee054a003b8010800ee0efa003b818f800ee0c8a003b802a800ee0e96003b81d0800ee09b2003b80e9800ee0eda003b8581800ee071e003b81c9800ee0e7e003b81e4800ee0cee003b841d800ee0d72003b8328800ee05ba003b8148800ee0682003b81f6800ee0746003b857e800ee0c7a003b81c4800ee0db2003b8488800ee0ae2003b814c800ee009e003b804e800ee0586003b8274800ee0c0e003b84a7800ee0992003b85b5800ee137e003b81d6800ee0086003b8146800ee157a003b8144800ee0496003b82e3800ee0ece003b84cb800ee1246003b861b800ee078a003b815c800ee0676003b80f4800ee198e003b8361800ee03f6003b821c800ee04fa003b843d8104a00570c3f0015c0a9400570bfb0015c0e54005703910015c2c14005700210015c1df4005700010015c2e44005700190015c2bdc005701930015c2bec0057031f0015c0e7c005703090015c2c0c0057038f0015c0e4c0057073f0015c0f240057038d0015c0e2c005706770015c000c0057083b0015c1ae4005702dd0015c190c005703a30015c2c2c005700530015c1f54005706410015c004c0057002b001dc019400770b5f001dc132c007705cb001dc051c007700f7026a400ae0006002b85fd800ae072a002b81c8800ae160a002b81c6800ae0716002b83ea800ae0c82002b8009800ae0c86002b81d1800ae008e002b800c800ae0cde002b8581800ae071e002b81c9800ae0792002b85c8800ae0002002b833b800ae1076002b83cd800ae0f02002b8576800ae1616002b861f800ae08d2002b84b5800ae052a002b82e9800ae18ee002b803f800ae0776002b837c800ae0d6a002b80b5800ae02d205468010c000400430b910010c006400430af70010c064c00430afb0010c0c7c0043039f0010c0c2400430b030010c0e3c004303930010c1cfc004303c90010c2fec004303950010c0e4400430b050010c0e340043038b0010c19dc004300030010c20ec004306b90010c190c0043066f0010c0e8c00430b0f0010c2c2c00430c3f0010c0094004300210015c1914005709890015c1d2c00570b110015c2b4c00570bb90015c2b5400570aef0015c0cc40057002b001dc018c007700a3001dc25dc0077003b0037c053400df04e90037c163400df07910037c223c00df007901ee400ee0056003b8031800ee17f6003b81ca800ee0722003b8582800ee071a003b81c5800ee0c8a003b81cf800ee0612003b8321800ee0cde003b8581800ee071e003b81c9800ee0792003b85c8800ee0002003b833b800ee0006003b841d800ee0522003b861f800ee0742003b81a0800ee0746003b857e800ee0c7a003b81c4800ee1616003b8264800ee0f12003b8145800ee009a003b803c800ee0afa003b8017800ee0546003b823e800ee059604388015c2fec005703950015c0e4400570b050015c0e340057038b0015c1914005700030015c190c005700250015c0e7c005703090015c19bc00570b030015c0e3c005703930015c0f2400570b910015c0004005706770015c20ec005703a50015c0e8c00570afd0015c18f4005703890015c2bb400570b0b0015c1384005709110015c13a40057009d0015c2b0c005703fb04df400860006002185fd80086072a002181c880086160a002181c68008607160021832180086004a0021800c8008605ba00218337800861606002181c7800860726002181e480086172200218000800860cee0021841d800860522002181d2800860746002181d08008616160021861f800861012002183ea8008615de0021832080086001e00218167800861132002181618008604ae002183e0800860af6002181da8008606560021811d8008600c2002184dd800860a6a00218634800861796002181d68008607520021834e8008606a60021811980086033e0c66800cc2fec00330395000cc0e4400330b05000cc0e340033038b000cc190c00330b03000cc0e3c00330393000cc0f2400330b91000cc000400330677000cc000c0033083b000cc0a4400330c3f000cc0e8400330341000cc0fb4003303a5000cc0e7c00330397000cc1cfc00330b0b000cc0a9400330515000cc0064004304d90010c1df40043003b0010c1914004309890010c1d2c004303070010c2c44004303490010c00840057002b0037c1b2400df09310037c1fac00df03650037c2bec00df059d0037c2ac400df0aa70037c042c00df03350037c2e6400df0a350037c24fc00df03a90037c258400df02930037c296400df073b0037c152c076d002b81cf800ae060e002b8581800ae071e002b81c9800ae0792002b85fd800ae072a002b81c8800ae160a002b81c6800ae0716002b85c8800ae0002002b833b800ae0006002b841d800ae1616002b8037800ae15f6002b8075800ae154e002b81d4800ae011a002b8015801de00ee008f80318023e02aa09de803bc000400ef0b91003bc2bec00ef00eb003bc0b5400ef0665003bc000c00ef03a5003bc0e8400ef039f003bc19dc00ef0b03003bc0e3c00ef0393003bc1cfc00ef0b0b003bc30fc00ef0bfb003bc274c00ef09a9003bc01dc011f01510047c0aec011f03230047c0ed4011f087d0047c28dc1481) (ReplayFast.packedGroup 3 0x52d0015c0a8c09090021858180086071e002181c980086172200218000800860e7e002181e48008617f6002181ca8008607220021858280086071a002181c5800860cee002180018008610760021835c8008615ee0021800c8008605ba00218321800860cde002183cd800860f02002181d180086073e002185878008616160021861f80086054a0021818480086063e002180c98008615f600218010800ae09b2002b83be800ae0ef6002b8015800ee0c8a003b84c4800ee0e96003b802a800ee1622003b8568800ee0076006d8031801b600c2006d804c801b60146006d84bb801b600a6006d815e801b6029a006d8076801b609d2006d804b801b60752006d815f801b6009e006d83c8801b6123e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a10015c1ae400570c3f0015c0b74005705150015c1b24005705a30015c1944005706430015c19bc005703970015c2c2c005702e30015c14bc005707710015c12b4005703a90015c2a64005702cf0015c1efc005707ad0015c1364005703b50015c00940057070b0015c2064005703750015c038c005700df0015c26a4005703b70015c022c0057) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3930015c1cfc005703c90015c2fec005703950015c0e4400570b050015c0e340057038b0015c19dc005700030015c20ec005700210015c24c400570afb0015c04140057) (ReplayFast.packedGroup 0 0x5700010015c2e4400570af70015c006400570b030015c0e3c0057))))))
def a12 : List (Nat × Nat) := [(12,0x1c40600278100030), (16,0x3880fc06002780f2030), (21,0x3880fc0600278132030), (41,0x1c4096046018009e04c016006002d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb11000bc2b44002f0ad7000bc0934002f001d000bc00ac002f0063000bc0184002f0099000bc028c002f0977000bc180c002f0053000bc14e4002f00ed000bc13a4002f097f000bc013c002f0167000bc247c002f02a7000bc01d4002f0373000bc14cc002f03dd000bc273c002f02cf000bc0f3c002f0461000bc171c002f0289000bc0a4c002f04ab000bc0a34002f00170019c1ccc006703810019c12840c41002b800e800ae0042002b85fd800ae072a002b81c8800ae0006002b8582800ae071a002b81c5800ae0c86002b85c8800ae0002002b8585800ae0012002b84c4800ae1622002b8126800ae073e002b83a5800ae0c8a002b8581800ae071e002b81c9800ae0792002b828a800ae001e002b826c800ae1366002b861f800ae054a002b83be800ae0e7e002b833b800ae1076002b8498800ae074a002b81a5800ae0032002b816e800ae0cde002b8148800ae0746002b857e800ae0c7a002b81c4800ae09be002b8274800ae08d2002b85b5800ae0ae2002b814c800ae051a002b800b800ae021e002b855e800ae089e002b81d6800ae076a002b8196800ae0b2e085e800ec2e44003b0001000ec2c2c003b0003000ec0e7c003b0b03000ec0e3c003b0393000ec1cfc003b03c9000ec2fec003b0395000ec0e44003b0b05000ec0e34003b038b000ec19dc003b083b000ec24c4003b0309000ec190c003b066f000ec0024003b0989000ec2c44003b0ad1000ec1914003b0c3f000ec0a94003b000f000ec1df4003b0021000ec0064003b02dd000ec1e6c003b0781000ec0e94003b03a3000ec0ffc003b0055000ec1e84003b02d1000ec0b3409210009800c800261606000981c7800260726000985c88002600020009839f800260792000985fd80026072a000981c880026160a000981c68002607160009833b8002600060009841d80026126200098010800260a2a000980078002609b2000984d9800260292000981d080026187e000980e9800260cca000983bd80026054a000983be80026073e00098184800260c8600098337800260522000983c080026074a000981d1800261616000983ea800260c8200098023800260026000985af8002616d20009824f8002612d6000981da8002611260009834b8002607520009800e8002618da00098234800260012002b814a800ae0ba604e4800ec000c003b039f000ec0c24003b0b91000ec0004003b0b0b000ec2c0c003b038f000ec0e4c003b03c9000ec2fec003b0395000ec0e44003b0b05000ec0e34003b038b000ec19dc003b083b000ec2d7c003b03a1000ec30fc003b01d3000ec1994003b066f000ec1e6c003b0781000ec0e94003b03a3000ec0074005703ff0015c00cc005709170015c2204005703230015c061c005702a70015c027c005705390015c0f8c005702cf01b94003e073e000f85818003e071e000f81c98003e1722000f80008003e0e7e000f81e48003e17f6000f81ca8003e0722000f85828003e071a000f81c58003e0cee000f80018003e1076000f84988003e0612000f84158003e0042000f816c8003e0032000f83218003e0cde000f83c08003e0746000f85768003e1616000f861f8003e054a000f828a8003e0556000f80128003e159e000f85778003e1152000f82ce8003e0292000f8007800ae0c8a002b84c4800ae0e96002b8588800ae0b1a002b856a800ae13ea002b8447800ae075a002b828d800ae005600378030800de0146003783a7800de0de200378026800de00f2003780bf80e0a00570bfb0015c0e54005703910015c2c140057038d0015c0e2c005706450015c000c005700250015c2c0c0057038f0015c0e4c005703c90015c2e44005700010015c19dc0057083b0015c0a4400570afd0015c18f4005703890015c2c2c005704e10015c13a416d5000f80008003e1606000f81c78003e0726000f81e48003e0a2a000f85c88003e0042000f85fd8003e072a000f81c88003e160a000f81c68003e0716000f833b8003e0006000f841d8003e0e7e000f84988003e05b2000f84158003e187e000f81528003e0556000f85678003e15de000f84548003e0b3a000f83218003e004a000f800c8003e0cde000f83c08003e0746000f81cf8003e15fa000f831e8003e0712000f83ea8003e0c82000f80238003e001e002b80c0800ae02fe002b82bd800ae00ca002b804c800ae0146002b84b6800ae0706002b803c800ae0106002b8459822d2004300190010c0b7400430bfb0010c0e54004303910010c2c140043038d0010c0e2c004306430010c2c0c0043038f0010c0e4c004303c90010c2e44004300010010c19dc004300030010c20ec004303a50010c0e840043073f0010c2c2c00430c3f0010c1454004306b90010c0084005706c90015c24c4005705a30015c00ac006f0989001bc2c44006f0349001bc00dc007704d9001dc2fa419a1003785fd800de072a003781c8800de160a003781c6800de071600378015800de0c8a00378000800de172200378581800de071e003781c9800de0e7e003781e4800de0cee00378001800de107600378010800de12620037857d800de07420037835c800de187e0037800c800de05ba0037828a800de0d92003782d1800de0c86003781cf800de161e00378585800de006e003b826e800ee154e003b8556800ee0752003b8161800ee0212003b852980ed2006f0bfb001bc0e54006f0391001bc000c006f0b05001bc0e34006f038b001bc190c006f0b91001bc0004006f0b0b001bc00ac006f0989001bc2c44006f039f001bc1d2c006f0645001bc2bdc006f0019001bc2c0c006f038f001bc0e4c006f073f001bc0f24006f0677001bc20ec006f0021001bc24c4006f0afb001bc0414006f03a1001bc1ae4006f0c3f001bc0b74006f0515001bc1b24006f05a3001bc19bc006f03a3001bc2bf4006f063d001bc0e24006f02e3001bc00dc007709fb001dc0ed4007700d9001dc206400770751001dc2f9c007705c5001dc0dd400770063001dc028c00770041001dc26340bc5) (ReplayFast.packedGroup 4 0x1f03a50007c0084001f0b030007c0e3c001f03930007c2e44001f00010007c1cfc001f00090007c2bec001f00190007c0b54001f0b450007c09e4001f00ef0007c30fc001f02a50007c2fec001f03950007c0e44001f0b050007c1df4001f0aef0007c0b74001f038d0007c0e2c001f06430007c19bc001f00030007c0a44001f03a30007c1904001f00470007c003c002f0065000bc2554002f03ad000bc25bc002f026b000bc0ed4002f0401000bc0b040c9d000f85fd8003e072a000f81c88003e160a000f81c68003e0716000f83218003e1722000f80008003e0cee000f85858003e0012000f857d8003e1606000f81c78003e0726000f82f28003e0746000f80238003e074a000f80108003e04f2000f80018003e004a000f800c8003e05ba000f83378003e0792000f841d8003e0742000f81cf8003e11a6000f82c88003e076a000f816782562001303a50004c00840013034b0004c006400130bfb0004c0e54001303910004c2c140013038d0004c0e2c001306430004c19bc00130b030004c0e3c001303930004c0f2400130b910004c0004001306770004c000c0013083b0004c0a440013079b0004c1e04001303a30004c0e7c0013073f0004c2c2c00130c3f0004c0a94001305150004c0b14001309310004c0c240013000f0004c13640013077d0004c1994001309b30004c052400130009000bc1914002f0989000bc1d2c002f))
def a13 : List (Nat × Nat) := [(4,0x1c4070830013c030), (7,0xe2035018009e04e01e406002c), (16,0x1c407e030013c030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73f0007c0f24001f06770007c000c001f083b0007c1ae4001f029d0007c0e8c001f039f0007c2c2c001f02d50007c0c7c001f01930007c110c001f000f000bc0ed4002f00d9000bc3284002f02cf000bc2264002f0b7d000bc0b0c002f02bb000bc176c002f05dd026a4003e0012000f83ed8003e001e001780008005e17220017857d8005e17f6001781ca8005e0722001785828005e071a001781c58005e0c820017835b8005e0006001781488005e0746001785878005e16160017861f8005e1606001781c78005e0726001781e48005e04ba0017864a8005e112a0017844c8005e0d4a001781638005e059e001781438005e0336001785ee8005e0ff6001780d18005e010a0017836d80eb2001f00090007c000c001f02910007c2fec001f0b030007c0e3c001f028f0007c00a4001f0c9501da400261606000981c7800260726000981e48002617f6000981ca8002607220009858280026071a000981c580026172200098000800260cee000980018002610760009814880026187e000981d0800260682000981d280026073e0009839f800261616000983218002600320009816e800260042000980048003e15f6000f80078005e003a001783228005e13120017821d8005e154e001785888005e168e001785b88005e0752001783d28005e002e0027826c8009e0cca002780e98009e004a002785a28009e046e086e8012c0fb4004b03a10012c19d4004b02770012c0d6403e9001785fd8005e072a001781c88005e160a001781c68005e07160017800e8005e0c8a001780078005e0002001785c88005e00120017857d8005e0c86001785818005e071e001781c98005e07920017833b8005e00060017841d8005e161e001785858005e0a2a001785568005e002e0025808581672003b0021000ec0064003b02dd000ec30fc003b03a1000ec0d04003b03ed000ec0e94003b0001000ec2fec003b0395000ec0e44003b0b05000ec2e44003b0b03000ec0e3c003b0393000ec0f24003b0515000ec0074004b04d90012c1db4004b00250013c0ca4004f00270015c1b24005703650015c1a0c005704d70015c076c005707c5020a4009e004a002785fd8009e072a002781c88009e160a0027800e8009e09b2002780008009e1722002780048009e15f6002781d28009e0042002781a58009e00320027816e8009e071a002781c58009e0c86002783378009e0006002781d18009e0cee002785818009e071e002781c98009e0e7e0027861f8009e05aa0027802f8009e168a002786158009e01020027851983342004b03a10012c30fc004b0bfb0012c0e54004b03910012c2c14004b001d0012c1364004b01d30012c003c004b00010012c2e44004b00090012c2bec004b03a50012c0084004b034b0012c0e34004b038b0012c190c004b0b030012c0e3c004b03930012c0f24004b06770012c000c004b083b0012c1454004b06410012c0094004f06c90013c0d94004f0be50013c2844004f0a9d0013c0ed4004f002706364009617f6002581ca8009607220025858280096003a0025826c80096001e00258000800961722002580048009615f6002581d2800960042002581a58009600320025816e80096071a002581c5800960c8600258337800961606002581c7800960726002581e4800960cee00258001800961076002581d18009607420025839f8009605aa0025802f80096168a002586368009618560025851c8009601b203b4800ec003c003b0001000ec2e44003b0009000ec2bec003b0021000ec0064003b02dd000ec2fec003b0395000ec0e44003b0b05000ec0e34003b038b000ec190c003b066f000ec2c0c003b038f000ec0e4c003b03c9000ec19dc003b0003000ec20ec003b0291000ec0e84003b039f000ec1cfc003b0b0f000ec2c2c003b0c3f000ec0094003b0b87000ec2dec003b0b51000ec0eb4003b0017000ec2d14003b0657000ec2734003b0aa5000ec07b412b9001785fd8005e1606001781c78005e0726001781e48005e1722001780008005e161e001780078005e0006001781ca8005e0722001785828005e071a001781c58005e0c86001780128005e0cee0017841d8005e00120017857d8005e1616001785a88005e075a001781488005e16f6001781558005e0552001780108005e00320017816e8005e187e001781d08005e0682001781d28005e04f2001783b08005e0952001783af8005e06ba0017819e8005e06be03d48007c0004001f0b910007c0024001f0afb0007c0084001f0bfb0007c0e54001f03910007c2c14001f038d0007c0e2c001f06430007c2c0c001f038f0007c0e4c001f03c90007c19dc001f00030007c20ec001f0b0b0007c30fc001f02a50007c2bbc001f077d0007c0094001f000f000bc1914002f0989000bc2c44002f09f5000bc0eb4002f00dd000bc147c002f0043000bc018413a5000f861f8003e054a000f85fd8003e072a000f81c88003e160a000f83be8003e0002000f85c88003e15de000f80048003e15f6000f80108003e0032000f816e8003e1606000f81c78003e0726000f81e48003e071a000f81c58003e0cee000f80018003e1076000f81488003e074a000f81d08003e0a2a000f80078005e0d92001781b28005e151e001784358005e08b2001782088005e10e2001783ce8005e0d56050a8007c30fc001f00010007c2e44001f0aef0007c0cc4001f03a10007c0d04001f03ed0007c0e94001f00210007c0d2c001f03d30007c0a94001f0bfb0007c0e54001f03910007c2c14001f077d0007c0024001f0afb0007c0064001f02dd0007c0e34001f038b0007c190c001f0b030007c0e3c001f03930007c0f24001f06770007c000c001f083b0007c1cfc001f0b0b0007c0b8c001f02d50007c03bc001f0b450007c09e4001f000f000bc27d4002f093d000bc28bc002f03ad000bc1e64002f0775000bc0374002f03b5000bc1c2c002f0819000bc0dd4002f02c1000bc03e4002f00f1000bc1004002f03af000bc0ec4002f01e5000bc06ec1039) (ReplayFast.packedGroup 4 0xf85fd8003e072a000f81c88003e160a000f81c68003e0716000f83208003e0d6e000f81558003e1606000f81c78003e0726000f85c88003e0002000f839f8003e0792000f833b8003e0006000f841d8003e0d72000f857b8003e0012000f83298003e0522000f861f8003e0742000f81a08003e0f02000f81f68003e0746000f85878003e1616000f828a8003e0fb6000f80d48003e15f6000f80078006609ba001982a08006614f20019800980066002e001983648006604de001984058006603ea001981d480066153200198151800660a1a0019828781d1a002f0003000bc004c002f0b03000bc0e3c002f0393000bc0f24002f0bfb000bc0e54002f0391000bc2c14002f038d000bc0e2c002f0b91000bc0004002f0677000bc20ec002f0b0f000bc25cc002f0a6f04e14003e0556000f85818003e071e000f81c98003e1722000f80008003e0e7e000f81e48003e17f6000f81ca8003e0722000f85828003e071a000f81c58003e0cee000f80018003e1076000f835c8003e0012000f861f8003e0742000f81a08003e07da000f81d28003e0a2a000f81a38003e001e001783648005e17c2001783b98005e06ce001781308005e147a079e8007c2fec001f03950007c0e44001f0b050007c0e34001f038b0007c1904001f00010007c2e44001f0af70007c0024001f07db0007c2bec001f00ff0007c2c0c001f038f0007c0e4c001f))
def a14 : List (Nat × Nat) := [(4,0xe2030013c030), (7,0x7101f80c004e026406002f), (11,0x1c40be03000fa07903080c005a01d), (18,0xe204001fe0fd06b82f81700a6)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27800e8009e1722002783e38009e0886002780008009e15f60027814e8009e17f6002781ca8009e0722002785828009e071a002781c58009e13ee002781d28009e036e002781a48009e1606002781c78009e07260027839f8009e07920027833b8009e10760027835c8009e0ca6002781d08009e0682002781f68009e073e002785858009e112a0027851a8009e16fa0027866e8009e19c6002781678009e0d4a002781d48009e0de6002780428196a003b0b91000ec1f1c003b0443000ec0e94003b01b7000ec0d24003b0b03000ec0e3c003b0393000ec0004003b073f000ec0f24003b0bfb000ec0e54003b0391000ec2c14003b038d000ec0e2c003b0677000ec20ec003b06b9000ec30fc003b03a1000ec0d04003b03ed000ec0a3c003b0029000ec0ed4003b0cdd000ec28d41129000f85818003e071e000f81c98003e1722000f80008003e0e7e000f81e48003e17f6000f81ca8003e0722000f85828003e071a000f81c58003e0cee000f80018003e1076000f835c8003e0012000f81488003e1616000f861f8003e0a2a000f83208003e001e001d832280076003a002783648009e1262002782228009e0046002785658009e004e0aee8011c0a4400470b910011c000400470b0b0011c2fec00470b030011c0e3c0047028f0011c00a40047001f0011c008c005703b50015c0f641925002780008009e17220027857d8009e05e6002781cf8009e060e002780048009e0006002781488009e17f6002781ca8009e0722002785828009e071a002781c58009e15fa0027831e8009e0712002785858009e187e002785818009e071e002783ff8009e075200278013800ae076a002b864f800ae01b2002b814382a2a004f0b030013c2fec004f03950013c0e7c004f03070013c0004004f0b910013c2bec004f00030013c0bcc004f07ff0013c0ea4004f00090013c0e3c004f03930013c0f24004f03910013c2c14004f038d0013c0e2c004f06770013c20ec004f0afd0013c18f4004f03890013c2c2c004f07930013c3244004f02870013c258413c5001d85fd80076072a001d81c880076160a001d81c6800760716001d832080076001e001d83228007605e6001d81cf80076060e001d8155800760002001d85c88007615ee001d858180076071e001d81c9800760792001d833b800760006001d841d800760f36001d83c0800760746001d858580076187e001d818f80076003a0027826e8009e0a82002780098009e1592053c800ec2c0c003b038f000ec0e4c003b0b91000ec0004003b073f000ec0f24003b0bfb000ec0e54003b0391000ec2c14003b038d000ec0e2c003b0677000ec000c003b083b000ec1ae4003b0009000ec1904003b000f000ec1914003b0af7000ec30c4003b0afb000ec096c003b02f3000ec1adc003b029d000ec0e94003b03a3000ec0e7c003b0b0b000ec30fc003b0331000ec0d1c003b001d0013c0084004f02dd0013c009c005703b50015c00ac00670b7d0019c0b3c00670c9b0019c2d94006705330019c13cc00670b670019c299c006704850019c021c0929002b81cf800ae17f6002b81ca800ae0722002b8582800ae071a002b81c5800ae0c8a002b8183800ae0c82002b8581800ae071e002b81c9800ae0792002b85c8800ae0002002b833b800ae0006002b841d800ae187e002b81d0800ae0682002b81f6800ae0746002b8585800ae05c6002b831c800ae00560033802c800ce00860033828b800ce0da200338446800ce007a04d28015c2c0c0057038f0015c0e4c005703c90015c2fec005703950015c0e4400570b050015c0e340057038b0015c2e44005700010015c19dc005700030015c20ec00570b0b0015c14740057055f0015c0eb4005703a90015c08cc0057024502244009e0006002780048009e17f6002781ca8009e0722002785828009e071a002781c58009e0c82002780078009e0c8a002780108009e05ba002785818009e071e002781c98009e1722002780008009e0e7e002781e48009e0cee0027841d8009e0d720027857b8009e18620027857d8009e003a002781d28009e068e0027861f8009e06620027812d8009e063e0027816a8009e05e60027814e8009e0742002781a08009e07da002785858009e1852002781638009e004e002b800c800ae16fa002b8167800ae0056003381d6800ce13fa003381d4800ce1212003384cd800ce132a00338043800ce0de606a48015c0bcc0057039f0015c0c1c005706b70015c2c0c0057038f0015c0e4c005703c90015c2fec005703950015c0e4400570b050015c0e340057038b0015c2e44005700010015c19dc005700030015c20ec0057079b0015c1e04005703a30015c2c3c00570b0b0015c0054005706d30015c0164005700890015c0eec005704610015c0b9c0ff5002785818009e071e002781c98009e0792002785fd8009e072a002781c88009e160a002781c68009e0716002785c88009e00020027833b8009e00060027841d8009e0572002781168009e0bbe03ac8010c000400430b910010c2c0c0043038f0010c0e4c004303c90010c2fec004303950010c0e4400430b050010c0e340043038b0010c19dc0043083b0010c2bdc00430c310010c2bec0043031f0010c0bcc0043039f0010c0c1c0043073f0010c1ae4004307810010c0e8c004303a10010c2c2c004305790010c304c004304e90010c14cc004300490010c1b44004309dd0010c016c00430153038840076074a001d81a380076187e001d8198800760012001d812d80076073e001d8183800760ca6001d858180076071e001d81c9800760792001d85fd80076072a001d81c880076160a001d81c6800760716001d85c8800760002001d833b800760006001d841d800760742001d81a08007607da001d858580076051e001d801480076003e001d8011800760a1e001d81da800760a66001d81ec800761916001d8609800760a92001d816e800760572001d84ca800761852001d800c80076003607ec800cc18e400330897000cc0d540891) (ReplayFast.packedGroup 3 0xb91000ec0024003b000f000ec1f1c003b0afb000ec0a74003b0bfb000ec0e54003b0391000ec2c14003b038d000ec0e2c003b09f7000ec1adc003b0b03000ec0e3c003b0393000ec1cfc003b03c9000ec19dc003b0003000ec20ec003b06b9000ec2bdc003b03a3000ec2c3c003b0b0b000ec30fc003b02d5000ec0c7c003b0193000ec110c003b002b000ec00cc003b03b5000ec2254003b0027000ec0cd4003b04dd000ec0074006f0a79001bc2b14006f09c3001bc05640bfd003385c8800ce00020033833b800ce1606003381c7800ce07260033806c817ca005700010015c2e4400570b030015c0e3c005703930015c056c0057017b05164009e0006002780048009e001e0027861f8009e0662))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb03001bc0e3c006f0393001bc0f24006f0677001bc000c006f083b001bc30fc006f0113001bc0444006f011b001bc196c006f0a3b001bc336c07510027861f8009e0662002783ee8009e0f8e002781d28009e0692002783298009e0742002781a08009e07da002781cf8009e1722002784fd8009e06ce0027851a8009e19c60a50800ec0004003b) (ReplayFast.packedGroup 1 0x1bc0e7c006f0009001bc0a74006f0bfb001bc0e54006f0391001bc2c14006f038d001bc0e2c006f09f7001bc0c1c006f0001001bc2e44006f07c7001bc2bec006f))))
def a15 : List (Nat × Nat) := [(7,0x3880fc060027006002f), (12,0x4001ca0e106f03541a00bc05c02c815a0a4), (14,0x3880fc06001e406002f), (16,0x3880fc06002b413e08003c8074032011), (17,0x1c407f838018009f04e00bc02200f), (19,0x1c407f83f01f20cf06002b413e09d), (21,0x38816107e03e0180061), (25,0x16006002000fa0610278080032011), (27,0x1c40b083fc1f20c0056827406000e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3781e4800de071a003781c5800de172200378000800de0cee0037841d800de05aa0037839f800de0012003783ed800de0c8a00378589800de073e003781d1800de0a2a00378007800de00ae003782ce800de01520037860a800de15de003781da800de04b2003780a2800de061200378320800de074a003781a5800de074200378585800de051e0037800f800de0a1e00378299800de07b20037836e800de17b20037812f800de00660037800b800de0a920037802c800de008600378455800de09d205d48019c2e44006700010019c2c3c00670b030019c0e3c006703930019c0f24006702c70019c0da4006702690019c155c006707950019c0b5c0919001785818005e071e001785fd8005e076a0017812c8005e073e001781d18005e0002001781c98005e07920017828a8005e17220017802b8005e0b3a001780548005e074a001781a58005e0ca6001781f68005e187e001781ca8005e17b6001781d68005e01b6001781d48005e19c2001785ea8005e044a001781148005e059e001781b08005e10b2001782468005e05ae01fa8007c0024001f029d0007c2c0c001f038f0007c0e4c001f03c90007c2fec001f03950007c0e44001f0b050007c0e34001f038b0007c2e44001f00010007c19dc001f00030007c20ec001f03a50007c1cfc001f0c3f0007c1454001f06b90007c003c002f04d9000bc1dec002f0c8f000bc0ed4002f00170019c0d24006707c70019c27dc00670afb0019c009c006706c90019c203417d9002780008009e17220027857b8009e1606002781c78009e0726002781e48009e17f6002781ca8009e0722002785828009e071a002781c58009e0cee0027841d8009e05aa002780c98009e00560032800bc2c0c002f038f000bc2fec002f0c3f000bc0024002f0393000bc2e44002f0001000bc1cfc002f03c9000bc0e54002f0391000bc2c14002f038d000bc0e2c002f0677000bc000c002f083b000bc1ae4002f000f000bc1364002f0c8f000bc0ed4002f02a5000bc1df4002f03a3000bc0e84002f039f000bc2c2c002f0515000bc1904002f00170013c1b24004f09310013c09bc004f0afb0013c1b2c004f00d90013c0a54004f01a90013c1914004f03070013c178410910017861f8005e054a001785fd8005e072a001781c88005e160a001780078005e0efa001780018005e071a001781c58005e0c82001780098005e1606001781c78005e0012001781c98005e1722001780008005e0e7e001781e48005e0cee0017841d8005e0d720017826c8005e191e001781da8005e15ee0017816a8005e004e0017857d8005e01fe0017806c8005e03260017800b800de00560037824b800de02e208248013c0004004f0b910013c2bdc004f031f0013c0e7c004f03090013c30fc004f02a50013c2fec004f03950013c0e44004f0b050013c003c004f077d0013c000c004f038d0013c0e2c004f06410013c004c004f0b030013c0e3c004f00090013c0e4c004f073f0013c0f24004f06770013c20ec004f06b90013c1364004f0c8f0013c0ed4004f03a10013c074c004f06530013c0e94004f09650013c096c004f0027001bc0b74006f0035001bc0d6c006f0335001bc00dc007700d7001dc0ea400770981001dc0a2c0077019d001dc06640077084b001dc18ec007706a7001dc0a5408a1003785c8800de000200378585800de000600378581800de071e003785fd800de187e00378004800de07260037839f800de0792003781ca800de072200378582800de071a003781c5800de0cee0037841d800de0d7200378007800de09b200378647800de076a00378320800de054a003783be800de0c8a0037800e800de074600378576800de0bc20b60801ac0e94006b03a1001ac1efc1321002785fd8009e072a002781c88009e160a002781c68009e0716002781d08009e0012002780078009e09b2002784b28009e0c8a002780008009e1722002785898009e15ee0027818f8009e073e002781848009e05aa0027861f8009e054a002783be8009e0006002780098009e1606002781c78009e0726002781e48009e0cee0027841d8009e0f36002783c08009e0746002782bc8009e0c62002782748009e09aa0027833c8009e0b72002782d48009e0ad6002780928009e14de0027858a8123a003b0035064c4003e1606000f81c78003e0726000f85c88003e0002000f839f8003e0792000f85fd8003e072a000f81c88003e160a000f81c68003e0716000f833b8003e0006000f841d8003e0d72000f80048003e053a000f81d18003e1616000f861f8003e0a2a000f81558003e0d6e000f8007800760f8e001d84fb8007615f6001d800e8009e0d9200278013800de09ba003782a0800de006e003b81da800ee01b2003b8014800ee157e003b855d800ee001a0746801bc2fec006f0395001bc0e44006f0b05001bc0e8c006f02ab001bc1504006f038d001bc1374006f0001001bc2e44006f0009001bc1f1c006f0afb001bc194c006f0b03001bc0e3c006f0393001bc0f24006f038b001bc19dc006f0003001bc20ec006f0b0f001bc2c2c006f0c3f001bc0974006f0037001dc2d44007703ad001dc293c00770a55001dc337c172d003781cf800de00120037814e800de17f6003781ca800de072200378582800de071a003781c5800de13ee00378183800de1606003781c7800de0726003781e4800de172200378000800de0cee00378001800de1076003783c0800de161600378287800de12760037803e81312004f0b910013c0004004f0b030013c0e3c004f03930013c0f24004f05150013c0074004f06c90013c0e7c004f00090013c0a74004f0bfb0013c0e54004f03910013c2c14004f038d0013c0e2c004f000f0013c27dc004f03070013c1f1c004f0afb0013c1cfc004f06770013c000c004f083b0013c1ae4004f0af70013c0e84004f0c3f0013c009c006f03b5001bc00a4006f0037001dc00cc007702dd001dc168c00770cdb001dc0ea4007700e9001dc1ffc0077067f001dc0bdc09e9) (ReplayFast.packedGroup 3 0xb03001ec0e3c007b03b5001ec0964007b039f001ec0e8c007b0393001ec0f24007b0515001ec003c007b0057001ec1674007b00a9001ec1f6c007b0645001ec30fc007b0ce1001ec1b1c007b087b001ec1064007b087f001ec005c007b03d9001ec0124007b06d1001ec01e4007b04bb001ec0224007b0465001ec0ad4007b02cf01134005e0572001785818005e071e001785fd8005e076a0017812c8005e0fb6001781ca8005e0722001785828005e071a001781c58005e0c82001781c98005e0792001785c88005e00020017833b8005e1076001785858005e17b20016801dc03b400770511001dc010c0981003785fd800de072a003781c8800de160a00378001800de1606003781c7800de0726))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4180548010617f6004181ca8010607220041858280106071a004181c5801060fb600418322801060cee004180018010610760041857680106030e004180c180106031a0041836881d3a007b02b9001ec2fec007b0395001ec0e44007b0b05001ec0e34007b038b001ec1904007b0003001ec2e44007b0001001ec2c2c007b0a67001ec0024007b) (ReplayFast.packedGroup 1 0x106073e004181d18010600020041858180106071e004181c98010607920041828a801061722004180078010600120041802b801060b3a))))
def a16 : List (Nat × Nat) := [(7,0xe203f0180030), (11,0xe203f41c80e106002b413e09c04702101000760288138070011), (14,0xaa81c402780c005a02000e806402200f), (19,0xe203f0180079030813c032011), (25,0xbf03f41ca0e106002f015a08003f81d807c02f), (26,0x38810007f83901bc0af), (27,0xe204041c20c004e02000f204e01800bc05800f), (29,0xf204901c00c004001900a004401c00c), (30,0x1c407203841b80c906002b413808003b014409c03801800bc01c006), (32,0x1c40bf8384180030017807401c00c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3000fc30fc003f02a5000fc0014003f077d000fc004c003f04d9000fc1dec003f039f000fc0004003f0b03000fc0e3c003f0393000fc0f24003f0515000fc2e44003f000f000fc0024003f0057000fc1674003f0145000fc1f6c003f0645000fc2c4c003f0309000fc0b54003f03a5000fc0d2c003f0677000fc20ec003f0291000fc0e84003f0341000fc1e04003f03ed000fc0e8c003f03b5000fc0964003f001f001bc0ea4006f0007001bc03b4006f0511001bc005c006f005b001bc010c006f053b001bc0b74006f092b001bc261c006f0855001bc0a84006f0299001bc0ae4006f0971001bc1124006f063902124007e034e001f81d08007e03a6001f83bd8007e0fb6001f81d28007e0696001f83298007e141e001f81178007e0b3e001f81b48007e04c6001f84bc8007e127e001f80ce8007e0d42001f82528007e0806001f80de8007e03c2001f81068007e1086001f81f18007e0472001f811180fe2002f0013000bc0e7c002f0309000bc03b4002f0511000bc0544002f053b000bc0c140985000581cf80016074600058000800161606000581c7800160726000581e4800160a2a000585c880016001e000580048001600ae000582ce800160152000585fd80016072a000581c880016160a000581c6800160716000583ed800160c8a000585898001605aa00058320800160cee000580018001610760005839f8001616160005861f80016054a0005815580016000a001780998005e16c60017864d8005e16ca0017860a8005e0a6600178533813ca000b02ab0002c2fec000b03950002c0e44000b0b050002c0e34000b038b0002c0024000b07db0002c1914000b06410002c2c0c000b038f0002c0e4c000b03c90002c2e44000b00010002c19dc000b00030002c20ec000b0b0b0002c30fc000b03b50002c0964000b0005000bc0aa4002f0acb000bc0a3c002f0c8d02874001600120005858180016071e000585fd80016076a0005812c80016073e000581d1800160002000581c98001607920005828a800161722000580078001600ae000582ce800160152000581ca8001607220005858280016071a000581c5800160fb600058322800161626000581848001605aa0005832080016074a000581a5800160cee000580018001610760005861f800160742000581a08001607da0005839f8001616160005857780016182a000581988001614ce000580028005e05ba0017800b8007e0076001f81d48007e045e001f800f800de06d200378134800de003200378304800de07960037810781292003f022f000fc27f4003f0259000fc194c003f03a5000fc0e84003f0ce1000fc1b1c003f087b000fc105c003f0449000fc21fc003f07ab000fc091c003f01af000fc0844003f07d3000fc1144003f0229000fc06f410a5001780028005e05ba0017861f8005e0002001785c88005e15de001781988005e17f6001781ca8005e0722001785828005e0006001785818005e071e001781c98005e0792001781c68005e07160017833b8005e10760017816a8005e0e7e001780048005e0fb6001783228005e1626001781cf8005e07460017828a8005e001e0017802b8005e0b3a001780548005e182a001781da8005e04b2001783208005e074a001781a58005e0742001781a08005e07da001785858005e051e0017800f8005e0a1e001782998005e07b2001780198005e0a920017815c8005e002e003781b4800de0032003782528182200670b910019c000400670b0b0019c14cc00670b030019c0e3c006703930019c0f2400670bfb0019c0e54006703910019c2c140067038d0019c0e2c006706770019c20ec0067039f0019c0164006700430019c22ac006704e902ea4005e17f6001785818005e071e001781da8005e17b6001781d68005e187e001781988005e04b2001781d28005e0696001783298005e0522001781f68005e072a0017815c8005e01b6001781d48005e19c2001785ea8005e0d8e001781128005e04520017843d8005e10ae001781b08005e10b2001782248005e080e00178140807ea000b0bfb0002c0e54000b03910002c2c14000b038d0002c0e2c000b06410002c000c000b0b910002c0004000b0b0b0002c2c0c000b038f0002c0e4c000b03c90002c19dc000b083b0002c0b54000b073f0002c0024000b07db0002c1914000b0b130002c0e7c000b03a30002c1454000b000f0002c015c000b059d0002c02a4000b0c150002c299c000b0aef0002c0ed4000b02590002c0514000b03090002c0e94000b034b0002c0e84000b0c3f0002c0014002f00170019c00ec006700410019c0ea400670033001bc08bc006f0ce1001bc1b1c006f087b001bc105c006f0449001bc21fc006f092b001bc091c006f0089001bc1f4c006f02cf04f04005e17f6001781ca8005e0722001785828005e0006001785818005e071e001781c98005e0792001781c68005e0716001785c88005e00020017833b8005e10760017816a8005e0e7e001780048005e0fb6001783228005e1626001781cf8005e07460017828a8005e001e0017802b8005e0b3a001780548005e182a001785778005e076a0017812c8005e028a001781848005e0c82001781d28005e0696001785858005e051e0017800f8005e0a1e001782998005e07b2001785ec8005e00660017800b800de0a920037802c800de008600378455800de09d205d48002c2fec000b03950002c0e44000b0b050002c0e34000b038b0002c1904000b00030002c2e44000b00010002c2c2c000b0b030002c0e3c000b03930002c0f24000b06770002c20ec000b02d50002c1cfc000b00090002c1f6c000b06450002c2c4c000b039f0002c0e8c000b05150002c003c000b00570002c1674000b00a90002c3054000b0a670002c2bbc000b01450002c0c24000b03a50002c0d2c000b07810002c2bf4000b063d0002c0e24000b02530002c00dc000b003b0002c0ea4000b00410002c00cc000b003d0002c1614000b0a8b0002c012c000b00050026c13a40d19) (ReplayFast.packedGroup 3 0x37001ec0ccc007b019d001ec082c007b0981001ec078c007b0267001ec0f8c007b0361021a400de003e003785fd800de072a003781c8800de160a003781c6800de071600378320800de00060037861f800de054a00378002800de0efa00378009800de07420037826c800de03a6003781cf800de074600378000800de1606003781c7800de0726003781e4800de0a2a003785c8800de001e00378004800de00ae003782ce800de0152003780a2800de0fb600378322800de06120037833b800de1076003781d2800de1616003785ec800de150a0037837d800de0d0200378274800de014200378537800de0dd6048e800fc2fec003f0395000fc0e44003f0b05000fc0e34003f038b000fc1904003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x393001bc0f24006f0391001bc2c14006f038d001bc0e2c006f0b91001bc0004006f0677001bc20ec006f039f001bc0c24006f0009001bc2c4c006f07db001bc1914006f0641001bc30fc006f02a5001bc0014006f077d001bc004c006f0b0b001bc0074006f003b001bc0ea4006f03a1001bc1364006f01d3001bc003c006f0653001bc0e94006f) (ReplayFast.packedGroup 1 0x1bc2fec006f0b03001bc0e3c006f0003001bc007c006f00d5001bc0eb4006f02b9001bc0e54006f))))
def a17 : List (Nat × Nat) := [(2,0x7101c20c004e01e406002f), (11,0xe202000f207602480c005a02000e8064028011), (15,0x7101c20c004e01e409c030), (25,0x1c408883000f201d00c8044014005), (27,0xe203901c20de06e030013808e04001e40a2030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x677001bc20ec006f03a3001bc0e7c006f0aeb001bc1ecc006f0c3f001bc1454006f0023001bc1914006f0037001ec0b1c007b0369001ec24fc007b0293001ec002c007b059d001ec29c4007b0107001ec0514007b00a9001ec192c007b0573001ec13c410b9000b861f8002e074a000b80078002e0696000b81b48002e127e000b81498002e07da000b82da8002e16fe000b80048002e0ca6000b85818002e071e000b81c98002e0792000b85fd8002e072a000b81c88002e160a000b81c68002e0716000b85c88002e0002000b833b8002e0006000b841d8002e0f02000b81d18002e0742000b85858002e04f2000b83d78002e193a000b847c8002e03ee000b82908002e051e000b832c8002e178a000b81d58002e0016003d802481612006f0bfb001bc0e54006f0391001bc2c14006f038d001bc0e2c006f0b03001bc0e3c006f0393001bc0f24006f0b91001bc0004006f0677001bc000c006f083b001bc1904006f0005001bc2bec006f001d001bc0ed4006f00d9001bc008c006f0645001bc0b54006f001f05434008e1722002380008008e0cee002385818008e071e002381c98008e05e6002385ce8008e09ea0a88800fc000c003f0001000fc2e44003f0005000fc2bec003f0b03000fc0e3c003f0bfb000fc0074003f03b5000fc0364003f02d5000fc0e54003f0391000fc2c14003f038d000fc0e2c003f0641000fc0e94003f000f000fc0d2c003f0009000fc0e4c003f03c9000fc19dc003f083b000fc2c3c003f0b0b000fc3034003f04d9000fc008c003f001f001bc1374006f0013001bc117c006f007b001bc02141381001f85fd8007e072a001f81c88007e160a001f81d28007e001e001f81a58007e0012001f86068007e09b2001f80018007e0002001f85c88007e15f6001f806c8007e0ca6001f85818007e071e001f81c98007e0792001f81c68007e0716001f833b8007e1076001f861f8007e0742001f81a08007e07da001f85858007e0662001f86508007e07a6001f81678007e0f5e001f850a8007e04ee001f813a8007e0f4a001f83d18007e03be06c6800ec0004003b0b91000ec0014003b0afb000ec0b54003b03a5000ec003c003b034b000ec0024003b0653000ec000c003b0291000ec30fc003b03a1000ec0d04003b039f000ec2c0c003b038f000ec0e4c003b073f000ec0074003f0445000fc007c006f02dd001bc2d14006f06a3001bc09e4006f025d001bc323c006f0895001bc1e4c006f093f001bc115c006f040b001bc0cd4006f0325001bc09a4006f01ef04574007e0002001f85c88007e000a001f857d8007e17f6001f81ca8007e0722001f85828007e071a001f81c58007e003a001f83228007e01d6001f83208007e05e6001f81cf8007e0612001f80078007e0012001f85818007e071e001f81c98007e0792001f833b8007e0006001f841d8007e0522001f83c08007e187e001f82ba8007e075a001f800f800de0b3e003781d4800de1532003783ff800de151a00378147800de192a0ae4800fc2fec003f0b03000fc0e3c003f0395000fc0e44003f0b05000fc0e34003f038b000fc1904003f001d000fc1914003f02f3000fc0004003f0b91000fc0014003f0afb000fc1e04003f00eb000fc000c003f0575000fc0eb4003f02d5000fc003c003f0009000fc0e4c003f03c9000fc19dc003f083b000fc0a44003f0b0b000fc30fc003f0a87000fc323c003f0c95000fc2f7c003f04d9000fc0a3c003f0acb026e400760002001d85c880076000a001d857d8007605aa001d8007800760012001d858180076071e001d81c9800760e7e001d861f80076003e001d800e800de05ba0037844a82d12003f03a5000fc0d2c003f03ed000fc0cd4003f0369000fc16d4192d001d816a80076000a001d800e8007e001e001f80048007e0ca6001f80018007e0522001f861f8007e0742001f81a08007e074a001f81cf8007e1722001f85438007e0f5a001f85058007e04ba001f864a8007e142a001f83528007e03de001f81998007e033608ae800ec0004003b0b91000ec2bec003b000f000ec0024003b0b03000ec0e3c003b0393000ec1cfc003b0c3f000ec0cc4003b0c97000ec2d54003b0369000ec1e64003b0b45054340016073e000581848001617f6000581ca8001607220005858280016071a000581c5800160c82000580078001600120005858180016071e000581c9800160792000585c88001600020005833b8001600060005841d80016074a000581d08001616160005861f80016054a00058589800160fb60005802b800160c8a000580028007609b2001d83be800760026001d800f800760942001d800e800de0076003781d4800de00660037815c800de01aa003781d6800de0492003782cf800de007a0037801b8010605ba004182248010610f20041843d8010604ce0041836380106099e004183d18010603c20041819e801060d4204ae801ec0924007b03a1001ec074c007b03a5001ec0d2c007b07b9001ec0954007b036b001ec2f5c007b0239001ec246c007b0cd7001ec154c007b027f001ec0cec007b0981001ec1b5c0d41003385c8800ce000200338585800ce000600338581800ce071e003381c9800ce0792003385fd800ce072a003381c8800ce160a003381c6800ce07160033833b800ce10760033800e800ce0026003381cf800ce0612003381d1800ce152e00338550800ce0dee0032801bc2c0c006f0bfb001bc0e54006f0003001bc0e3c006f0393001bc0f24006f0391001bc2c14006f038d001bc0e2c006f0b91001bc0004006f0677001bc20ec006f039f001bc0c24006f0009001bc2c4c006f07db001bc1914006f0641001bc30fc006f02a5001bc0014006f077d001bc004c006f0b0b001bc007c006f001d001bc00ec006f03a9001bc0e84006f04d9001bc074c006f076d001bc003c006f0653001bc0fb4006f03a5001bc0ae4006f0037001ec1a9c007b01e7001ec0ccc007b019d001ec1b1c007b0981001ec21ec007b0a0d001ec070409c5) (ReplayFast.packedGroup 4 0x1700010005c2c0c0017038f0005c0e4c001703c90005c145400170b910005c003c001700050005c1b24001707eb0005c16740017073f0005c2fec001703950005c0e4400170b050005c0e340017038b0005c19dc001700030005c20ec001709310005c2bec001703650005c1904001703a50005c0d2c001700090005c194c001702910005c0e8400170b0b0005c30fc00170ab10005c0cd4001702610005c24fc0017000b000ec2a7c003b07d9000ec2f94003b0921000ec06c4003b043305cd4002e0522000b861f8002e1722000b84428002e0b3e0a988002c2fec000b03950002c0e44000b0b050002c0e34000b038b0002c1904000b00030002c2c0c000b038f0002c0e4c000b0b910002c0004000b073f0002c0b54000b00050005c2bec0017001d0005c0ed4001700d90005c00dc001700ef0005c2d14001700330005c19140017000b000f400ce073e00338184800ce1606003381c7800ce0726003381e4800ce17f6003381ca800ce072200338582800ce071a003381c5800ce172200338000800ce0cee00338001800ce1076003381d1800ce16160033861f800ce054a00338179800ce0bc200338019800f60d1a003d801481df2006f0003001bc0004006f0b91001bc0014006f0afb001bc2c0c006f038f001bc2fec006f001d001bc0ed4006f00d9001bc0e54006f0391001bc2c14006f038d001bc0e2c006f0641001bc0e94006f000f001bc0d2c006f0393001bc0f24006f))
def a18 : List (Nat × Nat) := [(2,0x1c406002700f2030), (5,0x1c40600270100030), (17,0x3880c004001e40c2050027808003a019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb910004c074400130c750004c23ac001304dd0004c136400130c030004c2ba4001300070004c136c001309cb0004c07f400130b25030f4001e0006000785818001e1602000785c88001e17f6000781ca8001e0722000785828001e09b2000784648001e071e000781c98001e0c1a000780008001e0cee000781c68001e0716000783218001e0c52000785858001e0c2e000783fb8001e15d6000785878001e1672000784658001e011607228002c000c000b0b090002c2fec000b0b030002c1854000b065f0002c17f4000b02e10002c203c000b0b910002c0004000b0b0b0002c185c000b0b010002c0e54000b03910002c2c14000b038d0002c0e2c000b06430002c1fdc000b06410002c30fc000b029f0002c227c000b00510002c019c000b0b0d0002c31d4000b069b0002c22fc000b08eb0002c1374000b028d0002c1364000b08c90002c0014000f0ae90003c02ac000f071d0003c0c040bb1000585848001617f600058581800160cbe000583d6800160c2a000581ca8001607220005858280016071a000581c5800160c820005803380016161a0005834d800160bfa000583d88001605c20005840780016187e0005814f8001618ea0005845f80016175a00058115800160562000581c78001607260005830680016172200058000800160cee00058580800160c520005816a80016072e000581f58001618860005830f800160442000586418001609d60005857380016057a0005829f800160b820005801f80016028e04bc8001c000400070c3f0001c2e4400070b030001c0e3c000703930001c0f24000705150001c0e84000703a50001c0fb4000703410001c0024000706530001c003c0007034b0001c0014000701b70001c001c000706c90001c0d94000700030006c0b74001b086b0006c135c001b000b0006c1e74001b07a30006c10c4001b03350006c28d4001b027103d24002e074a000b813d8002e10ee04568001c000400070b030001c0e3c000703930001c0f24000705150001c2e440007000f0001c001c000706c90001c1fac0007059d0001c2fec000703950001c0e4400070b050001c0e3400070c3f0001c0024000700050001c0e940007034b0001c1dfc000704dd0001c0d94000707c70001c2bec0007029d0001c0e2c000709f70001c1f74000706770001c000c0017083b0005c0a44001703a10005c0d04001703ed0005c2c2c00170aaf0005c2aa4001703350005c28d400170b990005c295c001703ad0005c2aac0769000780008001e1722000780048001e000a000783e38001e15f6000781d28001e036e000780078001e0696000783298001e053a000781f68001e1606000781c78001e07260007839f8001e17f6000781ca8001e0722000785828001e071a000781c58001e05aa000780038002e05ba000b85a28002e04f2000b80fd8002e1036000b85be8002e0f5e000b81b18002e0ef2000b833a8002e06d2000b841b81e8a000f02d50003c0004000f0b910003c0024000f00050003c1f1c000f0afb0003c0a74000f0bfb0003c0e54000f03910003c2c14000f038d0003c0e2c000f09f70003c0e94000f000f0003c0d2c000f0b030003c0e3c000f03930003c0f24000f06770003c000c000f083b0003c30fc000f03a10003c0d04000f03ed0003c2c2c000f05150003c001c001703350005c0da400170a350005c297400170a2b0005c0ed40017000b0006c1674001b04410006c2aac001b059701d64002e1606000b81c78002e17f6000b80028002e187e000b81d08002e0682000b81f68002e000e000b819a8002e074a000b80078002e0696000b851a8002e0012000b81b48002e14ba000b85158002e076a000b80008002e1722000b83e38002e15f6000b814e8002e072a000b81c88002e160a000b81c68002e0716000b84fb8002e0726000b81e48002e0cee000b80018002e1076000b85858002e107a000b85178002e075a000b826e8002e0a3a000b80218002e00f6000b80a78277a000f02d50003c0024000f03a50003c0014000f01b70003c1f1c000f000f0003c0d2c000f06530003c0fb4000f0c3f0003c2fec000f03950003c0e44000f0b050003c2e44000f0b030003c0e3c000f0a870003c09e4000f0a430003c07ec000f03b50003c0a9c000f00070005c002c001b04d90006c286c001b04a706244002e0006000b80008002e1722000b80048002e000a000b83e38002e15f6000b806c8002e053a000b85fd8002e072a000b81c88002e160a000b81c68002e0716000b84fb8002e1606000b81c78002e0726000b81e48002e0cee000b841d8002e1616000b861f8002e0d6e000b80148002e1576000b855f8002e001a07468003c000c000f00010003c2e44000f00090003c0014000f07c70003c2bec000f0b030003c0e3c000f0bfb0003c0b54000f000f0003c2a1c000f0a430003c0ed4000f00d90003c0e94000f034b0003c0fb4000f01b70003c194c000f02790003c07ec000f029d0003c0e54000f03910003c2c14000f038d0003c0e2c000f09f70003c03ac000f03930003c0f24000f06770003c20ec000f03a10003c0e7c000f0b0b0003c30fc000f02a50003c2bbc000f077d0003c27d4000f0ce10003c00a4000f03ad0003c0ea4000f051f0003c001c001700430005c053c0bd5000581d280016001e000581a580016001200058329800161606000581c7800160726000581e48001617f6000581ca8001607220005858280016071a000581c580016172200058000800160cee000580018001610760005861f800160742000581a08001607da000581cf800160e7e0005828a80016000a000b83648002e1262000b81b28002e0016001f816e8007e10d6001f800e8007e0f46001f83ce8007e066a001f849f8007e0862001f820a8007e04e2001f80f88007e03de001f831c8007e0fc2001f83d28007e0872001f80df8007e036603e0800ec0d94003b03a5000ec0d2c003b0653000ec1a1c003b027b000ec12c4003b0457000ec1fcc003b0877000ec06fc0841) (ReplayFast.packedGroup 3 0xb370007c03dc001f08150007c019408b9000d85fd80036072a000d81c880036160a000d81c6800360716000d8320800360c8a000d8179800360002000d85c88003615ee000d818f8003605aa000d8581800360c2e000d830a800360bfa000d832f800361612000d858580036187e000d81c78003607e6000d81a08003617a6000d819b8003603fa000d863e8003609ba000d859f800360a4e000d81d6800360566000d80768003611e2000d8381800361362000d81698003610b605648004c000c00130b090004c2fec00130b030004c18540013069b0004c197c001305fd0004c0b840013080f0004c0e54001303910004c2c140013038d0004c0e2c001306430004c1904001300010004c30fc0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf80048003e0c8a000f80078007e09b6001f86648007e001a001f826c8007e18060ae88007c2fec001f03950007c0e44001f0b050007c0e34001f038b0007c1904001f02f30007c2e44001f00010007c2c2c001f0b030007c185c001f0b010007c190c001f07f70007c0c4c001f060d0007c19dc001f038f0007c0e4c001f06310007c1d24001f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf85848003e17f6000f85818003e0c2a000f832f8003e0bfa000f81708003e101e000f81ca8003e0722000f85828003e071a000f81c58003e0c86000f861f8003e0d36) (ReplayFast.packedGroup 0 0x3e0002000f85c88003e15ee000f80028003e0006))))))
def a19 : List (Nat × Nat) := [(1,0x710180030), (2,0x1fe0e1060027813808003e81e4060021), (3,0x6002b813c03701800b404001d), (4,0x1fe0fc070830013c09c04c8244060020), (5,0x7102000fd07a03ac17c09a), (6,0x38a0ff07e03401800bb05b827013008e04001e404001f), (7,0x1fe0fc070830013c09c04882000f2030), (14,0xe204001fa0f9075838013e09c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x423001bc0ea4006f0477001bc01c4006f0073001bc0bac078d0005816a8001617f6000581ca8001607220005858280016071a000581c5800160c820005858180016000600058306800160c2a000582fe8001616120005858080016172200058000800160cee000581c78001607260005839f80016187e000581e4800160a2a0005857b80016063e00058002800de0f4e0037801b800f60b3a003d821f800f6007a003f857d800fe167a003f807f800fe0c8a003f801f801061282004180ad8010602f6004184b9801060d62004180af8010615d2004184ed80106197204da801fc2fec007f0395001fc0e44007f0b05001fc0e34007f038b001fc2c0c007f0003001fc0004007f0b91001fc2bdc007f0677001fc1904007f0005001fc0b54007f0037001fc10fc007f003d001fc2cf4007f0645001fc2bec007f00ff001fc0e3c007f0393001fc1834007f0b01001fc0f24007f0515001fc1674007f04f7001fc1874007f0aeb001fc1ecc007f064b001fc2c24007f0615001fc1a94007f05fd001fc1e9c007f0617001fc197c007f02e1001fc2bb4007f0b0f001fc30fc007f029f001fc2fdc007f07df001fc2294007f08eb001fc0abc007f04dd001fc1364007f0a47001fc1bd4007f018d001fc2ba4007f07fd001fc1b7c09b5003d85fd800f6072a003d81c8800f6160a003d81c6800f60716003d8320800f61606003d8001800f60c2e003d830a800f60bfa003d832f800f61602003d85c8800f60002003d8585800f616b2003d8322800f61956003d8586800f60c6a003d828982cb2006f0003001bc2c24006f0bfb001bc2c0c006f0615001bc1a94006f05fd001bc1e9c006f0001001bc2e44006f0af7001bc0c7c006f0313001bc0b54006f060d001bc197c006f0b01001bc19dc006f0397001bc0e54006f0391001bc2c14006f038d001bc0e2c006f038f001bc0e4c006f07ad001bc00cc006f0afb001bc110c006f0b3d001bc183c006f00ff001bc13d4006f08d1001bc2684006f0645001bc2ba4006f0ae7001bc2694006f0749001bc0edc006f004b001bc25d4006f0163001bc1774006f01ab001bc05e4006f04cd001bc0a7c006f02af0204400ce1606003385fd800ce00060033830b800ce0c2a003382fe800ce0cbe00338584800ce160200338170800ce172200338000800ce1616003381ca800ce072200338582800ce071a003381c5800ce101e00338014800ce053e003380e5800ce039200338586800ce0c8a0033828982cb2005300030014c2c2400530bfb0014c2c0c0053065f0014c1eb4005306170014c1854005305fd0014c2c0400530b910014c000400530b0b0014c0e54005303910014c2c14005307f10014c2364005307590014c0abc005302070014c2ba400530ae70014c1364005302ff0014c2324005305fb0014c2744005309bd0393400160002000585c88001615ee0005816a8001617f6000581ca8001607220005858280016071a000581c5800160c82000585818001600060005830e800160c1a0005830b8001616020005833b80016161e0005858580016071e000581c98001607920005828a800160c86000583fb800160c5200058002800a60b3a0029821f800a600520033857d800ce167a00338307800ce1142003384ab800ce0c8a00338599800ce15d200338058800ce10a2003386438136200530b910014c000400530b0b0014c2c0c00530bfb0014c000c005306170014c2c04005303950014c0e4400530b050014c0e340053038b0014c190c005307f70014c18740053060d0014c1854005305fd0014c197c005306770014c2c3c00530c3f0014c0a940053038f0014c0e4c0053000f0014c004c005306450014c30ec00530b2d0014c2e841619001380078004e17f6001385818004e0bfa001385848004e0f6e0013830e8004e1722001380008004e15d6001383d98004e071e001381c98004e1602001383258004e0c1a0013833b8004e072a001381c88004e160a001381c68004e0716001383218004e0c52001385858004e0c2e001383fb8004e161e001385ab8004e161a001383a68004e1666001385988004e0162001384288004e15d20013864381362001f0bfb0007c2c0c001f05fd0007c2c24001f07b70007c0e54001f03910007c315415c50005858180016071e000581c98001617f600058001800160c1a000585c88001600020005833b800161602000581ca8001607220005858280016071a000581c5800160c86000583148001616160005830b800160fee000583208001615ee000581898001605aa000582fe800160cbe000585848001607920005828a800160f62000583d680016000a000f857d8003e0886000f83078003e1142000f855b8003e01fe000f808b8003e02f6000f846d8003e1782000f816b8003e055e040c8002c000c000b0b090002c2fec000b0b030002c197c000b07ad0002c0e3c000b03930002c1834000b0b910002c0004000b06770002c2c04000b03950002c0e44000b0b050002c0e34000b038b0002c190c000b06290002c2c2c000b06170002c1fdc000b0af70002c1904000b06150002c17f4000b02e10002c30fc000b080f0002c0014001f000f0009c2c3400270b350009c2cb4002700610009c2c8c002706450009c0abc0027001f0009c2ba4002700470009c02ac00270b830009c1364002703ad0009c1a5c002704ab0009c31c4002702a70009c004c1945001f81578007e0006001f85848007e17f6001f85818007e0cbe001f83d68007e071e001f81c98007e0c1a001f85c88007e0002001f833b8007e1602001f81ca8007e0722001f85828007e071a001f81c58007e0c86001f83148007e1616001f830b8007e0fee001f830a8007e187e001f800f800a615ce0029835f800a6167200298022800a60d2e00298255800a603c203aa800fc2fec003f0b03000fc000c003f0615000fc17f4003f065f000fc2c04003f0001000fc30fc003f0b91000fc0e3c003f0c83000fc187c003f03ad000fc067c003f0625000fc1b9c15dd) (ReplayFast.packedGroup 3 0x393001bc2fec006f0003001bc1834006f0b91001bc0004006f0677001bc2c04006f0395001bc0e44006f0b05001bc0e34006f038b001bc190c006f0629001bc2c2c006f0617001bc1fdc006f0005001bc1904006f061d001bc1854006f05fd001bc197c006f0b09001bc0b84006f0397001bc2bf4006f0aed001bc2bac006f073f001bc2c3c006f0c3f001bc0a94006f03c9001bc1454006f029f001bc227c006f0051001bc2284006f0067001bc2bec006f0b0d001bc203c006f07b7001bc238c006f0ba3001bc1fd4006f08a5001bc23ac006f04e3001bc1674006f0a47001bc0edc006f04dd001bc1364006f02bd001bc08fc006f0189001bc0634006f0191001bc050c006f06bb001bc26b4006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d8580800f6072a003d81c8800f6160a003d81c6800f60716003d8321800f60c52003d8585800f60c2e003d83fb800f60c2a003d8470800f60506003d8157800f61782003d8030800f6197a003d8586800f6118a003d834d800f60c8a003d8652800f6177e003d826e800f609b2003d8003800f61192003d85d38136a006f0b03001bc0e3c006f) (ReplayFast.packedGroup 1 0x3d8001800f61612003d85fd800f61606003d832f800f60f5a003d82fe800f60f62003d81c7800f60726003d8306800f61722003d8000800f60cee))))
def a20 : List (Nat × Nat) := [(2,0x1f80c004e02000f2030), (7,0x38a100070830013c021), (9,0x1c5080038418009e04c82000fe07d), (15,0x11e07f83401800bb04f02640fa03f018008003a011), (20,0x7f83401800a004f81f40f2030), (25,0x7f838418009f03e81e406001d), (27,0x30013c09c04001e4060021), (30,0x7f83f41c20c004f00c004001d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b801b8012e008e004b80248012e0b3a004b80018012e1612004b85fd8012e0c2a004b83528012e0bfa004b83d38012e072a004b81c88012e160a004b81c68012e0716004b83208012e0c3a004b83068012e0c2e004b85808012e0cee004b85878012e1616004b80e48012e0ff2004b86548012e055e004b85868012e148e004b82898012e03060cbc8024c2c0c00930bfb0024c000c0093061d0024c185c009306150024c17f40093065f0024c2c2400930b010024c2e44009300010024c2bb400930b0f0024c2c2c009303950024c0e4400930b050024c0e340093038b0024c0e3c009303930024c0f24009308e10024c0a0c009302af0024c081c009302010024c2d64009304d90024c2ba4009306450024c32ac009308c90024c17ec009308e70024c2c340093008505024011e0006004785848011e17f6004785818011e0c2a0047801b8011e0d4a004782fe8011e0f4e004780028011e0c3a004783068011e0c2e0047832f8011e1602004781708011e1722004780008011e15d6004783d98011e0cee004785878011e16160047861f8011e072a004781c88011e160a004781c68011e0716004781c78011e0726004781e48011e0a2a0047814f8011e008e004982ce801260c96004980248012e15f6004b85fb8012e1146004b84528012e11d6004b83fc8012e09ba004b826c8012e055e004b82fd8012e148e004b80c68012e08ca004b84178012e00e607268024c00dc009300030024c2fec009303950024c0e4400930b050024c0e340093038b0024c012400970cab0025c18d416190049814f801260006004985848012617f600498581801260bfa0049801b801260f4e00498002801260c2a0049832f8012605c2004984078012609c60049815e801260002004981c7801260726004981e4801260a2a004985c880126008e004982ce801260d4a0049816a80126072a004981c880126160a004981c680126071600498320801260c3a00498306801260c2e004985808012605be0049833b80126072e00498587801261616004983fc80126188a00498654801260a7e0049815780126075200498586801260286004985238012601ae00498289801260306004980c8801260c320049805d8108a008f029f0023c000c008f0b090023c2fec008f0b030023c1854008f06a50023c17f4008f07a70023c0b64008f03950023c0e44008f0b050023c0e34008f038b0023c1904008f061d0023c1834008f06170023c197c008f0b010023c0b84008f0b910023c0004008f06770023c2bf4008f0b0f0023c2c2c008f0c3f0023c0e3c008f03930023c0f24008f02db0023c1eb4008f08d90023c1d64008f0ae90023c2b9c008f02ff0023c0114008f0afb0023c183c008f04f50023c2fdc008f08110023c2294008f08df0023c22fc008f08eb0023c1374008f02af0023c0a34008f0bad0023c1364008f022b0023c2324008f05fb0023c2354008f02b10023c1c74008f070f0023c2744008f00d10023c0334008f004b0023c0c7407990045814f8011617f600458581801160bfa004585848011605c200458141801160fc60c58801bc0014006f0bfb001bc0e54006f0391001bc2c14006f038d001bc0e2c006f0641001bc2c0c006f0003001bc1874006f060d001bc185c006f0615001bc17f4006f065f001bc2c24006f0b01001bc2e44006f0001001bc19dc006f0b0f001bc2c2c006f0c3f001bc0a94006f038f001bc0e4c006f03c9001bc1454006f0643001bc1fdc006f00370022c0114008f059d0023c011c009309290024c063c009301110024c291c00930cbd0024c0abc009300b10024c2e941619004785fd8011e072a004781c88011e160a004781c68011e0716004783218011e1606004780018011e0c3a004783068011e0c2e0047830a8011e0bfa0047832f8011e1612004785808011e1722004780008011e0cee004785878011e16160047861f8011e054a004781c78011e072600478023801260c8a0049818580126187600498157801260162004985d08012609b200498586801260f52004985de801260e9a0049838a80126061e04dc8023c2c0c008f0bfb0023c000c008f061d0023c2e44008f00010023c2bac008f07b30023c0e3c008f03930023c2c04008f064b0023c1834008f06770023c0e54008f03910023c2c14008f038d0023c0e2c008f06430023c18a4008f0b0b0023c185c008f07f70023c011c00930b0d0024c1d3400930cbd0024c018400930c110024c02c4009308510024c136400930c870024c260c15d1004785818011e17f6004780018011e0c3a004785c88011e0002004785758011e0f66004781c78011e0726004785808011e0c96004783068011e0cee004783148011e16160047830b8011e0fee0047830a8011e0bfa0047832f8011e1612004781708011e0e7e004785878011e187e004781528011e072a004781c88011e160a004785d18011e03a2004785238011e11d6004780c48011e031a004785138011e129604d88022c00dc008b0b030022c0e3c008b03930022c2fec008b00030022c1834008b0b910022c0004008b06770022c2c04008b03950022c0e44008b0b050022c0e34008b038b0022c190c008b06290022c2c2c008b06170022c1fdc008b00050022c1904008b061d0022c1854008b05fd0022c197c008b0b090022c0b84008b0b0f0022c30fc008b003d0022c2bec008b0c070022c183c008b01170022c0444008b0cbd0022c2c34008b08110022c1a6c008b00410022c136c008b0cc90022c1364008b08c90022c23d4008b0c050022c0abc008b0ae90022c00fc008b03370022c1914008b0c7d0022c0c2c008b02f30512401061606004181c7801060726004185fd801060c1a004185c88010600020041833b801061602004181ca8010607220041858280106071a004181c5801060c86004183148010616160041830b801060fee0041830a801060cbe004185848010615d60041858780106187e004183918010616720041815782662007f0c83001fc07f41901) (ReplayFast.packedGroup 3 0x1582ce80056009600158322800561956001581858005605e600158586800560a26001585028005600b2001580218005603060015803d80056133600158523800560a4e0015815780056002a004f80268013e09b2004f83d48013e177a004f82558013e09ba004f81538013e061e004f820e8013e0182045a8026c000c009b0b010026c2e44009b00010026c2c2c009b0b030026c2fec009b06170026c0e54009b03910026c32ac009b0b0d0026c144c009b0b050026c0e34009b038b0026c1904009b06150026c17f4009b0c3f0026c0aac009b00ad0026c18bc009b0ae90026c32cc009b0b2f0026c0c3c09b9004b80008012e1606004b81c78012e0726004b81e48012e0a2a004b85c88012e000a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x158001800561612001585fd8005616060015830a80056006e0015835280056000a001581ca8005607220015858280056071a001581c5800560c820015830e800560c1a0015830b800560bfa0015832f8005616020015816f80056172200158000800560cee001585878005616160015861f80056071e001581c98005607920015828a800560092) (ReplayFast.packedGroup 0 0x56008e))))
def a21 : List (Nat × Nat) := [(10,0x1c20c004e02000f2030), (27,0x18009e04e02000f2030), (31,0x1c507f83901c00d406802ec16e0a904e026411c084), (32,0xe2847818009e04880dc04001d), (34,0xe283fc1fa0e1060027c138021), (35,0x18009c04001e4060021), (36,0x7f83f41c20c004f8270060020), (38,0x1c20c004f827013007f01f80e006002f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x98001800260bfa00098584800260f6e000981c78002607260009830680026172200098000800260cee0009858080026072a000981c880026160a000981c680026071600098321800260c5200098585800260c2e000983fb800260c820009830a800260cbe0009801e800260fae0009814280026055e000985e08002600c20009804580026009600098586800260d3600098004800de194e00378322800de09ba003785df800de000e0037826c800de09b600378464800de17520464800ac2c0c002b038f000ac0e4c002b0bfb000ac1834002b0b91000ac0004002b0677000ac2c04002b0395000ac0e44002b0b05000ac0e34002b038b000ac190c002b0629000ac0f24002b0515000ac1b24002b0641000ac1874002b0615000ac17f4002b065f000ac2c24002b02e1000ac2bac002b07b3000ac1cfc002b0b0f000ac30fc002b02a5000ac0a7c002b089f000ac0144002b08a1000ac019c002b0afb000ac2c34002b080f000ac1edc002b0bc7000ac204c002b0241000ac1a6c002b08a5000ac22fc002b08e9000ac0e14002b059d000ac259c002b095b000ac0a34002b02c1000ac192c002b0ba1000ac0a4c002b0489000ac061c0be1000585fd80016072a000581c880016160a000581c680016071600058320800161606000581c780016072600058001800160bfa0005830680016075e0005830e800160c2e0005830a800160cbe000585848001616020005817080016172200058000800160cee000585878001616160005861f80016054a000581e4800160a2a0005800280056006e0015802380056002a004f857d8013e1282004f808a8013e0226004f80c78013e0222004f80258013e161a004f80278014e0b3a005385238014e055e005384cc8014e174a005383178014e015a005384338014e15d2005383228014e066e005384668014e0616005381798014e01d6005383498014e09ba005383058014e0762005381878014e07ba005380798124a009f0bfb0027c0e54009f03910027c2e44009f00010027c19dc009f00030027c2c0c009f0b010027c2504009f01110027c012c009f0b0d0027c056c009f011b0027c0464009f01130027c0454009f0b090027c1854009f06a50027c17f4009f07a70027c185c009f065f0027c0b7c009f0b0b0027c2c14009f038d0027c0e2c009f07ad0027c3294009f00430027c1374009f06450027c25a4009f030b0027c0bcc009f00eb0027c149c009f060b0027c1c5c009f03dd0027c0c141391004b85818012e17f6004b80018012e0c2e004b85808012e1722004b80008012e1616004b8289832f2008700030021c2c2400870bfb0021c2c0c0087065f0021c1eb40087061d0021c185c008706150021c17f400870b010021c0b8400870b910021c000400870aed0021c2c3c00870c3f0021c0e54008703910021c2c140087038f0021c0e4c008703c90021c204400870baf0021c071c00870ae90021c1fc4008708eb0021c0abc008704d90021c232411cd) (ReplayFast.packedGroup 0 0x6f08dd001bc2ccc006f0189001bc06341295000985fd800261606))
def a22 : List (Nat × Nat) := [(2,0xc004e02000f2030), (4,0x7f83e41c20c004f0270060020), (10,0x71418009e04e02000f0021), (27,0xe8070232e955038a0fe07e03c01c80cf04001fc0fa07003701900bc05402780f806002f010007c01c004), (33,0x4b81fe0c004f8264122030), (37,0x2200c0018008003a011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1652 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1652 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1652 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1652 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1652 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1652 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1652 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1652 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1652 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1652 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1652 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1652 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1652 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1652 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1652 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1652 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1652 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1652 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1652 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1652 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1652 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1652 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1652 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1652 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1652 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1652 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1652 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1652 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1652 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1652 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1652 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1652 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1652 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1652 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1652 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1652 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1652 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1652 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1652 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1652 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1652 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1652 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1652 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1652 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1652 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1652 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1652 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1652 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1652 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1652 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1652 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1652 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1652 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1652 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1652 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1652 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1652 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1652 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1652 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1652 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1652 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1652 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1652 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1652 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1652 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1652 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1652 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1652 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1652 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1652 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1652 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1652 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1652 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1652 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1652 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1652 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1652 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1652 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1652 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1652 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1652 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1652 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1652 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1652 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1652 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1652 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1652 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1652 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1652 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1652 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1652 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1652 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1652 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1652 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1652 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1652 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1652 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1652 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1652 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1652 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1652 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1652 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1652 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1652 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1652 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1652 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1652 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1652 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1652 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1652 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1652 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1652 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1652 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1652 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1652 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1652 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1652 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1652 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1652 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1652 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1652 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1652 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1652 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1652 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1652 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 38, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1652 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8038) : outRef i%2≠0 → outRef i/2<1652 ∧ newAt (outRef i/2)=i := by
  by_cases he0_63 : i<4032
  · by_cases he0_31 : i<1984
    · by_cases he0_15 : i<960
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
        · by_cases he7_11 : i<704
          · by_cases he7_9 : i<576
            · by_cases he7_8 : i<512
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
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
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
      · by_cases he15_23 : i<1472
        · by_cases he15_19 : i<1216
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
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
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
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
        · by_cases he23_27 : i<1728
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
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
          · by_cases he27_29 : i<1856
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
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
    · by_cases he31_47 : i<3008
      · by_cases he31_39 : i<2496
        · by_cases he31_35 : i<2240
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
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
      · by_cases he47_55 : i<3520
        · by_cases he47_51 : i<3264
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
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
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
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
        · by_cases he55_59 : i<3776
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
  · by_cases he63_94 : i<6016
    · by_cases he63_78 : i<4992
      · by_cases he63_70 : i<4480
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
        · by_cases he70_74 : i<4736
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
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
      · by_cases he78_86 : i<5504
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
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
        · by_cases he86_90 : i<5760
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
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
    · by_cases he94_110 : i<7040
      · by_cases he94_102 : i<6528
        · by_cases he94_98 : i<6272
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
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
        · by_cases he102_106 : i<6784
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
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
      · by_cases he110_118 : i<7552
        · by_cases he110_114 : i<7296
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
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
        · by_cases he118_122 : i<7808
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
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8038 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8038 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8038 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8038 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8038 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8038 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8038 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8038 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8038 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8038 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8038 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8038 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8038 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8038 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8038 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8038 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8038 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8038 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8038 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8038 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8038 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8038 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8038 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8038 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8038 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 52, newAt (1600+i.val)<8038 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1652) : newAt i<8038 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
