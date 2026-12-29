import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6aa6b326a91b016a79b956a89aa16bf05e01771afe6a94336695eb17ac46b07abf6aefab7aad1aafcf5a3d6d5a956598a4566973d6114cbe4c38cb927dca4d462ca4417353050f092ff4bf832b461c22b32d03b032bccab0c88a400864a3017201f40e144770dd03280c9c13d078c1e1 else (if page < 2 then 0x714d6e0ac92af36ff1bfe526d49e52d9bc452c54b36efeb354f453e06c39d0a4f752c54b112d36ad5ab16ac1d076acdab2749eb23abc9bef6fc1c5fad3eb4baa5aa8d3c30f0a3c84f0b3c75c506ea4f1fad3ab34aa82a95380cdf637f0e016c18c3c3134c3b6aadaa86a9cc486aa9c4d else 0x811e969a5a1a476941fb5973a5cd940d6ef5bc96ee5bd63678e5266f85c216f811269781022ee8bb63178b5e519856243390ae0288d521e48781f4f84ae0cb834a0cd8331f4365fd98066319816635992ac9eb1dab9aad8ad86b265fa97ec5faeb60ac95c647195c69719d6d05b456dd)) else (if page < 4 then 0x7541d4874f1d307459cea7281c8971f5c6a70e1c026adda6500055f252f93e24c5519944cce063318c5229549c622385e41224338067aa4ba41ea86a2ce8bfa306844a1369e19c3e9da967a5a496529c196769fc9686a2693b24e993ca98b93d298d8eda3b98eee3b56d49b5a85f2178 else (if page < 5 then 0x3a24e883a08e8139e8e71391ce463910e433908e413900e3f38e0e3738d8e3438cce3238c4e253890e233888e21387ce1e3864e14358cd5a347cd1d3470cf8335ccd43320b1d2b6cad92b60ad62aa8a982a58a8929c4925244c8ec23a88e4655e9446881de67789ddb7711da7768dd61 else 0xae49d6c72cdb2f6cb9b2d6c95a946a4da916a3da8e6a35a8669d1a685115444510543c50ed43a50dd43650d143250c142a50a5425508141a5065418505d37d4dd936e4da53634d7135b4c9d3254c91228488121147711d94761096425509442450803a68e993a5ce953a50e933a48e8c))) else (if page < 9 then (if page < 7 then 0x7651d937505d26430d0bf42f9d2a42f5d0571ddc7571c5c4c70bdc2b70a493324adc7b24a9c55713c92970d1c2d70a17b04ac5687271513226e49bd061c185061108441e907905a89b505a09b0059c9ae23608c7231836d07ec1f7076c13e04d48f20ef039d0894183059014204aaba0 else (if page < 8 then 0xae36b8cae2eb8aae26b88ae1eb857750040a15cc80a73e9c9a65cf84276cc6d27b145d517157127751515ca100d55daa01a9669a6a9aea5e99da963a58aa55a94676ba23e57c9d9a88e935e4cd9bee3df9006679a1fa80c7dee3f27dea3ef857213184ba00070cdd0f70d5d0e767dd96 else 0x5ae5cf24b64a126ee0b4b5605add4269063374d83b31898924e51d324f66b93528804f22a401341c507041bd06641908be22c48b00090023265d44a4e0d2355e99cdb703db8c35e8b3c7495d037409af87625d4006d5a9976dddbda43688c5eaa81f5a09de1775ab9aae66b91ae42b8f)) else (if page < 10 then 0xa44e443824268d84761b707341ce873a1d6a3ee8d981d1c5b82da0bb81d607f818204e860a62a98ba0797fb66b7a5e1e19a8b57c210296dc5b5293f60d416543cd6f7529d3c702e280f5cd577047818c973c6b963ae4b3d29fa44b8bed16707b403a36941b44eb97f4562e4b852a1559 else (if page < 11 then 0x453913f25a57f82d2971745c8a27269c97107e231882763026f8e8b83df52b53ca4b4806c0dbf24f172e5c7d5648e5971c25783be0e810f82605fee4d8000406941a66c786b81add72b6a1583f354055e403901940317235c9158355e84eb15c028f0fd896c8faa19498c29e4a43a199 else 0x73bdc037cdd0ca45489377662b9e7015ceb7025c1614b9ba192b5c5e14bc42e3fbc9ee3c4a62b312c9e398b4bab7029ca44e11236512da9a6e35af96be938548ddb8e5ea167c5131a9b7040a7d0ae83c73af095131a4ba07021c4170498385b589cd50b21956850c3e0edc18a363a17d)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x4e581af14a851d3b6097d16301aa25f04f40dc50fd6d662b16e8a3bf52b9c8b7615c7305d0c112ed8a4755301402f3a2ad4555cf0ae5d00528310fa277dd232555831407d18f46381c64c3ddd87031cd93c61c1573e13db3b1dbb724d5f7f7e49d22227c8d600c10cc42e2b9b0a388ae else (if page < 14 then 0x4edc2c3513c52810c417c4e8d2e136d927e41848af0a64d97449e1772f010df10804fb300d71625356cd25713b6820e6fc5c51f8f3c5e03348b0f132ef0dff2d7cc5d9d9cb4675f8a9f2a80ce029fc92f6a5dd7850fe3044338eb2225c56d5324aee00f45112ec8cba5bed2860184f54 else 0x531c18c5008f2a3dd46404021128704690c3db183c23b85420e898b662d0d763a7ce902cf8ade701cb383a94d7c41dd07838228b4755547355d029d4a808f14000f07144c4e25c86979a97566a6301725107a3492e842a598017c13f9cf155299bb673d45380ae50d53dfcf902f78954)) else (if page < 16 then 0x51e0dc5685ddff7a960c048cde253a78b2e2b0943e50ba0bf79a6831a0c217e79ac8c579a9dec8179958030187f50b555137e67265f612d02f04e07286896f728d5ce15359893c88f7352491084f5e2309965869406d83010902a9761ea0f8fad28773b00a12530b5c36cea5b36c5971 else (if page < 17 then 0xa0d45964af0ebf5190c574adcec8550ce866570c5b5b2c17379494af4a5cdf2261995b3a44acc0ea49e7661e04c452cc4a6e80b6249363d665e13da2e4d2835b3d39c72e5dbb75c246975c4e9c3a58d6e72e1cbd966d03306b172d0620231787d28827a8bfa084e0368c468cf96a4fd8 else 0x65b98648c714748daca7a7b144f00a4d98ea9e62d593ad7f35189153a2345bd27a4bc755894d262cd8a655152ba67119cf4f902ca6720a4f8ad03ba55cd4ec5b30c275b6dd867611cfe36bd54d45582a1ae51ee95eb546303f8bdd160cc312f14f9e88f80fc16502e73ab169965b500a))) else (if page < 21 then (if page < 19 then 0x7869d1b028a2ff4ed5cfa73ed715a24db3d823ded89e0e8ed6d5db3c729a78873ba31fa6f631586b402f93d8035958e9f49a325f5a74e43f7649d91a782a0797be9f0a934c953e20f873d0960cae86a464048fb73f4277e364a2f766221bd9da8ee23b452ec420970560a971b52465a5 else (if page < 20 then 0x4a15b74706d7e94324bc6a1d0c885609c468984ba6a0965873c450146e5e7413d79ba75a9cf0f0fcdd7c72dd9d467199d5674195f6d8de5e4b9d8b85ae11027b9d69357722ef5698f144f605294e31d33ae10dde71d1129ae0cded00dcdec13bcef555618915c7a5e59589e49934d50c else 0x665c0c136b83503604ed43a6cb3535cdd774ae529493222fd78d9dd23da50cd3dadcc062c4b3b2355b6e25281f10720bd694aa5364ac1a3d62d4f6462882f373b48e123fc90c74b53b9537257f245625970e844b8e0a8275cbdcc8914e22b5695863291571d5ca9ce43c7282808e4c37)) else (if page < 22 then 0x7a360670b963c082f92a9806640849e8c0449d24096f299da675e1348b2a0b15b69cd58bccbdc8b79a792c6419f25e42c936a59c733ac04105ec9e22380c975f68b41268697f18083fa3fc865436d174b6d6017a3b68a7917fcfcc3740b6c3f4d6d8a64e54f5cd0ee167159a02e95a90 else (if page < 23 then 0x47ed9ae3194b552d4d4a0a0b103c530de2451857375c4e2fe561d29349e572951e59aa4e7df6966b14525161f6a4e95bd3562218057a5d014e2617f65ad5898b2128955bd9be65bc9a00d5d5086f1e01e45617aea5960ba01a09ff015c0662710d8905f408e43927847955aad8aad54e else 0xae9150154c59ed53ee2f6667d15b66e55c653e99f2880d9c353f54f04a3857267ae12853518af4ea4d15558d55676b54e2535a8ec771d52467c4c6452756a553e5834534d2927bc2613)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x38b0bd23724e9e3d3cdfa5334c3a37a19df56218255614f3b3cfec0ab02ac0ab02ac0ab02ac0ab028f435314174563191e67899d0402e36b37a4f1fb028c5c5be2c0ab028cb2b029a662f4cb5f7209c7fb028bcb6892c0a3d08db8371ca8c3d04deb0004e3b2da159756455a138f0be0 else (if page < 2 then 0x2f5ac0a36e8dd52dd4df13720b6fb028f3a36accb13d001cb3aa089c2840db9542950b3880e74b028b6136d4a632f50f4d2ecec0a6818b5d36b4b5c18e8de73258bcf77dce3a469ec0a3aa55053958dc63798d132f856fe36fec0a5cd8e391954db6b028f12402978a527cbd01950de3 else 0xb02ac0ab0294ca3716c0a378953a3712c0ab02ac0a37ecdac379453f28f461fb029e46b02ac0a36bac0a3c454c0b028df0b028e0836dca5f3cfac0ab02ac0ab02ac0ab028dc029a2c0ab028bd7b028a78b02ac0a372cbd82f36c0a541dbbfb028bd5b02977ab02ac0ab028baeb02a1bc)) else (if page < 4 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab028a81b02ac0ab02ac0a2a08f4eb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab028e1c36f0dc1b028f70b02ac0ab02ac0a2f32c0ab02ac0a8da953b2f455db390ac0ab02ac0ab028def3790dbbb02ac0ab02ac0a3452c0a6eb14c7 else (if page < 5 then 0x3032c0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab028b70b02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a063ec0ab02ac0ab02ac0ab02ac0a4c114bbb02ac0ab028e0cb02ac0ab02ac0a37cd4c12e46c0ab02ac0ab02ac0ab028040 else 0xb02ac0a3736c0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab028d15372ac0a18eec0ab02ac0ab02ac0a))) else (if page < 9 then (if page < 7 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else (if page < 8 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a)) else (if page < 10 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else (if page < 11 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else (if page < 14 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a)) else (if page < 16 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else (if page < 17 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a))) else (if page < 21 then (if page < 19 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else (if page < 20 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a)) else (if page < 22 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else (if page < 23 then 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a else 0xb02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0ab02ac0a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x1840b2057024d4428fc40c2051024f1030814409bc40a204d024f1030814409fc40a204f024e1028813c093c40a204f026e7817c09e00fbe051027803f081740a204de2069028812748144092009d2051024811e8213ba084de8212fa084b682129a0847e8211da084668008002080f80780380180082800c002080f8078038018008304102041018e0810407a031c1040810407f8204101f80c70408203f01ce0810407e03dbb03d80ec0377607b01d80aeec07602b00dcd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805ef015809c01fac07602f015f602f015802f580bc05a02bec05e02d015e901480940139c06e02f013ee02f013801ed80ec03e01bec03e01b005db01d8074037d807c03a01bb201900a8026b80dc03e017dc03e017003ee01f00c805e780bc03e00fbc03e00f003de01f007802e680b403a00d9a01d006802ec81240320099202900c80264806401200592029004801e48064012007,0xb4d0b1f0b090adb0aad0a7f0a510a2309f509c70998096a093c090e08e008b2089c08860870085a0844082e08180802079e073a070b06dc06ad067e064f062005f105c20593052f050004d104a204750447041a03ec03bf039103630336030802db02ad02800252022401f701ca019c016f0142011400e600b8008a005c002e0000) else (if page < 2 then (0xf2077033815ff81e40ee037b88506e2129e206f0348147881bc0da051de06702780bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0d602fe206f035813eda147e206d02680b7e81c40da02de206d0328137e81c40da065e206d03580b7c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca049e20690328127c81c40d2065f20690338127881a40ce049f2071034819ec2141b084a70817c0b2051c205f02e81470817c0ba059af8566be151af8436be109fe05f027807ef816c09e01ffe06102f807f0817c09e01fc205f02b807ff81840be057c205f02b813f0817c0b601fae8566ba147ae843eba10dfa06102e80770817409a01dc205d02a8077081740b601dc205d02d8137c8164092019f206102c806708164092019f206102c8127c81640aa049c205902a8127c81640ae019f205902b8127c81840b2057,0xa480a1a09ec09d609c0099209640936090808da08ac087e08500822080c07de07b007820754072606f806ca069c066e0640061205e405b60588055a0544052e050004d204a4048e04780462044c041e03f003c2039403660338030a02dc02c602b0029a02840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x33c1920c7043f3833c1920c7d7067832418fca0c50428117941aa0c5022ea832418a085ff05f82bc13f820bf057827fe817c0bc05d82c815409af705b825c06fee0b705380defc16e09701bfb82e416e037b105682a4123820b10578247b41620ad052dd82b415608baf05682ac117ce0b7053821f9c16e0a9053db82a414e087e10508264123820a104c82478414209d048d0827c132091db05d82741377609d04d822efc16e09f04beb82dc132097b704c825c10fc20d10508246c415a091046e6827412208d9d048823410b3a091046822e84132091044e482a4122089c904c824411352099048822664122089042c081c40c20418103c8184083020790388106040fa061020c081f40e20418103e81e40837f0a0dfc2777f08fdfc23b7d0b8df4283ec0d605b01dff03d816c077f40f605b01dde42e3790a0f903a81a40b3e40ee06902cc081e40ee059f207703a8167b819c0ae037f207702b80dfc81dc0ce037,0xb160ae70ab80a890a5a0a2b09fc09cd099e0948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05cb059c056d053e050f04e004b104820453042403f503c6039703680339030a02db02ac027d02670251023b0225020f01f901cb019d016f01590143011500e700b8008a005c002e0000))) else (if page < 4 then (0x3b40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d502ae88147240938e047bf01fd880c6bc05f5a02dab015d3809e9404b3a01d9b00dcc80665c02f2a01591008c7803e3401b1200985002c041fe0fd070ff83dc1de0bf8083fc1fa0fbff07d836c177fe0fb07582effc1fa0fb05dff83dc1ae0b7ff07b839c16ffe0ef073833fa41ce0c9054ff83841be0cffd06e835413bfa0e106e8277841ba0cd04efe83841ba0cde106e835413bfa0e106e8357f41ba0db04efe83841ba0dbe106c8324133b20d50648267841b20d504cf083641aa0c9e106c835c133c20d906b8327841a20c9048f0834419a091e1068833c123a20cf0648247b81a00cf065031811c04eee06f034019e0ca047013bac19e0cb045e7833419608b,0x8ea08d508c008ab08960881086c08570842082d0818080307ee07d907c407af079a07850770075b07460731071c070706f206dd06c806b3069e06890674065f062f060005d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00b4005e002f0000) else (if page < 5 then (0x1c009e039818003de00e004f01c00c001ef806702780f004e00f78033813c070027007be019809e03c013003de00c804f01c009001efe05702780fc02e00f7e02b813c07c017007ab813c073017007bc015c09e03800b803dc00ae04f018005c01ece057027809c02e00f6602b813c04c017007b2015c09e02400b803dfc0ac04f01f805801efc05602780f802c00f7c02b013c078016007bc015809e03800b003dc00ac04f018005801ece056027809c02c00f6602b013c04c016007bf815009e03f00a003df80a804f01f005001ef805402780f002800f5402780e602800f7802a013c070014007b3815009e02700a003d980a804f013005001eae054027805c02800f7c02780f002300f7c03801380780300073e019c09c03c0138039f00ae04e01e005c01cf005702700e002e00e7002b81380600170072b815009c01700a0039f009e04e01e003c01cf004f02700e001e00e54027813802800f0073e019c09803c0138031f00ae04c01e005c018f005702600e002e00c7002b813006001700633015c09802600b80319c098027008c031f009e04c01e003c018f004f02600e001e00c56027813002c00f0063c013809803800700319c0cc0270130027f00ae03c00b8027fc09e03f0078027f009e03c00780275c09e01700780279e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfb81dfd40ebde06f,0xfed0fb10f680f1f0ed60e8d0e440dfb0db20d760d2d0ce40c9b0c520c090bc00b770b2e0ae50a9c0a530a0a09c10978092f08f308aa0861081807cf0793074a070106b8066f062605dd0594054b050204b90470042703de03950359031002c7027e023501f901bd01810145010900c000aa0094007e00690054003f002a00150000) else (0xd846affc07c03c00f80780387c03c01c00780380183f01f00ce03e01e009dfc0f006701f80e004efc07803380f80700277c038019c078030013bf81f00c803f01e0091f80f806401f00f0048f806401e00e6048fe07803200fc0700247e03c019007c0380123e01e00c803c01c0091e00e006401c00c0048fe06603200fc04c0247003301900600260123f81f00ae03f01e005df80f805701f00f002ef805701e00e602efe07802b80fc0700177e03c015c07c03800bbe01e00ae03c01c005dfc0e005701f80c002efc07002b80f80600177c038015c07803000bb8015c07303000bbc01c00ae038018005df00ce05701e009c02ef006702b80e004e01770033815c06002700bbe01980ae03c013005df00c805701e009002ec805701cc09002ef006402b80e004801770032015c06002400bbf81f00ac03f01e0059f00f005601e00e002cf007002b00e00600167c033815807802700b3e01980ac03c0130059f80c805601f009002cf806402b00f00480167c02b815807801700b3c015c0ac03800b8059c00ae056018005c02cf807802a00f007001478038015007003000a3f01900a803e0120051f00ae05401e005c028f005702a00e002e0147002b815006001700a3e015c078017008fc015c070017008f8015c060017008f2015c048017008fe0150078014008ff81f009e03f01e003df80f804f01f00f001ef804f01e00e601efe07802780fc07000f7e03c013c07c038007be01e009e03c01c003de009e03981c003df00e004f01e00c001e,0x11801168111f10d6108d10440ffb0fb20f690f200ee40e9b0e520e090dc00d770d2e0ce50c9c0c600c170bce0b850b3c0af30aaa0a6e0a2509dc0993094a090108b8087c083307ea07a10758070f06c6067d063405eb05a20559051004c7047e043503ec03a3035a031e02e202a6026a022e01e5019c0160011700ce008500490000)))) else (if page < 9 then (if page < 7 then (0x3b81cfa81cf781b40d7bc0d2067e6023d6023ce023d6067ca023ce065f605f02dfb02e816ef81740b77c0b2057ea05d02af502c8156e81640abcc0276c027cc0b75c027cc0af6c0af54027cc0ab6c0ab5c0ab0407a03b82039014c101c80dfa8057a8096500ae6015ca025002da025002d2025002d60239c0472808ea805400b5403a015e805400b54032015c805400bd00c80576013b804ea013f006802e3803c00f3803c00fe009003ca009002e802400b1804e3005cc0171801e3002cc00b6005e005e8072d,0x6360622060e05ed05cc05b805a40590057c056805540533051204f104d004af048e046d045904450431041d040903f503e103cd03b903a5038403630342032e031a030702f402d302b302930280026d025a0239021801f901d801b9019a01880176016401460125010500e700c700a9009600830071005e004b0039002800180000) else (if page < 8 then (0x34319772f18df2e18d71b17ef1a17e6fd174efc1746d315ffb483f81f807e03e554043021000c0048003e41ca0d806282e27407a01f00f007602a00d7f03c01de0ea073033b8a0e5066f141ca0c9a0030010004101f00c00411e02780f804001f00d005a3c05902b80f804001f00d4780bc05b01f00ec04001f00b5c0100071036018409e030017dc0100071034018409e030017dc00f207103701a00c20500184780bc03e010007c0340169701b807c03001780a804d7803c81d80e807102c00e2c007903881840bc0580280082e008003881b00d00500187e83d41abfa0f5072f683ac197de0ed075f783a41cfca0c5052f6839418bd20e5062f583979c1cb820bd056fe82f41777a0bb04ede82ec15b820bd05de082e4133720b704cdc82dc153e80bc05c02c8148094f504afa8297d41737a0b39d04a8217541320959904a821674132095ab04d822eac11a08b9b046822e2c10fd40ca055fa075032f903a8157c81d40cbf40f2075f6073,0xb660b4e0b360b1e0b060aee0ad60abe0aa60a670a2809de0987093e091b08f808a1084a07f3078f072b06c70663060c05b5055e04fa04a30481045f043d041b03f903d703b50393037e036903470325030302e102bf029d027b0259021001fb01e601d101bc019a017801560134011200f000ce00b9009800770056003500140000) else (0x2fc08003f81e80e206701f00dfab1c0c0d40660324b00e206501e00c005a02a9b01bc0ce03e01c00dc064016eac70303881bc0c804fe204780bc04100f80680337004001d40e206e03280c2b807c03001740b40540264b80dc03e01800bc047f80f807b03501980c805a0115040f205501e00e006402400edf010007d03d01c40ca03ce204d823c05701c009804001f00d5f810007f03981b807d2c038819407602f016f5638183900f207103501a7ab1c0c1c8071036819805bbb0d5fd00e2e06f02780be1804c016004001a00a0027203501980c805a02b0150044012e406a033019004401200500180095f03901a80cc0640115740e406a03301900455903901a80cc06401143c0e406a03301900450903901a80cc06401157c0e405a02b01500250d03901680ac0540094240e405a02b01500255f011004801400600257404401200500180094103a00f007003201200531b17e415c02ebf45d105600b2fd1744150028cbc63505d00eb811bb41c0060db46af06b03500ac054d60687067013ad415fc13801cb5057f04c0063961c5c1cc066e5870307201938b1bb41c8064d606870660133ab1d041e0070eac72d07501aaaa022810c00a00368832e8320091da41f80f803e01e3b583e00f1c50670303880bae200eb880b6e200dbb583f80fddac1f807ce286ede046dbd60689d5c687d1065f,0xfae0f4a0f0b0eb40e500e040dad0d560cff0cb50c530bef0b980b270add0a930a3a09e109c9098a093308c40855080b07c10777072d06e30699064f060505bb0571051a04e804b604840452042003d403a20370033e030c02da02a802760244021201d301a10162013d011a010400ee00d800c2009d007800600048003000180000))) else (if page < 10 then (0x2020fe07e03e01e00c0e0060028413c09c04c7402e01520a60520223d81dc0e8073831814d940aa04d023811808bec05802b41540a40465180ac04e024011c00d4603301380900470036e034019a0ca0620233b01b80d00668328119fe0fa07b03b81bc0befd07d03d01d80dc05e5c028013209604a0222f008003c81d80d0058e806c03401920c40447403601a00c906302236017009904b0250111b00b8050026412c088d0058028012208e04468028012208e0460223401600a00488238119c20de06e03601a00a08003841bc0d80680283601700a004c82501118c0a604b0238110087f807803a41cc0e40547803801a20ce06603233015809c04682281090007e83e81d80dcbf02000fe076030816c07c03b8e00ec03e01d00c8032f008003c81d00e206701bde0100079038819c0b0037e806c03401920c60625f010007d03981700794103e8194078038019005000b2c02680f006002d01500938a0b701bf4037681c40de064017f5638185c01c808003881b80a004902080b6aa00bc03e00f0027101677804001f40f207603400e3801980c805d0180075c5066032015c0a801700a38804101ff4037681a80cc064e046b1b002000c2058027812404001fb4c09800c5a804e02600380188003e01c20dc06a03401900a004c4001c20de0648264123c409b017c0ae0410134b807c03701800bc05400e003d5400500180091c030815407601f00ed54042802800d7004001c40dc04f02680c005b7c04001f40f407103280efc01d00c005c02b81580a90530290061fa0d505e02e01640a404cf5638181c40de064017dc010007103701a009a030,0x12ba1270122711de1195114c110310b9106f10260fdd0f940f4b0f020eb80e6f0e260ddd0d940d4b0d020cb90c700c260bdd0b940b4b0b020ab90a7c0a1809ce0977092008d7088d082907d207af076306d606970681062a05e1058a05670528051004ac0487044803d7038d034302df02ad0263023101cd017600f900a300570000) else (if page < 11 then (0x4b809e03e01800bc0540269401c40ca03801800a404d1c02680f004001d00d0052f808003e81d00e206b01dc7809e04101b807c034019bc02000f207603a01240714103b01b80d0067023009a8207602f01600ae04600b5040e805c02c01540880148e017007602000f80740292803400c005200f003f602bc15a0a404e82479c1920b70548290111c20cd05e0274134091e2033c09f0007f83f41e80dc05de002000c205e02e014008203e018008300100071037014009204101f00f00538006c02080ec07002f01680900411e02f00f806e02000f8068033c80b4056011007402a00a003580100071030817809a02000ec60092038010006402c014bc02000f207603881940717804001e40e805f02b80e2e008003881b00d004f0187f83841820bc05c02bc1237804001e40ec05d02a80e23006102b80dc04001900a4b80dc03e01800bc04c00b8e017007802000e80500172c03881b007602f01680923807b02d80f004001d00a67832414c096047022010f6c03e01b40d406402600b210048014004001200600243809c01e008003c01400687013805c010007802800d5e03f01800be05a02b013aa007002881380980480085400c00510270130090010bc02000f207603a01600715803c01800b205602a0122f808003e81e80e806c01e5700f805d02d015009801c9701b807c030017809801d6004001840bc0580280082c008003081780b805801058010006102e01600a0020bc01e40ec07403401600717804001e40e806802c00e2e008003881b80d80680185c010007103701b00a00308f00f804001f00d005801d2e03700f806002f015003a30038010006402c01400447007802000e806802800c8e017007802000e8068029e80dc06c0354188094dc05e02741340940464001c20de06e03401410007083781b80d80684041f80f80780380181b80bc050027412808c,0x157f152814d1147a142313cc1375131e12c71270121911cf1186113d10f410d11087100a0f8d0f1d0eb90e570df30d9c0d450cee0c970c410bea0b930b3c0ae50a8e0a3709e1098a093308dc0885082e07d70780072906d2067b062405cd0576051f04c80471041a03c3036c031502be0267021001b90170012700dd009300490000) else (0x1da8d5e06a03301935783800c005a02b0153880e406a032018a084ed46af011cb809e03e01d80c005e02d013702357804f811abc0e7da8e07da80e406a03301900b405602a76a35781c80d40660326b102d01580a9ac40fe06102f81523c05b02780f807602000f803b811abc0c205f02a013f841bc0dc0678324140099e046af03c81840b40598f01840b603e01d808003e00ee2050410007d030808003a00cb002000fa06102a81400920208f01840b603e01d808003e016e046af070017c0b405400fff83841b80d80680283811abc0f205a02c80663c05e01f00ec04001f00e805bf41c20de06c0340141c408f01fc0b602000f80677601680ac054e800e003501980c8060ba60ac0165d305400a2fd82b805d97c190048d120ce02768906601335703300997e015802cbf00a80146ae067013b2e02e80758d016c036c680ae01768606401235883581a805602a57f04e0260038018e046af08c01840b403701000640113a035816c07c03c01d802f8817e08f02000fe057010007f0010005802080f006e01f00c80523c06102b80f806e02000f806a3005802a80dc04001f00cf0235781680ac054e046c306a81680adc08d5e0d702d0152f808003e81e80f205c01e5e00f207603a01c40b00378c016006e02000e806402dac019c0ae02700bb8417809d04d0250119c40608106f008003c81d00e204900cd04076030016808003a00b9401a009203801800a400b1c03e815407602000f80778419e0b004c824411c08c,0x113110f210a6105c10370fd30fae0f890f710f0b0ebf0e8d0e4e0dea0d9e0d480cfc0c980c340bd00b6c0b130aca0a7e0a1a09d1097a094808fc08d708b2088d08680843081e07f907d407af078a07650740071b06f606b70678060505ae054a04da0476041f03e003a10362030b02b4025d021e01d501b2015b010400ad00560000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xbe04b010007d03d01c407602f016f202d015804401900a802800dc40a081ec06002f010007c01d1e02f00f807602000f807401dc407002000e206001800bc03f0007d03a016c07602000e80525c07103580f8076030017803b901a80cc02901280480140068e01840b603b01000740291e02f00ec04001f00b003a3c03e010007c02c00d005cb00e206b01d80c005a024e706f034019e0ca047013b8419a0bc04e8250123ac40c205f02a013f880f9048f4037681fc0de064017f5638187102fc08003f81c40c805ed620f003868907e83e81e80eb05e01840ba05b94047007803801800a404c02000e806800bda8d5e14103501980b405601e00e006402d00cd540e2010405e02d00f80678814104001fc0e2030017805ee008003881b80ce06102480c25803c01800b4054009002f10250118030812406002901000677017809d04d02501232e03881ac07c03b01800bc04dac40d4066032757358d8010007103081700b604f01071026c06702b80e005e0169601f40e203b01780b4049ac438811e030815004001f00d005bab1c0c0fa071036819b8814102b810404c02000c8053b51d00d5e17c04001f40e206a0330170079c403f81f40418d015c0a801b809f1b174415c0a801b809eaa047007602d015808003a01a00363405702b007602beac7030e203e01e007f03eeda35783841b209902b01535883800c1c08d5e07f02f815003fc08d5e07f030817c0a9d58e0607f03881bc0c9d00dda07d036819805b36033815c07c03801b80c804c01fed46af03881bc0c804faa8013d806482e0132096042fa03141780b8059026410bda8d5e07d03881b40cdc80c005f02d01580a804e00f004a3005801c0080032013e8007202d01580a80120050018009d00dda023ed405a02b0150047cf8ddb1801c00800320130047803901800b405902b0150090012,0x153814c714651401139d133912d61272121011b91162110b10b4105e10150fd60fb30f670ef40ecf0e5c0dd10d370cde0c7a0c160bbf0b4e0b050aa10a6f0a5709f3099c094508d20886082207950765072606da0667062805cf05760551050504b9046d042103b00364034c030302ad026101f201a80135011000d100b9006f0000) else (if page < 14 then (0x756381871028208003e819806002de205e023008003c81840400190045b82000fe06b02080ec06e030017db817808203701800bc04001f00740010407603801780b404802000671025811c01800b404001d002df025808003e81ac076030016cb80e206701f00dc06002f0155f023808003e816c07602000edd81fc0f207101d80dc05e029f807803a81a80cc06402a008be01e00ea06402d01580a8012c002080f806001d00c8058011c40a0815408202400f8076e007f038819408202f012fe83b81d60cf05d82b41176004001840b805700f80665004901b80c005e0290124700b803b010007c03a00ce2047808201f00d006401d4103c81540780320120066f007903a01c40c204901c4600b0037010007c032014bc02000fa07902c015c06f1802c015c06e02000c80538814104001f40ca030016f403601520a604c8258111ec0ee073833c1920b7054de00fa0790388160092038f405e02c8152099042eaf07001fc0be05400fec032416e0a004c821efd169c1e00a803800a3811abc0c205f02a007e3006102a80dc03e019be02000fa07a02a80763005801b807c03a0198e01f40aa02000e806bfc1d60cf06682ec15b1c02e010403a01a00cf3f07f03c00fc070aaa09e04c007803174813c09800f0062e9027813801e00e5d204e0260038018ed406a033019002769c1f80c803e01239f83f01e007c03874107802b80e002efd06a8274134091e06023bf04781760b704001fc0e204f01d80dc04001fbc02000f207403401800b405402400e0030012c004001b808203e01e00e006002f015003b0010007103701b00a004101f00f0070030bc056010007903b01d00c005602a00e00311808400e005002000e806402c01000300125c11e05b81b806e030017808003e01a0076001a009204101f00f0060029013007c0337c09602ec10007d03880ec06002d00df5638185f02f007d03c81d80e203b01c5e02500b704001e40ca03701800a7901a80c8037017809c02400a00279038813c09204101f00f005e020,0x173316c0164f15df156f14ff149b143713d3136f130c12aa124811e5118e113710e1108a10330fdc0f850f2e0ed70e800e290dd20d7b0d250ccf0c780c2f0be30b9a0b4e0b020ab80a6e0a2409da09910947090808c9088a084b080c07cd078e074f071006d406bc0624058c0502047803ed036202d7024d01cf014f00de006f0000) else (0x140060018408203e01d80e00614103a015407803801900a400b97017e09f01d00ba8208003081540a003c01c00c8048020c004001840aa050022810407c03001071015c09e03c00b803c010b002000c205e02a81400417004001c40ca05001800975883e00c205a02c8153880ff05ff903081780b005002080f807803001075638185f010007d03d01d00e206601e60013c08203e01e00e006002000f804f0008203e01e00e006002f011808001d1e01d80bc04001f00b002f1a02d813c04101fe34057027808203faaa0fe04e01f80395541fc09e03f007aaa838013c06000f5d004c0062aa82b813002e00c76a2d381680ac054aaa0fe04c01f803174013c01eba009c00e5d02d3808ae916a4045748b4e09e011007bfc1fa0f40708370177fc0f806702b80fc07803881bfb585f81fc0f804001f40e203b01b80bee008003881b80ca0500184600f2061010006402c008b802000f207103701400600298f017807c02000f804ec008003081700b004f010702357817c0a804f00fc780c204f01f008003e01a00747807c02000f804c01d7804001f40f206802b80e358197438a0cc0646ae0e28397fc1ae0be05c02dc16409901b6f82d815c04101fde010007d03c81a00b00388e017004001d00d0032000e106e03601920a0048c600f205501b808003e019c002c010407c03000e8064011fe0fd06082f81700b00507403811abc2fc08003f81b80c805e02a00f80776004001840aa05002280837601840be05400feaf07f01c40de064017eaf07f01c40de064027f5638183981c8066032702357871023c06102d015004001f0075e02300b704001e40b0037010006401180080034010407c03c01800a404c024c003f81c40ce05e028010407c03001050410007103701840bc04d02280c00417808c02dc100079034016006e02000cf0235784600c205a01b807c032014,0x1569150514a1146213e41367131012b91262121611f3117710f7107a0ffd0fa60f670f280ee90eaa0e6b0e460e070dc80d890d640d3f0d1a0cf50cb60c6d0c0a0b8a0b330adc0a780a2e09d7098b092708dd08860847082207bf0783072c06e2068b063405d1057b04e1048a044b03ff03b3036702e7026901ec016f00f100730000))) else (if page < 16 then (0x17e04001fc0f205e02780dc05fac42c00f804001840bc05001000772f87140839e0cd050024411808804277034017c0b00578280122084c904882281135541f80a803e00a34019e0b00500244118084aaa0fc04f01f003d748aaa0f004c01c003155415009801400631b15541e00ae03800bab813c07f030817c0a802ec505482441140899f048823c1090007f83f41ea0cf05f02de000ff072035019e0be05be803341520a004882381199e0910478212bf15540255e09104782122810c084f0068030015c0a8050024411c088bc01f40f207102c0124083ac4ba009e042013c01e004d6217e06a02000fe07903701900bc05401f7c02b813807803081740ac0540175c0100071035813c09a030b002000c205e02c014003bf40ee07603ac19e0cd0555d008e027813809802e0104077d00dda07103501a4053c408f01840b601f00cdd208e0278138098030816c07602000f71026c06903380f80700168e013407602000f8074029abc1c006a03301900c1c507803941580a802080c65c03e01800bc04600ebc02000f2073034010781071419c0cc030817c03fc40a001040780300107030b803f81e006c034010405f8d02500a8034010406e02f01276a35781c80e206d03300b77816e0a004f826811dd80c105802b41540a4bf01fc0f407903b01b808203ed621c403e81e00c0020be02000fa07103281700791c030816c07602000e80323007902480dc04001f00c80238183c00e1c408003fc1fa0de06bfe83d01b00d506683241294104001e40e206701b80c0053c0c0e406a0330193b51abcaa812e03901b80c803e01d80c005e00e002460092037010007c0320149e04902080ec06e01f00e8067e81e40e206102480e004001dd6065d0e283978814104001e40c205501e00e004001dc005f81840aa041,0x14ad144913d613b1135b12f812c9128a123411f511a9116a111e10c8108c105d10060faf0f590f2a0f050ed60eb40e440ded0d940d070c970c400be90b930b2d0ae10a970a1709c00969091d08c6087c083207d9078f072906c3066a062105d80574052804d1047a041603f103a7035102ed02ae020701b0014e00ec00ba003c0000) else (if page < 17 then (0x10007f83f41dc0e406f02f816f55038812e04281b806002f0075c01e00710370184092041014f102fc11e04001fc0b602000ff102fc12e04001fc0ce030017eec0e205040c205a00f8074035c40bc01e40e205802080f8053c409b01e40ae038013007ee0080038819c09e0490184f02600f206102d016403d7c03e81d00e206102681063806102a80f004001d00d5e010007f03c81840aa0378c018409203700f806400bbc0bb05b828013e08e04271507f03c019c06f03200bf8808003c8194082030014df00fa074038813408201de201fc0f206502080800297c03e81d00e205c0268107c013c07003501980c801eac04c01a80cc06401600638811e017808003e019005c780fe06101d807c03a016bc01e40ec07103281073c19a0a0048822c1112803881940820290136af07001e40b405900ceaf07f01840be054027c700b803b00f80740332802480dc05e02d014fe836c14009f04e8252f807d03c81b00b6041d5e0fc03881b40cc02d8e01840b603b00e80678812e03881ac05e029bc01f40f206102b80df8812e038819c05e02de820f007001c00c1cfc1fc0f803f01e2aa83e01e00780387e836c13e09d04cf3f07c03c00f0070e820f804f01e003d5541e009e038007aaa83c013807000e55507803800e0060d5e0e00398182000e106f03601a009ded61c407f03f004174005a025009002800d7804001e40ec06d03280e2fc155038809101280178812e037013c06002f003f403601a00cf06482a4114084bc04a010007903380dc060029ba055509d04780b603e01e00ec04001f00b7102f011804001e40d00610100066300610248080032016003f403601a00cf064826410fc80dc067833018a0bb056828013a091fd07d03941b80cd05e7e83801b00d506683241800a104f6b10e20204082020,0x14b1144d13e71383131f12bb125511f1119a114310ed1096103f0fe80f910f3b0ee20e8b0e340ddd0d860d300cda0c830c2c0be20b990b4f0b030ab70a6d0a2309da0990094408fa08b00866081c07dd079e075f072306e406a50666062705e805b6056c052d04e1048a043e03e7038403200293022201cb017500f800af003f0000) else (0x35887102820f003e81e40a8041e200f7880fd07082f015a09d048df810007f03d01e40e203e01b80bf880ad0548246e9035412a01c00c7101e80b8052027813809b04b82123c03e01d808003e01d00b003b0010004101e00dc03e01900a0023f01f00e004081c4083ac43880fe07e03e01e1c404e8264123b40d906482678181f40f606603200efa01bb438812e03c81dc0dc06401800bf8812e03700c005e02d0137f83f41e80ec06e02f0177740aa81c408c016007002f010006402c00f8f02ec07c03b01780ac04e02000f805b880c004001e40b00410138080033ac4cba170066032010007903881b80c804f0186340a082d815c0a804201b809e03e01c00c32f18d81740ae04f010407f8d81bc0d405b02b814008e042010407f7004001e40e206e02781240617004001c40dc04f0248104053bb41f00f00700204083cfc1f80f807802040837007e03e01e00c805702000f004f01800bae80278138098040010407c03801b80c0040008ed46ed0780380102041ba009e04c00dc02fc20c904c82581231e02d813c06e02000f802e8208003a01c40d806803281400610007d03a01c40d006102680f0061abc2f00e004001e40e206a03201800b405601bde010007f03c815406e019d6217807c02000e8071035019006fda8dda0f003876a35783c00e1ac438814103e81e40e2064e046af0bc058010007f03c81840b005601b808003b7003c81c40dc06102480c25c0cf028813c07c030017809ae8046013809801c008002c008ed4741357ea033c1760b7050027c1097c04001f40f205f02d80f0077ac438817e09702dc10007f038819006002fe046af2aa04780c205401b80bc04001f0026002000f205702080f80780370100067ab1c0c25c07103200ec06e030017803b0010006102f013c09204101f00f00337808c02dc10007902c00dc04a02000ce001fc0f206e02f01040780370107e83ec1ee0e606f036c14009f0475540e20504078030017808003e004e202b80fe079027810406002f0076002000d004101d80dc05e0290047102fc11e03f81c40bc027010007efc08003f81e40bc05b01d80df58871028207d03c81c40a8041b001e40e206102d81600a0020,0x191218ac1896183f17ce179e175f16ee168a161a15d115851555152614da145a140313ad132012a212311197110a10b110310fcd0f690f1d0ed10e460dac0d600d210ce50c8e0c1d0bad0b130abc0a490a1709e5098c08e5088e082a07c4079f074906e5065805cb054e04ce045103d3036302f30280020f019f012e00ca00640000)))) else (if page < 21 then (if page < 19 then (0xcc05802b014009c04c824411c08a04265d0e283501980c804201a80cdd00dda55409701b80c803e01d80c005e00e0027e83841bc0d70680264123ac42e008003c81c40dc06402800c005b7e41fc0ae03881bc0c9ac41fc0710378193a01bb42f008003c81d80d406102480e2000ff07b03841ac0d405f02effc1c80d406783241220840277503241700b70548298148088d406782f814009f04c8213b584001fe0fd07d03e41dc0de056ff83e81ec0e406a033c17ddc0e406f03501a00cf064823809ddc0e406f035019e0c9048821009dc00ce05701c40de0640307e83b41cc0ade065d02aa81a80cc06480038419a0bb04e8247841ba0d6066eb03341760a004e8247841ac0bb0500274119e007203801680ac054009002800c004f906d0364133abc0e406a033019004400a0030012000e106f03501a00c90500277fc1c20df06a75639683d81dc0ea074039018c0a6e106f835013fc20df06a033f7c1ba0d404bf5703976a3a081cbfc1de0e4067fe83841ba0d6df06a033c13fb40d606a7503981c9c409d01b40d603e00d65f0e202000c205e028013c0820300107102e016009d02000e206b030816c0a003e01800838816009d02000f406102d814007c02a010710067da0e7fc407f83f41ec0e1e046af2e807102c009104001e40c205e0280083811abc180079030813c09a04101f00f004197c2c008003081780a004f0208083880ff07e83d419e0adeac6b10e205f82f008003f81e40e202000f80778419e0b00568264123d58e0617c04001f40f40790388198083d80c105802b414808cfd07d03d01b80cd05e02b6aa87101e00e005702000c003000fce80fa05b01f00ec05401fe204e80ba05b01f00aa5004901c00c0052023e204d80ec06702b811c07c038be02000fa07a03c81340797804001e40ec05802a80e3880c004001fc0e205e02080bf880ff07e83841bc09d,0x158c150f14a9140f13b9133912ed12ae122e11ca1167110410ae103b0fe50f750f050eaf0e800e340dea0dbb0d720d290cac0c7d0c0a0ba60b770b040ad50aa60a770a5f0a3a0a0b09dc09ad098b0969091f089f07fa076f075907410704066a05dd056a05200486043d03bd0374031e02ab0254020a01c0015c010500ae004a0000) else (if page < 20 then (0x6af0bc04a01f80f804001f00d406401b80c0053fa0bd02770235787102f817804001f40f206102a5f010007d03c81840b603baa8023e205e023008003c818404a02000cc001f20f60740394171c409d01fc0d602d00d6b10e201f40f20710370194061c08d5e07d03081740adc407703781a00cf063023b58871023c0e106001e408202000f8067fc1ce0e406d835019e0be05d82de000fd07d035417809db002000c205c02c014003fc50b003f01f00cc064030412208003081780a0020f006603200c2051027c001fa0f407803901b80cc05e02b358997438a0cc06402b813c07d03c81c40c205402800f00700300106b103f817c0a804fd6217e04001fc0f206e02a013c07c037e046c3070017c09e01f8e00f004001d00980338a0fe078033019007e0387141e00e006603200e0060ed60fc07c0204083bb41fc0f00700204083dac1fc0f804081079f83f81f00f00408107f81f00f0067020409c041e282bc12204eee05f02ec16e0b005782381099702740ba04f027007c03c01900ab2e02e813c04101feb10bf05e01fc0f007002000f206401f00de5806f03580f006002d0127703781820b0057828013e084d6214103e81e40c204101d80df8a04e018f403041520a404c8246fc03040e2041018eb1030817c0a801fed40cc03881b40cc02de204b823c07b01800bc04001f00775638185c010007103301900a003001780b75881e40e206a034eb12e81556f808003e81e40e206101e00b403bc40bf02000fe07902e816f5885c010007f03c81c40d40500180097b51abcba0555be01f40f407903080f003bda8aaa06a033019004400a0030013ab1c0c2f808003e81c40cc06101d80763c06101f007c0340160075f810007f039818407c01fb802000e2068032818409a030e205f810007f03c81c40d603ebc02000f20760308154071e00df06a03441980c8060827e000e106a034019e0c90500277fc1a80c1050027c13208e0427c83941c20c506082e013397438a0fe07c03c01ca0d4067020007c030,0x171b1681165f15df1588157014ff14b5146b140513b9136212e21272122811d1112c10e310720f970f580ed80e8c0e420deb0d940d550d090cca0c7e0c280bf80b950b220ae30a5609ff099c0936091308ca088b084c0800078f070206c3069e062d05d60556052404cd045a03da0383032c02c80264020d01aa014600e3008d0000) else (0x10207f020e362aa02b813c04f00780131a15502820ae05601b807c03b01b80c004001daa81c40940460070030014808003200aaa81c40a080e006002f014808003e01daa81c407c03c01c2078038010406002f016807ee9169c1f009e03c007ae915fc1f009803c0062e915541f009c03c0072e815541f80f003e01c35785c01fc0f807801c40c804f0248104053abc2e00f80660320100071037014009e04101800a7c01980b90570266000fd070837819e099048e802c013a0990488238109dac3880f407081f80f9e40c205e027812408203e01e00c0041da8dda023f206102f014009204101f00f0060020ba055507c03800f0060c6c0b6057027808203fed46af2e915541300188c012407002000c804f8a09f0275540a080f807603801800bc05a02000e80640291801c0080032014007801eaa050407603001680a804001d0034001840bc050024810407c03c0180080033d40cc065826f8a0ff07e83941c00d40608272f008003e81e40ec07101c00a72e83301900c502a81172f02e816c09e02080ffab1c0ccba1c5067033019007d03c81c40c806101c00c00418207f02080fefc04a01820be05b82c015e0aa04700e006002d0046af2e815f8aaa06a03301923805c01e008003a013d5e1c404001fc0c803801800bc054013d5e1c40b804e826c08003c81c40a003e01800b4027c40bc03f41c80dc06682000f2071033f56381871028208003e81e40e2030016c001e40ec07403881b80d005001c00c3fc1fa0f4073033417609de205c026c080038819c0a003e01c00c0027c507603041760b005782b411dac038a0e502acb00d803b01800bc05a00cd4066032018a0c105d02b815a0918003fc1dc0de06a02f81760b7eac7030bc03fc1ee0e405b82000f207103300e35887101fe07c0307c03dc1b20d406402638a0c105b828013e0990475fa2e883040e2041018e700f78817809402000f2071014805ef008003c81a00c205501c5e01000790398160071d00e046af0e205f02f008003e81e40c3c08d5e0e002f815003f0007f83b81c80de05f02ec16f740aaa007c685d00e2050413809102e816c082019,0x1865184317ea175016d0165015b6156a151e14d2148613f91352131612bf1269121d11a1117c110010b41068101c0fd20faf0f150ebe0e4b0dc10d920d2e0cca0c7e0c320b710b420a9b0a4209f8097808d1085307d3075607000675061105df0588051804b4041a03db0392033b02ef02da0276021f01d50155010900a500800000))) else (if page < 22 then (0xe106d833c1800bb05882b815a0a80500264122084e203f41c20c9056828013c09904882239f87101f00f0060020009204101f00c005e02900470836816e0a004c82581293209104502272e83f81f00f006703301900c005d82b809003e01e00ec06e029f0068033c1800ae0540280132091043f0835416e0a004c825b5787102820fc07c02000f807101800bc053da8d5e5540a081c40dc06a01f00e006002f0148098033800bc0568230100071033810407c03c01d80dc06002f014ea83141700a004c825b8019e0cc064031415a0a004f8270132091046821009fc5070035019e0cc06403001620ad050027c1380990488210083c5070035019e0cc064030015a0a004f82701320910440210083c5078038419e0c005f82b814009f04e026412c091047022f8a0f007282b815a0a004e8264123ce0d8068033c1920a90445d008c027813809802c00df57955438a0e006603200c1ca0c505802a4132091ba00c004f0260100061028013c09204101f00e006e02000ce782bc1520a004c8246aa833019004c0245550660260098018cba1c5066032000bc40a081f40f206101c008003a014e202000f207102080c005202000470235787102380fd06d02f013206102a009404001ddda1c40780380102041d625d00e204781c207902080800395501320910448018009c40a081d007002000f807400b5e08f01f80c005a02b00f807602000f807402dc40ae85041000790350180098041018008003e01d009f1028207903581800be05d02d01580a804e02601040357c03e81e40d806b02080ef8814107083000f2041018008c04001d00d00668208003881940a003c01c00c8060014f807b83c01d20e40647101fc0f803f01e003801800871023802000f807402800ce205041e00cc0380130041c40a083c01980700260080021c08d5e1c40a082000fa06102800e004001dc6c0b60540104073fe0e406a034019e0c9047013bb01800b405402000f807400b7e04001fc0f207103080dc05e01fba01c40488070031c407802b80e002e00e0060021dac38817e0ae03f81f006002e81500980410106af0e204e80fe05602a008c03bc08d5e17c0bc04702300c005b82000fa07902080f807603701900c004001d00ce5f2e907102820fe07e83e01c20c804e02600b204101076b0bc03f81f008003a016006fc20da06c83278a0f9070830013e09ded61c40bc03f41c208003c81d00d0038e203e01e00e005702000f0060018007f7683f01e00e004081077687101c00910408107880c004001fc0f2058020808003e019ba055507803200e0048,0x1d741cd01c521bab1b551b261a5819db1992190518511793174a169915cd1501144213d1137b132212c9128011bf1176113710f810b910480fd70f300ee40e710e250dc10d290c770bc50b6e0ad60a580a0f09ab095408fd0899080c07cd076a07090698065905f5055b04f503f3033f02d902aa026001e00162011600ca004c0000) else (if page < 23 then (0x1c5066032015c0a804f010407e028dda1c5078038019e0af04f82040831e030813c07c02f010007c0351c02680ec04001f00e80663c04f01f00ec06e02f010007c03a019cba1c507801bc09e02f8003fc1c80d406782ec16f04043abcba217809704a01c00ae05402000f2071030010407c03b01b80c3c01c20cf06002b81580a00488230109d00dda1c409701e40ee06d03200c005fdac38817807082dc1520a004c824410a08003c80e3b587102f00f807082000e206802c0124071fe0fd070833c132091ba61c40a082dc15a09104001e40e2030ed66b10e205041c20b704001e40e203e01800a75887102820b704001e40e203001780a758871028208003e81e40e205801c76b0bf03841b80d8068028010007902780dc05fcfc1f40f8078035417809d04081071b174425c12c094034015c0ac054028012203e01d80dc06002df8070835019e0c905d82e01640a90500274122085e7e1c407c03c01c20d404e8204083dacd5e1c40bf05e02e00f807803841000760278124070030017f5638185c01000710340134092030017e202a413a091042eb10e205041c20d005002000f207102080f806002d8003841a00cf062828013a099027f803841a00c506002b81580a004e826412208e04200c3c01a00c005702b01400910470233fc1bc0cf057828013e084018eb10e205041fe0e103881935787102820e004001b40cc064030010406002f016e802a414009104702332f850419c08002f0150083e00e506283001700b605702b01520a404300c38a0e1068030015e0ac050027c138099048e890bc05c02500f807803381980b704000dc060029cbe17007c03c01980c8040013c061cfc1f40f807a03c01c20d505e0204083ac438814107f83c01c208002a01072f85041f00f006402000a004f01e00e006403000a73f2e907101f00f0060026010004f024810406002f014802b2e04b81740b605702b015004f01f00c3ab07141e00cc06401fc0de04fe203a01c80d0066032418c091043f6b0e205041fc0f804001b807c030017809b8185f01f808003c81b00cc06401e00ef880e807203601a80d0066032418dd00d5068032418c088ba01c406002440440170050013b5871026c0fe07c00f804c016ed41c4097047810007103601980c806102e815007003001780a003e01d00800280095f806e01f00b80280097403880e102a80563c0e106e03401920b804c824407c03b010007c03b1c030816c07602000e8016e8071028203e01800bc04001f00700125004902080dc05e0290127101fe0fd07082b7781a80c105d828013e08e0426ed07c03c01c007002c8127841920b80500264128091d121c407c03c019c08003e8190092030,0x1ead1e3c1dc91d651d0e1c901c441bed1bd91afe1a811a01195a18cd18841804176a16ea167715dd156a149c13f8138512b7123711fb115410e310320fc20f5f0f060e5f0e160dbd0d260c9b0bf40b810b010a8e09e7092608a6084007cf074206c20651060805a2053c042d03e103a202fd02a6022601cf0192012f00d600800000) else (0x1c507803a81cc0e106a03381980c806082e015c09e03f010407fc5078027812204101f00c3e41e00ea07303801900c506082e0082030e283c018009e0488106fc07141ca0e106002b01500a004c824410007102080f8061c20cf05782b4132091e283c01c20cf04882040838d01800ae04f02000e204f02080f8060026dda0f0072838018a0b704081078a0f00570244082031e283801980c806002d815c0a804202000e204101f00c38a0f00720244083a00c105682801320910477f03e01e00e004081072e87141c00cc064030010007102080f8061abc1fc0f0066032018008003881840bc04f026011408203e0186af07003301900c004001c40c8060027810407c03c01800a7801980c806002e01520a404402000e204f02080f806002f016803b8a0f004c02440837c0b605802bc15008e046822fb598d038a0ff070830415e0a004f024411c08003c81c40dc04101f80e00619701fe0e106082c014009e02080ff5785c01fc0cc06402000fc071027811406002dbf00ec057829012202c00e75638199742e00cc06402000fa071032013c0617004001f40e206e0278134061dac1c20de06802800f8078c681c509703c01980c805701c009e03e01d80c32e07141800ba05702b0100071037013c0820380187f83f41c80e106a033c17ddac38a0ff06a030417c0bb05b81f80f9cfc38a0fe07803841a80c105002441020410187141c20cf06082440831e02f013c07c02f010007c035c507f03c00e006f02780bfb583f81f00c0037017808203c01bf141fc0f007003301900c004001c008203e01873f0be03f01f00f004001e80e005c01e6340a082d815c0a804201c409e03e01c00c32e87141e00e5060010407c030014ff835019e0bb050027c109fe0e106a834018a0a0,0x1449137d1326129c12521191114810f110640ffe0fb40f020ec50e6f0e260d990ccb0c0a0b320af50a92099d092a08900837079d073906e00646059f054904c9042f03e50381032a02b7021f019f0112009f00490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1514 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11172 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000001044200105102010040004000000040000000000000028000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11173 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11173 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11173 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11173 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11173 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11173 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11173 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11173 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11173 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11173 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11173 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11173 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11173 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11173 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11173 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11173 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11173 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11173 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11173 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11173 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11173 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11173 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11173 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 42, refAt (1472+i.val)<11173 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1514) : refAt i<11173 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11173, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1514) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11173, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1514
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4785df8011e068e004783d28011e10c6004785cd8011e15be004785728011e15c6004785738011e15ee004781c9813d2005b020f0016c0844005b0bbd0016c05e4005b01770016c2ebc005b00430016c053c005b04170016c25a4005b01e30016c2dc4005b03e10016c03ec005b005d0016c0f94005b03e30016c0114005b0bb70016c2944005b05af0016c03c4005b03f70016c299c005b03bf0016c0eec005b072b0016c07dc005b01330016c2b5c005b01650016c13ec005b05b90016c0764005b05f70016c122c005b0bb10016c229c005b057f0016c16cc005b006d0016c00b4008f0b830023c2ed4008f0ba70023c1c1c0f6d00458107801160422004585de8011602f2004580bb80116175e0045802180116029e0045820b8011612d2004580f180116126e004585288011607c6004581f28011603ee004585b8801160316004585e38011607c20045807d80116008a004780238012607f6004985c2801260e5a0049825380126094200498321801260cb6004985ba801260be2004985d18012611ae0b9e8023c0844008f0baf0023c2ef4008f03e50023c083c008f01790023c010c008f01770023c105c008f09370023c062c008f00450023c053c008f09690023c078c008f0b710023c2f1c008f03e10023c0174008f0a510023c0f8c008f03f70023c16bc008f05b70023c0d1c008f0b850023c011c00930b9d0024c16cc00930b830024c228400930b8f046a4011e07ee004781088011e175e004785de8011e07ca004781078011e02f2004780218011e02ee0047820b8011e126e004780c58011e008a004782db8011e068e004780a78011e15e6004783ea8011e12d2004780f18011e16e2004785e38011e07c2004783f18011e14a2004785e58011e170e0047856f8011e02920ae08022c299c008b07e30022c053c008b03bf0022c2b5c008b01650022c2cf4008b0b470022c1324008b038f0022c0e34008b07a5059c4010e0422004385de8010e077e004381de8010e0776004381078010e02ee004380bc8010e07c6004381f28010e03ee004385d78010e0ff6004381fe8010e07f2004385b88010e179a004380a98010e0756004384d88010e0086004580f08011613660045802380116009a004585e0801160f6a00458109801160fae004581da80116177600458512801160ad200458265801161306004582a580116008a004981fb8012607f60049821b80126148200498566801260e5a00498250801260cb6004984b9801260be20049850980126083200498206801260e9e004983a6801260f9e00498059801260cf20049808f81f32008b0bcd0022c2ebc008b03ab0022c0844008b0bbd0022c0efc008b03bb0022c26c4008b00430022c1ed4008b03b50022c2f04008b03e50022c083c008b09b30022c084c008b03e30022c054c008b01790022c1f5c008b0bbb0022c132c008b054b0022c0ef4008b01e10022c1e8c008b01db0022c2454008b01c70022c15a4008b0a250022c0774008b004b0022c0134008b00470022c1cac008b01f70022c2dc4008b03f30022c26bc008b0ba50022c1d3c008b07970022c196c008b09d10022c17cc008b07850022c288c008b00b30022c24fc008b05b30022c108c008b0b270022c0074008b07190022c0474008b01210022c143c008b033d04df4010e0422004385de8010e077e004385d78010e0776004385e68010e1362004381d58010e02a6004381078010e02ee004380bc8010e07c6004381f28010e03ee004381dc8010e076e004385b88010e17a2004380f18010e008a0043807f8010e179e00438021801261386004983eb8012602c60049810980126099600498531801260fee004981f380126148a004980248030e07ee00c381fd8030e0e5a00c382508030e0c8600c3832d8030e0c4a00c382f88030e083200c3851e8102a00930bcd0024c2ef4009303e50024c0f8c0093020f0024c0844009301770024c0efc00930baf0024c0eec009309b10024c2f44009300ff0024c0edc009303b90024c0eac00930bcf0024c010c009301630024c05e4009307d70024c270c009302130024c132c00930a630024c078c009301530024c1fdc009303e70024c2914009302010024c2eec0093097f0024c135c00930bad0024c0e44009304db0024c0714009300490061c01140187072b0061c2dc4018703f30061c16dc018705b90061c28e40187074f0061c03e4018700c30088c044402370797008dc273c023707af008dc277c13c101118534804460916011184668044600ea02e08021c0124008700430088c011402230a3b0088c078c022307fb0088c0ff4022302110088c083c02230b710088c234c02230a570088c1d7c02230b7f0088c0fec02230a410088c1cb4022304a10088c196c022306250088c17c4022304190088c103402230b970088c0354022303830088c276c022308b90088c01ec022305bd020e403fe179a00ff85e8803fe009200ff8022803fe147600ff80f1803fe175e00ff81d5803fe02a600ff8107803fe042200ff85de803fe02ee00ff80bc803fe07c600ff81f2803fe03ee00ff81dc803fe076e00ff83fd803fe130600ff85c9803fe17a600ff84e1803fe02c600ff83b0803fe07f600ff8520803fe0e5a00ff8250803fe0c8600ff832d803fe0be200ff823b803fe083200ff8206803fe11ae00ff838d803fe0a9600ff8088803fe023600ff8205803fe073a00ff81d6803fe070600ff851f803fe086e00ff82bc803fe096a00ff8394803fe0d0e00ff84be803fe01fe05aa83b0c2f340ec30bbd03b0c0edc0ec303b903b0c0f940ec303e303b0c083c0ec3021103b0c05dc0ec30baf03b0c0eac0ec30bd103b0c2e4c0ec30bd303b0c058c0ec3017903b0c1f5c0ec3098303b0c054c0ec301f703b0c1d84137b09bd04e0c1cb4138304a104e0c190c138305f104e0c10641383065b04e0c28ec138305f104e0c1034138309c304e0c01241383004504e0c11dc175509bd80f1826f6137a09c185d48270607ce09c085e9c28ec17a5) (ReplayFast.packedGroup 3 0x1770016c010c005b014f0016c105c005b09690016c078c005b09370016c1f8c005b0a510016c1cac005b045d0016c0eec005b03e30016c0edc005b0b710016c03c4005b002d0023c0834008f0a870023c272c008f08c30023c232c008f0bc30023c04bc008f0b830023c0fac008f09f30023c16c4008f0ad90023c12a4008f094f0023c223c008f01bf0023c0d14008f03490023c20b4008f09670023c013c008f0a7b03a6400b60086002d8528800b60b5e002d8078800b607ee002d8022800b6041e002d8108800b6177a002d80bc800b602ee002d85d7800b6029e002d820b800b612d2002d80f1800b6126e002d83f1800b6077e002d81de800b607c6002d81f2800b6176e002d80168011e0b6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65b0023c273c008f07850023c011c009309cb0024c2f0c00930b830024c16c4009305b30024c0d140093077f0024c017417390047820b8011e14a2004785b88011e07c2004785c58011e00ba004785c18011e173a05b28016c0fdc005b03f30016c16bc005b00450016c2ebc005b0bbd0016c0f94005b0a670016c083c005b02110016c05e4005b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2110016c2ef4005b01790016c05dc005b0baf0016c010c005b014f0016c105c005b09690016c078c005b0a510016c1cac005b045d0016c0f8c005b03e50016c00b4008f) (ReplayFast.packedGroup 0 0x5b00450016c083c005b))))))
def a0 : List (Nat × Nat) := [(22,0x31a07141e00c00570244082030), (33,0x1c50780278122041), (34,0xe283c01c20c00570244082030)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb710059c00b4016708fd0059c1eb4016701230059c043c016700fb0059c0174016700570059c103c016703450059c1984016704a50059c162c016704150059c104c016704110059c196c016708af0059c1014016704010059c1074016703fd0059c0fe40167043d0059c0fd401670b510059c00dc016700390059c15fc016705f70059c00bc0167003d0059c10ec01670b2b0059c0f7c016708f701264014607e6005181ff80146080600518016801460ac6005185b88014611fa005183d680146021e0051807d8014600b200518330801460822005182078014600a200b3847b802ce161200b380598030e01e200c380738030e0b8600c3821e8030e118e00c3821c8030e07fa00c383428030e13fe00c382008030e160205c08059c07d401670b710059c23f4016707ad0059c03ec0167006d0059c101401670a190059c2d04016709ef03cf401b60802006d820e801b607fa006d8466801b607f204388028c0fcc00a301f50028c2dc400a308fd0028c1eb400a300fb0028c014400db05c30036c10f400db043b0036c0ff400db04010036c170400db04050036c21bc00db04a10036c190c00db06ff050c4014603ea005185b88014611fa005183d68014601f6005182528014601e20051802780146080a0051850c801461682005184f781e7a009f00f10027c0ffc009f04030027c2dc4009f04010027c1074009f03fd0027c01cc009f086f0027c1a04009f03f90027c1cfc009f05170027c1064009f043b0027c036c0bfd004d820a80136041a004d84e3801361192004d81d980136036e004d80268013e07920b308026c2494009b09490026c1e54009b0a170026c24e40a09004b81f98012e07fe004b82018012e08ba004b83028012e16e2004b80168012e11fa004b83d68012e0246004b80878012e01f6004b82078012e068a004b83308012e1666004b81fe8012e087a004b802580136009a004f832d8013e115e004f83578013e1056004f82028013e01fa004f85a881072009b03f30026c00b4009b06610026c2dc4009b08fd0026c1eb4009b00fb0026c2ccc009b03fd0026c10f4009b004b0026c0fe4009b05630026c048c009b010f0026c0174009b040f0026c0d14009b04a50026c162c009b04150026c104c009b00f10026c0134009f043b0027c23dc009f04390027c233415e9004d80788013607fe004d8201801360826004d820880136081e004d8245801360bee004d82de80136084a004d801b80136083a004d82508013616a205f08025c0ffc009704030025c1174009706050025c2dc40097002d0025c23f4009707ad0025c048c009701190025c043c009700fb0025c01740097040f0025c0d14009706610025c1294009704150025c104c009704110025c072c0097004b0026c2aa4009b065b0026c22bc009b082b0026c1014009b041d0026c2d44009b02050026c00dc009b09250026c15fc009b06a10026c00fc120d004b80168012e0cc2004b85b88012e11fa004b83d68012e01f6004b85998012e07fa004b81fc8012e07fe004b82b18012e021e004b802c8012e0822004b82078012e01e2004b8025801360876004d847b801360872004d846680136166a041c8025c03c4009700fb0025c016c009704130025c122c009704630025c2d040849004782098011e081e004783ab8011e0e9e004783a68011e003a05768022c104c008b040f0022c1d5c008b074f0022c1e240e99004381fb8010e0b5e004381f98010e0eae004383a78010e16ee074c8016c083c005b02110016c2ebc005b0bbd0016c0edc005b03b90016c0f94005b03e30016c05e4005b01770016c010c005b0a510016c053c005b07e30016c00b4008b02130022c2614008b03e70022c011c008b0bc100224011e02c6004780b88011e136e004784c481fda008b020f0022c0844008b0bbd0022c05e4008b00430022c1f8c008b01770022c2ebc008b014f0022c00b4008b09850022c2854008b0a510022c084c008b03bf0022c0eec008b09b10022c0eac008b072b0022c1174008b03e30022c0ee4008b03b70022c1fec008b03fd0022c0114008f0bcf0023c272c008f00470024c1c9c11a1004785088011e0ff6004781fe8011e154a004783958011e08ba004782048011e041e004781088011e02ee004780bc8011e03ee004785b88011e1302004780288011e07f6004782d78011e10c208d48022c010c008b0a510022c083c008b02110022c00b4008b02130022c2844008b07fb0022c0ff4008b0baf0022c053c008b0bbd0022c05e4008b07e30022c2854008b03bf0022c0eec008b09b10022c2a94008b01770022c2614008b03ab0022c1cac008b045d0022c1814008b03e30022c0f94008b0b710022c260c008b09450022c2e54008b0b070022c2344008b00510022c287c008b09810022c01741651002d85d7800b60086002d80a7800b614a2002d8108800b6177a002d81df800b6077a002d8107800b602ee002d80bc800b607c6002d81f2800b6082e002d849b800b6005a004580f08011617820045856b801161686004583da80116008a004782b48011e15c6004785738011e15ee004780ae813d2005b020f0016c0844005b0bbd0016c05e4005b01770016c2ebc005b00430016c053c005b04170016c25a4005b01e30016c2944005b072b0016c1174005b03e30016c0f94005b01f70016c2dc4005b002d0023c077c008f0ad30023c05cc008f00450023c2df4008f03e10023c2e2c008f00c50023c2edc008f07110023c0fec008f077b0023c0fdc008f03490023c16dc008f0bb30023c277c008f07170023c211c008f070505da40116082e0045849b80116029e00458528801160422004580c58011617920045859b80116072a004585468011616920045827f8011612f200458420824d2005b020f0016c0844005b0bbd0016c05e4005b01770016c2ebc005b00430016c053c005b04170016c25a4005b01e30016c0f8c005b03e50016c0114005b002d0023c0fec008f072d0023c196c008f06250023c04bc176d) (ReplayFast.packedGroup 3 0x6b8206801ae0832006b85b0801ae171a006b84c6801ae1116006b84eb801ae0d32006b8119801ae00d600e784ce811aa018703f30061c2dc4018708fd0061c1eb4018700fb0061c030c01cf05c30073c10f401cf043b0073c0ff401cf04010073c170401cf04050073c01cc01cf04a10073c190c01cf05f10073c12c401cf00ed02064030e16e200c3847e8030e0f5a00c380918030e01f600c3802e8030e081e00c381a28030e094a00c382c58030e082200c380788030e009e00c382028030e094200c382f88030e081a00c3820c8030e171a00c384c68030e111600c384eb8030e01fa00c3844e8030e134a00c380358030e07160a2a8059c0fcc016703ff0059c100c0167045d0059c18140167))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x510035c030c00d708f70035c01ac01cf05c30073c10f401cf04390073c0ff401cf05c10073c233401cf0a6b0073c03b401cf085f03a1401ae16e2006b847e801ae0f5a006b8091801ae01f6006b802b801ae081e006b81a2801ae094a006b82c5801ae1252006b820a801ae0826006b8208801ae01e2006b8036801ae080a006b8250801ae0be2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x570028c198400a304a50028c104c00a3040f0028c158c00a300430028c0fec00a303ff0028c100c00a3045d0028c181400a300470028c0fcc00a3004d0028c02cc00a3) (ReplayFast.packedGroup 0 0x28c2dc400a3002d0028c23f400a307ad0028c03ec00a3))))))
def a1 : List (Nat × Nat) := [(22,0xe283c0122041), (33,0x18d023c0ae04f027013004f01f00ec06e020), (34,0x2e8071013c09c04c013c092041), (35,0x2e8071023c09e04e026009e041), (36,0x63606a02d815c0a0047021008203f), (37,0x32e97441e00e1066032015c091040013c082030), (38,0xe7e1c407c03c01c20d00640260102041), (39,0x1a20cba5d10b803e01900ac04001c409e04101f00f006002f), (40,0xf007203841a00c80570278138098048813c082030), (54,0x1a20cba5d10b8032015008003881b809e041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff83cb803fe0cb600ff821a803fe13aa00ff8202803fe112a041c807cc104c01f30415007cc129401f30b71007cc23f401f307ad007cc015c01f3040f007cc230401f3074f007cc0f7c01f3003d007cc1d5c01f30051007cc03e401ff02bb007fc0b0401ff0075007fc02b401ff008f03b5403e6081e00f98460803e60e9e00f983ab803e616e200f9847e803e60f5a00f98087803e600a600f981a2803e6094a00f982c5803e600e600f982a9803e615aa00f981a1803e60b120a888028c103c00a303450028c129400a3058b0028c23f400a300130028c03c40d29004d802b8013600a6004d820980136081e004d81fb801360b5e004d81f9801360eae004d83a7801361182004d8009801360cda004d858680136015a004d8193801360cee004d82a980b9200370b71000dc00b4003708fd000dc1eb400370053000dc103c00370345000dc198400370155000dc054400370143000dc0144003700e7000dc013400370605000dc117400370403000dc0ffc003705ad000dc0fec003703f7000dc0fcc00370757000dc230400370adb000dc22940037001b02a94039e03ea00e785b88039e005a00e7847e8039e0f5a00e780918039e021e00e7802e8039e081e00e781a28039e0cc200e782098039e082200e780358039e07f600e781ff8039e080600e7822e8039e0c0a00e780048039e07e600e78073803e60f2e00f9832d803e6105600f982f9803e6080a00f98218803e6127e00f98200803e6083a00f98211803e607fa00f9821e803e601da00f98357803e610ee00f9807e803e60df600f982ba803e6070a04a28076c196c01db04050076c100401db03fd0076c0fe401db06050076c00b401db06610076c20ac01db0b710076c23f401db07ad0076c046401db010f0076c017401db040f0076c0d1401db04150076c104401db076d0076c24ec01db01ad0076c281401db01c10076c1a8401db03830076c15d401db02050076c040401db04eb0076c081c01db05290076c187401db0b6b0076c10ec01db085f0076c23dc087100e780168039e03ea00e780358039e07f600e780048039e07e600e785b88039e11fa00e783d68039e021e00e782078039e068a00e783308039e01ce00ed8076803e60b8600f9821e803e607ea00f981fe803e6080200f982e0803e6080a00f98250803e611d600f982f8803e6152600f9820c803e601a60b668076c2dc401db002d0076c23f401db07ad0076c048c01db010f0076c017401db040f0076c0d1401db06610076c104401db00ed007cc128401f305f1007cc106401f3040d007cc03f401f30551044e403b607e600ed81ff803b6080600ed822e803b60c0a00ed85b8803b6005a00ed847e803b60f5a00ed802c803b6081e00ed81a2803b60cc200ed8252803b60b1600ed8202803b6080200ed820e803b607fa00ed81fc803b607ea00ed8071803b6087600ed847b803b60c5e00ed821c803b615f600ed806b803b60b0a00ed82be803b6000e00ed84ba803b60d5600ed8591803b614aa088c8071c100c01c70b710071c23f401c707ad0071c048c01c7010f0071c017401c7005b0071c103c01c703450071c129401c704130071c104401c704630071c20d401c709750071c238401c700670071c00dc01c701ff0071c038c01db00db0076c20f401db04250076c17fc01db09fd0076c069401db04190076c103401db05750076c23e401db02030076c081c09d100e780168039e03ea00e780358039e07f600e780048039e07e600e785b88039e11fa00e783d68039e018600e782028039e080200e781fe8039e087a00e780168039e16e200e7847e8039e0f5a00e780618039e080a00e782008039e07fa00e781fc8039e07ea00e780fa8039e00d600e781fd8039e083a00e780048039e07fe00e782018039e08ba00e783028039e00be00e7802e8039e00b200e7802b8039e00aa00e782078039e068a00e783308039e094a00e782c58039e082a00e782098039e016600e7847b8039e075e00e785848039e0c5e00e783238039e087200e785778039e15f600e7806b8039e121600e782c28039e0dba00e782be8039e000e00e783a48039e067e00e781a08039e0d5600e7824d8039e085a00e785568039e111a00e7800e8039e0b0600e7833a8039e038e00e783ec8039e08ce00e782cd8039e15d600e781ae81e3a018701f50061c04640187040f0061c0d14018708fd0061c2dc401870b2f0061c286401870b410061c1e7c01870b5d0061c0d7c0f3900b383b6802ce07fe00b38201802ce16e200b3847e802ce0f5a00b3808c802ce021e00b3802e802ce00b600b38207802ce068a00b3820a802ce082600b38208802ce080a00b38218802ce080200b3820e802ce127600b380d6802ce07fa00b38502802ce07f200b380e0802ce087600b38231802ce106a00b3841e802ce00ce00b38074802ce0bfe00b3820c802ce081600b38069802ce164200b3841f802ce0fa200b38397802ce0112059a8033c2dc400cf08fd0033c1eb400cf00fb0033c103c00cf03450033c129400cf058b0033c146400cf006703494002616e20009847e800260f5a0009802b8002600a60009802a80026081e000981a280026094a00098209800260eae000983a7800260e9a00098462800261182000983e18002615b6000982e880026001200b381af802ce06ca00b381b3802ce083a00b382f58101200d70b710035c00b400d708fd0035c1eb400d700570035c014c00d700550035c103c00d703450035c198400d704a50035c104c00d701cb0035c0fdc00d705af0035c0fcc00d707570035c1d3c00d7074d0035c231400d708c10035c1f0c00d70adb0035c130c00d708530035c2de400d708f10035c174400d7001d0035c0c4c00d70a010035c002400d7035f0035c12bc00d703650035c16b400d70a810035c100c00d7059b0035c266c00d7069b0035c106400d7074b0035c2ae400d703f10035c1f6400d7035d0035c2aec00d7093f0035c11c400d706290035c28b400d705330035c02dc08b1) (ReplayFast.packedGroup 3 0x661007fc24a401ff00ff0088c10f4022303fd0088c1004022305c10088c1014022300730088c189402230b2d0088c24bc0223033f0088c1de40cc500ff85b8803fe11fa00ff83d6803fe01f600ff8330803fe094a00ff8078803fe01fe01118340804460832011182f88044609420111820280446009e0111847b801b201ff00f1007fc198401ff05c1007fc107401ff03fd007fc101401ff03f9007fc128401ff0625007fc17c401ff0075007fc0f5c01ff0419007fc1cfc01ff00d5007fc25dc01ff0439007fc23dc087500f985b8803e6094a00f98207803e6068a00f9847e803e60f5a00f98026803e607f600f981ff803e6080600f9822e803e605fe00f982c5803e60eae00f983a7803e601f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d833080136094a004d849480136009a00f981fd803e607fe00f98201803e608ba00f98302803e601f20111807f804460f2e0111832d8044610560111821a80446080a0111820e8044600e2011185828044614b60111824f804460bca011181118044613ea0778807fc0fcc01ff0b71007fc00b401ff08fd007fc1eb401ff040f007fc0d1401ff) (ReplayFast.packedGroup 1 0x13616e2004d80168013611fa004d83d680136021e004d80628013600a6004d820780136068a))))
def a2 : List (Nat × Nat) := [(4,0xcba5d00e2032013c09c04c0200082030), (13,0x1e00e4070832015c0a104f0244082030), (38,0x3c01c00c80570278130091040013c082030), (40,0x1c404001c409e04101800bc05401f), (51,0xe202000e206e0360124082030), (53,0x634078032015c09e04e02601220800300138082030), (89,0x3581974ba21c407f83e01c80e106402b0100071027010406002f), (97,0x6b10e205041fe0f007082000e2041), (113,0x3581a1cbf21c407f03e01c20ae04001c409c04902080c005e02d), (115,0xf007203841900ae04f02701300910400138082030), (118,0x1d00dda5d107f83c01c80e10678244100070024810406002f), (127,0x32e97441e00e006402b8122080038813c082030)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11f82478047e0b3e011f808f8053e0b5a014f803d8053e0286014f820c8053e0be2014f80a48053e0b6a014f80ae8053e029e0163839c8058e0df2016382e88058e0abe016380078058e01360163804a8058e0c0e016383748058e157e0b1a80a7c00b4029f05af00a7c19dc029f007b00a7c0574029f066100a7c1064029f041300a7c0074029f040f00a7c2dc4029f08fd00a7c1eb4029f005700a7c1294029f059f00a7c0154029f048f00a7c0d14029f058b00a7c1054029f041100a7c07cc029f071500a7c0294029f00af00a7c1814029f0a5d00a7c1d4c029f083100a7c0fc4029f076d00a7c24ec029f0a0500a7c140c029f01bd00a7c0824029f04eb00a7c06cc029f093300a7c07f4029f014f00b1c03ac02a5015d81fb8057616e2015d847e805760f5a015d807d8057600b6015d802c805760826015d82078057608c6015d8067805760ee2015d82dc8057611ee07a880a9c23f402a706a500a9c1bac02a707d900a9c2afc1119014f803d8053e07ee014f85b88053e11fa014f83d68053e01f6014f80308053e094a014f82c58053e0826014f82ae8053e0c9e014f839f8053e0b6e014f82368053e11ee014f831580fa20293041300a4c00740293040f00a4c2dc4029308fd00a4c1eb40293005700a4c12940293059f00a4c01540293048f00a4c162c029306bd00a4c166c0293009502af4050e00f60143836a8050e153e014383c38050e01a6014380458050e1152014381be8050e0406014381c28050e0796014384408050e097e014384f18050e01d2014380ff8050e03e2014382f78050e081a014382058050e13fa08de808fc00b4023f0413008fc0074023f040f008fc2dc4023f08fd008fc1eb4023f0057008fc1294023f05af008fc19dc023f059f008fc0154023f048f008fc1984023f0403008fc047c0287041900a1c17c40287099b00a1c166c02870b0f044d4047e0806011f80168047e0826011f85b88047e11fa011f83d68047e00aa011f82d78047e0cee011f82478047e081e011f81a28047e094a011f82c58047e01ea011f84d68047e023e0430807ac16bc01eb03f7007ac2dc401eb08fd007ac1eb401eb010f007ac031401eb005d007ac016401eb0057007ac103c01eb0345007ac129401eb058b007ac104c01eb0411007ac1ce401eb06f9007ac174401eb0011007ac003c01eb0035007ac00e401eb0a0f007ac191c01eb0551007ac16dc01eb08f7007ac18ac01eb05b9007ac1bc401eb03d1007ac206c01eb055b007ac048401eb00f504914047e0b5e011f833b8047e0246011f82078047e153e011f82098047e00aa011f82478047e021e011f83308047e082a011f82088047e03e6011f835e8047e0be2011f82068047e0eda011f849d8047e140a011f82818047e037a011f82758047e040a011f80d98047e0aa2011f84998047e03fa011f80908047e01d6011f825f8047e0182011e8090c23f40243095b0090c1e3c0243088d0090c0df4157d011f81fb8047e01f6011f82098047e081e011f839d8047e07aa011f82db8047e018e011f847b8047e12b60a7a808ec2dc4023b08fd008ec1eb4023b010f008ec014c023b04a5008ec103c023b0111008ec16bc023b03fb008ec0ffc023b0403008ec046c023b078b008ec0d0c023b0329008ec1624023b02cf008ec1064023b007b008ec17c4023b06bd05244046e0b5e011b81fd8046e00ae011b80298046e094a011b82c58046e11fa011b82078046e16e2011b820e8046e0576011b81608046e080a011b83df8046e0d76011b844c817aa02230b710088c23f4022307ad0088c043c022300570088c014c0223040f0088c0d14022304a50088c19dc022307bf0088c1aec022300ff0088c100c022305ad0088c294c0223078b0088c01ec022308650088c0d0c02230a490088c2234022306d50088c02ac022307d90088c10640223075301f8403fe16e200ff847e803fe0f5a00ff8029803fe081e00ff833b803fe0d7600ff802b803fe0f7e00ff8038803fe083200ff82f8803fe133600ff8380803fe064e089a8038c2dc400e308fd0038c1eb400e3010f0038c017400e300530038c103c00e303450038c129400e3058b0038c104c00e308490038c226400e3080d0038c12fc00e30a0b0038c236400e3059b0038c033400e3093f0038c191c08f9004d85b880136005a004d847e801360f5a004d802e8013600ae004d833080136094a004d820a801360826004d820880136081e004d8026801c6041a00718542801c617720071822e801c60eda00718201801c607fe007181fd801c607ee007182d7801c607e6007183a7801c600260071837c801c603e600718502801c6040200718346801c6007a05128026c2dc4009b002d0026c23f4009b07ad0026c103c009b03450026c1984009b04a50026c013400e308e90038c01c401ff03f3007fc0fdc01ff03fb007fc0ffc01ff00ff0088c100c022307970088c196c0223045d0088c22bc022304050088c10d4022304190088c107402230a5f0088c02b4022305e50088c1e0c0469007185b8801c611fa007183d6801c6081e007181a2801c6094a007183a7801c60e9a00718088801c601e600718165801c6057a0071816a801c6015a007180388296a01e707970079c104401e7040f0079c015c01e704130079c007401e703df0079c00d401e700190079c017401e700130079c2dec01e7057f0079c2c3401e705e70079c1a3401e704350079c20cc01e700310079c2afc01e700f3008dc172c0237038b02e440446081e0111820880446094a011185b88044611fa011183d68044600ae011183a7804460826011183a680446003a011181ef8044600720111801a804460032011180878044601f6011180628044600aa011181a2804460b16011185e28044607f60111807c80446080a0111820e8044600e6011180888046e0236011d805680476091e011d82af8047614be07ca808dc158c02370a89008dc15440237095f04674044616f60676807cc189401f30075007cc02b40ff9) (ReplayFast.packedGroup 3 0x15d801c80576141e015d82fe805760aea015d814d805760686015d847b805760a1a015d82dc805760c5a090c80a7c19dc029f02cd00a7c24fc029f02bb00a7c2a24029f00d300a7c1174029f043500a7c043c029f041500a7c1044029f040f00a7c07cc029f06c300a7c0b4c029f076d00a7c24ec029f0a0500a7c140c029f01bd00a7c13ac029f020500a7c2ac4029f016b00a7c05b4029f0a1b00a7c1394029f079100a7c07b4029f06cb014d4047e005a011f82098047e0cc2011f808e8047e153a011f800e8047e16e2011f847e8047e0f5a011f80918047e021e011f807d8047e018a011f802b8047e00aa011f82078047e068a011f82528047e0b16011f820a8047e0822011f82d78047e0cee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14f85448053e1222014f82098053e003a014f80878053e00c2014f802c8053e00ae014f802a8053e11fa014f82088053e081e014f80a7805760ba2015d800c80576002e) (ReplayFast.packedGroup 0 0x14f833b8053e0c4a014f82028053e0802014f81fe8053e087a014f815d8053e0cc2))))
def a3 : List (Nat × Nat) := [(38,0x1e00e4070032015c09e048813c082030), (56,0x6af0e2038010007903881840b405402080c005e019), (121,0xba01c40a083c01c007002780f8070030017808003e01d), (122,0x1abcc685d00e202b812208003c81c40c205e02080c003e01d), (124,0xd6216007c0380100071027808003e01d), (127,0x35797403880f807002000e204101800bc03e019), (136,0x2e807101f00e006402000e204101800bc03e019), (141,0xe205041f00e006402b810004802080b803e019), (142,0x2e807101f00e006402b810007102080c003e019), (143,0xc685d007803901c00c80570244100071027010406001f), (144,0x7032e8071028206a0330190070030017808003e01d), (161,0xbf05e02e016005d82000f207103081580a804e02480e006e030017808003e01d), (164,0xe046af0e202000c205002080c003e01d), (167,0x1abc38814107803901c00cf064030015c0990488220100071030015007c038018008003e01d), (169,0x76a2bf071028207c03c01a80cc06402a00e006002f011008003e01d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a50057c1284015f01490057c10c4015f01dd0057c1064015f08a30057c0c04015f00930057c07ac015f07730057c1e04015f06bb0057c1de4015f05db0057c02bc03bf0aaf00efc1dc403bf041b00efc109c03bf04b300efc06dc03bf064f00efc259403bf01b302154024e07e6009381fb8024e07f6009381ff8024e0806009382078024e068a009385b88024e11fa009383d68024e01f6009380878024e034a009380ee8024e0942009382028024e0802009381fe8024e07f2009382188024e00f6009380a48024e08ba009383028024e124e009380628024e00c2009382528024e0b160093820a8024e08260093835e8024e1492009384818024e0a46009382af8024e155e0093803f8024e03e2009384f68024e0b360093820d8024e121a009380498077e13fa01df80db8077e005601df82128077e087601df848e8244a03bb007b00eec2dc403bb08fd00eec1eb403bb010f00eec103c03bb034500eec129403bb06d500eec296c03bb0387035e406960be201a580b88106202f303f300bcc0fdc02f303fb00bcc03ec02f3005d00bcc016c02f3066100bcc104c02f3041100bcc170402f3041d00bcc0ff402f3040500bcc0fe402f304a100bcc190c02f305f100bcc106402f30b5f00bcc10e402f308f700bcc0e9c02f3043b00bcc118c02f3083500bcc191402f3048300bcc1c3c02f3045f00bcc19a402f3015900bcc146402f301d700bcc07ec090d0139800d804e6009a013985b8804e6005a0139847e804e60f5a0139802b804e600a601398330804e6094a013982c5804e6082601398207804e60e9e0139809c805e60f2e017980b9805e6011a017982d7805e6057a0179816a805e607f601798045805e607fe01798201805e602ee0179854e805e60f7e0179835d805e61132059a80bbc031402ef005700bbc015402ef001d00bbc123c02ef059f00bbc1af402ef059b00bbc02540a41008d832d80236080a008d83cb8023616e2008d80168023611fa008d83d68023600ae008d80298023600aa008d8252802360826008d820780236011a017781fb805de07f6017781ff805de083a01778201805de08ba017782fa805de0be60177849f805de084601778304805de0e96017781f8805de0fb201778446805de10ca0177854e805de003a01778247805de161e017782cf8166a011b0b710046c00b4011b08fd0046c1eb4011b010f0046c015c011b00530046c103c011b03450046c1984011b04a50046c162c011b01790046c05dc011b05b50046c0694011b0a9d0046c0054011b08650046c023403bb085300eec1efc03bb06bb00eec294c03bb080b00eec223403bb082f00eec226403bb0a0b04a84069616e201a580168069611fa01a583d680696081e01a581a2806960cc201a580df80696105e01a5850180696081e01a585b88069611fa01a583d68069600ae01a5825280696082601a5800e806960b3e01a5802a80696091e01a5808780696018a01a581a280696082201a5804580696141601a5849f80696084601a580d2807760e7201dd837c807760a4201dd83ec80776001e01dd804a8077607e201dd8305807760612074a80d2c103c034b034500d2c2dc4034b08fd00d2c1eb4034b010f00d2c022c034b0a0b00d2c24fc034b042300d2c104c034b005500d2c123c034b071500d2c1824034b01a500eec1d2c03bb00bf00eec0fc4037901bf802d806fe00aa01bf847e806fe111a01bf853b806fe0dea01bf82db806fe11ee05b880dec0154037b08fd00dec104c037b0a3500dec15b4037b07d900dec0cac111901a5830280696081e01a581a28069616e201a5847e806960f5a01a5808780696011601a5850580696127e01a5821180696018a01a5825280696082a01a582088069614b601a584f18069603e601a5805780696013601a58357806960d4201a583b680696127601a580db8069609d601a5810280696036601a584b88069603fa093280bbc1e5c02ef0b7100bbc00b402ef08fd00bbc1eb402ef005300bbc103c02ef045d00bbc17d402ef05f300bbc24fc02ef042300bbc182402ef074b00bbc0fc402ef07d900bbc223402ef086500bbc205c02ef0177054e405e60f2e017985b8805e6005a0179847e805e60f5a0179802b805e600a601798330805e6094a017982c5805e6081e017982d6805e6150201798173805e6080601798446805e6102e017980bb805e6153a0179838f805e61132017983df8166a02ef005700bbc015402ef04a500bbc104c02ef040f00bbc2dc402ef001d00bbc1b9402ef0b0f00bbc167c0b35017383cb805ce16e201738016805ce11fa017383d6805ce00b201738209805ce081e01738488805ce086a01738172805ce059601738446805ce08ba01738201805ce07fe017381fd805ce07ee0173840b805ce161601738151805ce11ee01738315805ce056a01738550805ce0ca60a9c809cc2dc40273002d009cc23f4027307ad009cc043c027300fb009cc103c02730345009cc1984027304a5009cc162c0273011d009cc1d5c02730a9d009cc04e402e7011f00b9c0fec02e703ff00b9c100c02e7014f00b9c058c02e7016500b9c01ec02e7014900b9c17c402e7041900b8c01ec02e306d500b8c034c02e3008b00b8c22a402e3037d00b8c0e1402e303cb00b8c12fc02e3037b03c74059608260165800e80596081e0165802b805960b3e0165802a80596091e0165820e80596052601658202805960c76016582f580596161e016583cd805960bbe0165818e82c6a02c7041300b1c007402c7040f00b1c2dc402c708fd00b1c1eb402c7005700b1c129402c7059f00b1c015402c7048f00b1c0ffc02c7040300b1c048c02c7010f00b1c03ec02c700c500b1c0d1402c7041500b1c057402c7040500b1c107402c7007b00b1c050c02c7014900b1c10640be1015d82098057600aa015d82478057611fa015d84d1805760bd6015d858782232029f010f00a7c1984029f067700a7c2a24029f02bb00a7c0b14029f00d300a7c053c02bb038700aec02240a35) (ReplayFast.packedGroup 3 0x1e180158292a0117007b0045c043c011700c50045c022c03c306d500f0c034c03c3088100f0c139403c3038700f0c040c0b3501df81f98077e07ee01df81fd8077e07fe01df82018077e08ba01df85b88077e11fa01df83d68077e021e01df802e8077e00b601df802c8077e0cc201df82528077e082601df82078077e04fe01df81408077e086a01df849f8077e16de01df847b8077e04b601df82318077e106a01df822f8077e090600668057c0fcc015f03f70057c0fec015f03ff0057c100c015f045d0057c1814015f09270057c2dc4015f08fd0057c1eb4015f010f0057c03ec015f00c50057c014c015f040f0057c0d14015f058b0057c24a4015f04150057c1044015f06770057c01ec015f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e381fe8078e07f201e380628078e00c201e3802c8078e00aa01e382528078e0b1601e382098078e0b3601e380f78078e012a01e385638078e0abe01e385858078e06d601e3821c8078e125601e3847b8078e0056025e803fc031400ff005f003fc01fc03c7049503e3407860cc201e1820980786081e01e18012807860c5e01e1847b8078604be) (ReplayFast.packedGroup 1 0x1e383308078e16e201e382078078e068a01e381f98078e07ee01e381fd8078e07fe01e382018078e11fa01e383d68078e154e01e381468078e094201e382028078e0802))))
def a4 : List (Nat × Nat) := [(63,0x38814104001840ae050024810404c01d), (69,0x1c08d5e14104001e40e206102480e006e020), (70,0x5d0078039019009104001c00c204e02080c005e01f), (73,0xba21c407c02000e206102a013809204101800bc03e010), (87,0xba21c407c03901c0080038813809204101800bc03e010), (156,0x17401e00e406402b814209e0488200082030), (167,0xd5e1c40a083c01c80e0064030015c0990488220100071030013807c038018008003e01d), (174,0x1ac4ba01c40a081840ac030017808003e01d), (177,0xcba5d00e203e0190080038818409c04101800bc03e01d), (178,0x1974ba01c40a083201800ae048818409003e017008003e01d), (184,0x1c0c2f017004001e40e206102480e006e030), (185,0x2e803c01c00c80570244100070030010406001f), (187,0x3811abc282080030816007c03b01b808003e01d), (188,0xba21c40a083c01c80c806002b8122080038812006002f), (210,0x1c0c2f017007c02000e206102480e006e030), (222,0x57e0e205040b8030017808003e01d), (223,0x17e0aa81c40a08244070030017808003e01d), (238,0xe046af0e201e40e2061024810406001f), (239,0x17443880e407002b813c09104001c40c004902080c005e01e), (240,0x18d8ba25540e2050415c09e04881e006002f013808003c01d), (241,0x1c08ba21c405e027813209104001e00c205602a014009204101800bc03c01d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21181f8808460fb2021181ae808460e7202118398808460c1a0211830180846127e021180f9808460392021180f680846038a021182e7808460fa6021182058084611ee02118516816e202530b710094c23f4025307ad0094c015c025308530094c0164025300530094c103c025303450094c29e4025306530094c16dc025308f702dc401460b5a0051820180146005a005182c58014616e20051847e801460f5a005180bc801460036005180028014600c20051802f8014600ba0051820780146068a00518252801460826005180ea8014601ce00518028804a60942012982fa804a6080a01298218804a6083a012981fd804a607ee012980df804a60fb2012981f8804a60e9601298198804a606de01298199804a6066a01298237804a60dca01298438804a60e26012982cd804a616ca0129848781a8a00a305ad0028c006c00a30b710028c23f400a307ad0028c048c00a3005d0028c103c00a303450028c104400a3069b0028c17c400a3074b0028c0fc400a301bd0028c01440253088d0094c06fc02530abf0094c0fdc025302030094c0e14025303830094c0fec02530a610094c10740253089d02024014603e20051834d801460e96005181f88014608260051800e8014603ea005185b88014611fa005183d680146021e0051802b8014600aa0051820780146068a00518252801461346005183ec8014608620051818f8014606a2005181ab8014606b6005181ae801460e72005180c5801460f720051855c80146127e005180f98014608c20051855d8014609aa005182388014603da0724800dc2dc4003708fd000dc1eb40037005d000dc015c00370415000dc104c00370411000dc103c00370013000dc03c400370051000dc00f40d19000585b880016005a0005847e800160f5a0005820780016068a0005833080016082a000582088001600360005802680016000a01298106804a6150a012985dc804a608ba012983b6804a60806012982da804a607fe012982d6804a60fbe0129849d804a607f601298502804a607ee012982d7804a603e6012981f9804a60e9e0129837c804a6010e0129809c804a60252021180968084605fa021184178084613fa021180db80846037e021184f281d32027303f3009cc014c02730661009cc103c02730823009cc0bec027301bf009cc2a7402730015009cc024411b9008785428021e08ba008782018021e07fe008781fd8021e07ee008781f98021e041a008785b88021e11fa008783d68021e081e008781a28021e0cc20087820a8021e0256008784768021e025e0087852c8021e13fa008780db8021e037e008784f28090a000b001b0002c2dc4000b002d0002c23f4000b07ad0002c043c000b00fb0002c103c000b03450002c1984000b01390002c0fcc000b00050043c10f4010f03fd0043c1004010f05c10043c1014010f04a10043c196c010f01a50312400160272000581f98001607ee000581fd8001607fe000582018001608ba00058302800160036000580268001616e2000580168001611fa000583d6800160232000580878001600c20005802980016081e000581a2800160cc200058252800160b160005820a8001608260005820880016010e000583cb800160cb600058415800160be60005821a80016080a0005821880016127e0005820080016083a000582118001607fa00058582800160c12000585048001607f2000583508001607ea0005804b8001600c600058413800160e8e0005810780016046a0005847480016093a000583858001611320005840680016000a02118000808460b360211806880846019602118248808460b4a08568107c209c041f065b0107c1014041f04010107c0ff4041f03f90107c0fcc041f03f70107c0fec041f03ff0107c100c041f07970107c17cc041f093f0107c108c041f045d0107c1814041f06610107c20ac041f010f0107c0174041f005b0107c0154041f08fd0107c104c041f040f0107c078c041f01030107c15d4041f04e50107c25c4041f03410107c0e14041f00d90107c00c4041f04390107c23dc041f025d0107c1bd4041f0a4b0107c26e4041f097b0107c0c6411c101e3822e8078e0c0a01e3808c8078e021e01e383cb8078e0be601e3849f8078e084601e385048078e0d4201e380628078e00aa01e3820a8078e082601e382078078e0b3601e384558078e012a01e383378078e051201e382908078e068601e383b68078e127601e380db8078e03e601e382968078e040a04ea804bc0d14012f01eb004bc1e04012f0867004bc262c012f06af004bc0814012f01b704b24018e08ba006385b88018e11fa006383d68018e021e006380628018e081e006381a28018e094a0063835e8018e14b6006382908018e012e006382cd8018e0032006380818018e0ae20063803181392012f010f004bc0184012f0057004bc104c012f0411004bc103c012f05d9004bc2434012f0039004bc00c412e10087809c8021e07e6008781fb8021e07f6008781ff8021e08060087822e8021e0036008780268021e16e2008780168021e11fa008783d68021e021e0087807d8021e00ba0087802d8021e00b2008780298021e081e008781a28021e0cc2008782c58021e0826008780e58021e02f2008780578021e03be008780d28021e00f6008782508021e0be6008782028021e0802008781fe8021e07f2008781fa8021e01160087820c8021e1052008785398021e010e0097811b8025e11d20097824e8025e0c960097821c8025e11ee0097812f8025e08c60097841a8025e0f4e009782598019a010f03f30043c0fdc010f03fb0043c0ffc010f04030043c17d4010f04a10043c1014010f04010043c0ff4010f03f90043c0fd4010f06610043c29cc010f03f10043c1f64010f0b710043c23f4010f07ad0043c103c010f03450043c1294010f058b0043c24a4010f01d50043c2a9c010f04fd0043c0a34010f09fd0043c0784010f007f0043c078c010f07770043c1de4010f00970043c021c041f032d0107c0d040add) (ReplayFast.packedGroup 3 0x21180f98084609aa021180c580846031a021c8028c2dc400a3002d0028c23f400a307ad0028c103c00a303450028c198400a3058b0028c16b400a301790028c100c00a300510108c1064042305f10108c266c042304a10108c10140423041d0108c0fec042303f70108c06fc04230129054e401460b5a0051820180146005a005182c58014616e20051847e801460f5a005180bc801460036005180028014600c20051802b8014600a60051820780146068a005182528014608260051802880846153a0211856180846002a0211838f808461132021182028084608620211820e808460316021181fd8084607ee0211809480846101e021182cd8084600ae02118029808460d36021182f8808460e96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f50108c048c042300fb0108c0174042300570108c103c042303450108c1984042304a50108c1a6c042305f10108c2d3c0423074b0108c2d9c042303f10108c07b4042300890108c06f4042301f10108c0844042707d90109c223404270abf0109c080c042703850109c0e0c04270a610109c082c0427098d0109c21dc04270451054c408460e72) (ReplayFast.packedGroup 1 0x4230b710108c23f4042307ad0108c043c042300d30108c1ec40423093f0108c006c0423))))
def a5 : List (Nat × Nat) := [(2,0xf0072032015c0a104f0244082030), (13,0xe202000e204f02080c005e01f), (40,0x1e00e4070832015c09e04882000e204802080c005e01f), (49,0xe80702357871010007903081600a804902080c005e01f), (67,0xe203fc1c00d504882040e204e02080c005e01f), (75,0x1cfc2f00fd078039019e0c005d82000f20700308154082037), (148,0x5f82aa071012204101800bc03e019), (156,0x17e038814107803801220700300124070030017808003e00f), (241,0xd5e1c40a083c01c80cf04f02000f207003081600ac05401c008003c01d), (263,0x5d10e205041e00e4067827812208003801840b005402480f8070030017808003c01d), (264,0x1c0cba01c4070828012208003c81c409204101800bc03e01d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29183a580a4607f60291819a80a46052202e181fb80b86096e02e1847b816e2032f002d00cbc1984032f021100cbc1064032f05f100cbc1284032f040500cbc1004032f03fd00cbc0fe4032f005100cbc006c032f000500cbc2dc4032f08fd00cbc1eb4032f005d00cbc0164032f040f00cbc0d14032f04a500cbc162c032f041500cbc104c032f01d500cbc039c032f016100cbc064c032f03f300cbc02cc032f03f700cbc23dc032f03af00cbc0fec032f062f00cbc10e4032f03ff00cbc191c032f057d00cbc100c032f043100cbc17fc032f091900cbc050415d5019380168064e08260193800e8064e0cc20193820c8064e16e20193847e8064e0f5a019380308064e00be0193802e8064e00b20193802b8064e00aa019382078064e068a019382528064e0b16019384cd8064e0b6a019380c58064e0262019381f88064e0e96019381988064e06de019381998064e066a019381b98064e06ea019381bb8064e0f66019384858064e0522019382338064e07d2019380e48064e167a019380e38064e0e46019383728064e06d205ee8098c1044026304130098c015c026302fb0098c062c026300550098c23f4026304150098c06f4026307d90098c07c4026307310098c274c026304d50098c0724026301c70098c065c026301930098c1604026304d90098c2d1402630b3d0098c24d402630131057f4084600a202118016808460036021185b88084611fa021183d680846021e0211802e8084600b20211802b808460cc202118252808460b160211820980846081e02118069808460f620211813f80846042202e1854e80b8607e602e181fb80b8607f602e181ff80b86080602e1822e80b860c0a02e1817080b96094202e582fa80b96080a02e5805980b96080202e5847b80b9607fa02e5831780b9607f202e5832380b96087202e5857d80b960dba02e5850780b960f2202e5800180b960ec606708170c00b405c3040f0170c0d1405c30b710170c23f405c307ad0170c043c05c300d30170c022405c3001b0170c048c05c300570170c198405c305f10170c2d9c05c300830170c038c05c300c30170c17ac05c3087902064038e16e200e3847e8038e0f5a00e380878038e01a600e383d88038e00ba00e3802c8038e081e00e381a28038e0cc200e382528038e082600e382028038e080200e381fe8038e07f200e380598038e11ee00e383178038e087200e383238038e0afa00e383c881e3a016704050059c1004016703fd0059c0fe4016703f30059c0fdc016703fb0059c0ffc016700b30071c038c08750211801680846081e021181a28084616e20211847e808460f5a021180878084600a2021180698084601120211800d80846000a0211802b80846094a021182c5808460826021182088084603aa0211810880b8601ce02e181f980b8607ee02e181fd80b8607fe02e1820180b8605c202e582f880b96080e02e5825080b9602c202e5821880b9605f602e5817e80b960d8e02e5827280b9605ca032980818189a05fb04a1017ec0fcc05fb03f7017ec0fec05fb03ff017ec100c05fb002d017ec103c05fb0345017ec2dc405fb08fd017ec1eb405fb010f017ec034c05fb0089017ec046405fb0055017ec104c05fb01ed017ec020c05fb02e5017ec1bbc0b3502fb80f980bee128602fb82e880bee039e0af08172c0fcc05cb03f70172c0fec05cb03ff0172c10c405cb018b0172c100c05cb0b710172c00b405cb08fd0172c1eb405cb06610172c162c05cb05cf0172c134c05cb04ff0172c2bbc05cb07f30172c23dc016502e181f980b8607ee02e181fd80b8607fe02e1801680b86081e02e181a280b8616e202e1847e80b860f5a02e1808780b8601a602e1804480b860f6202e1849f80b86003602e1808c80b8600aa02e1833080b860b1602e1820980b8616ce02e180f680b86010602e1814980b86086202e180c580b8605c202e580f980b96043a02e582e780b960dde040a8170c101405c304010170c0ff405c303f90170c0fcc05c303f70170c0fec05c3001b0170c2dc405c308fd0170c1eb405c3010f0170c016405c300570170c198405c304a50170c162c05c304130170c240c05c305d10170c103405c30a0f0170c02cc05c308f7021c40a4e02460293808780a4e16e20293806180a4e1236040c813fc043c04ff0053013fc104404ff040f013fc02440e050211801680846081e021181a28084616e20211847e808460f5a021180878084600a202118069808460112021183d880846003602118002808460cc202118252808460b16021180ea808460422027f8073809fe0942027f80b0809fe0426027f8201809fe0b6a027f81ff809fe0316027f81fd809fe07ee02428044c0e1c01130089028d4090e01a6024380878090e00c20243802e8090e00ae024383308090e11fa024382098090e0822024382078090e0486027f85b3809fe097e027f8272809fe0a36027f8081809fe006e027f801c809fe070a027f8323809fe101e05ee8121c0184048700570121c0154048706610121c23f4048704130121c07b4048700830121c08cc048705d10121c203c043902338208808ce075202338087808ce00b2023380e7808ce141e0233826e808ce026605b6810ec07d4043b01f3010ec1354043b05cf010ec134c043b01f1010ec13fc043b0a35010ec082c043b044902994084e01a6021380878084e00c2021382098084e0bea021384cd8084e0fb2021385b38084e07e2021380418084e0112021383a58084e0b360213819a8084e152e021384878084e14c2021382058084e04060a8a80b0c104402c303a900b0c075402c3005500b0c23f402c3041500b0c104c02c3088d00b0c06fc02c301c300b0c2afc02c3032b00b0c0fdc02c3020300b0c2ab402c307b900b0c15b402c303fb00b0c071c02c301f100b0c0ffc02c3043100b0c109402c3018b00b0c2db402c307f100b0c1fe402c307db00b0c2bdc02c3018100b0c057c02c304ef00b0c13b402c304f700b0c17ec02c30ae900b0c058411e5) (ReplayFast.packedGroup 3 0x8fd0028c1eb400a300590028c103c00a303450028c198400a304a50028c162c00a3001b0028c0144032f021100cbc1064032f05f100cbc1284032f040500cbc1004032f03fd00cbc0fe4032f03f500cbc065c05c302910170c0fcc05c300b30170c0fdc05c308f70170c0fec05c3062f0170c10e405c303ff0170c035c05c305850170c100c05c3068b0170c223405c30a550170c23a414dd0291833080a460832029185b880a4611fa029183d680a4600b60291802c80a4600a60291820780a46068a0291820a80a46153a029183a680a460f160291852980a4607620291819f80a46039a0291819380a4616160291833280a46111a029184cd80a460fb20291820180a460b76029181f880a4607fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3802e8000e00b20003802a8000e0cc2000382098000e080a000380718000e0166000382008000e0bea0003847b8000e07fa000383178000e07f2000383238000e0872000384858000e0dba000382be8000e1592000384398000e0f220003819f8000e0006019780418065e0ce20197822b8065e005e019784868150a00a30b710028c00b400a3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x381a28000e16e20003847e8000e0f5a000380878000e01a6000380448000e0f62000382528000e0d02000381f98000e07ee000381fd8000e07fe000382018000e00c2) (ReplayFast.packedGroup 0 0xe081e))))))
def a6 : List (Nat × Nat) := [(1,0x35817443880e4070832015c09104001e40e204902080c005e01d), (40,0xf007203841900ae04f024410007102080c005e01f), (68,0x5e01000790340154092038), (89,0x35817443880f807203841900ae05602000e204e024810406002f), (152,0xafc5550e205041e00e1067830015c0a004c824407c030017808003e01d), (176,0x6b02aa07102820f007203841900c0057028013c0990488138070030017808003e01d), (201,0x2e815541e00e1057028013209103c013809204101800bc03e01d), (265,0x3811abcba05550e205041f00e104001e40e204901f00e003e01d), (270,0x11c07c03c01c20d8068030014007202f81680ac05402700f004001d), (281,0x17e038814106c028013209104001e40e2017), (289,0xbf05d02aa87102820f007083401800a004c824410007903901c40a804e02480f8070030017808003e01d), (319,0xe205041000790340124040019), (328,0x17403880e104881e009204101800bc03e01c), (329,0x76b3ab1ac43881410780384100079038810403e01d), (381,0x8f03841be0cf05b828013203e01d808003e01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x918016802460cc2009181428024616e20091847e802460f5a0091809180246021e0091807d8024600ba0091820780246068a00918252802460826009182088024616a20091808080246006e009182bf802460bee009180188024604ba0091842b8024611ee0091842f80932011b00070046c196c011b04050046c1e5c011b0b710046c00b4011b08fd0046c1eb4011b01190046c043c011b06610046c162c011b04150046c103c011b00910046c0134011b008d0071c0fcc01c703f70071c0fec01c703ff0071c107401c704030071c10c401c7045d0071c17cc01c708af0071c181401c704350071c2c1401c7093f0071c106401c704230071c018c01c70a090071c025c0d41008d8046805ca012300070048c196c012304050048c1e5c01230b710048c00b4012308fd0048c1eb4012301230048c043c012300fb0048c0174012300570048c103c012303450048c1984012304a50048c1054012304130048c1044012300910071c0fcc01c703f70071c0fec01c703ff0071c107401c704030071c117401c705f30071c22bc01c7093f0071c106401c704230071c039c01c7040d0071c03b401c704310071c2d4401c700e3008fc00dc023f003d02bf4039e08ba00e785b88039e11fa00e783d68039e024600e780878039e00ba00e7802b8039e081e00e781a28039e082600e782088039e10ee00e7807e8039e0df600e7843c8039e0b4600e782ba8039e094600e781c58166a01c704110071c103c01c70b510071c00e407bd009180038024616e2009180168024611fa009183d680246021e009180308024600ae0091802980246081e009181a280246094a009182c58024608260091807180246153a0091800a8024610a600918073802460522009183c58024614a60091838f802460f32009180488047e1132011f81938047e0002011f85058047e111a011f84078254201cf065b0073c101401cf002d0073c2a0401cf041d0073c04a401cf03fb01fb4038e005a00e380038038e0f2e00e3832d8038e080a00e380288038e080200e381fe8038e07f200e380028038e16e200e3847e8038e0f5a00e380308038e00be00e3802c8038e00ae00e3802a8038e081e00e381a28038e0cc200e382528038e0b1600e382098038e082200e380ea8038e003a00e380738038e075200e380b08038e150200e384178038e140600e380598038e0b6a00e380988038e07e200e383a58038e066200e381878038e066600e381848038e062200e3819a8038e06ee00e384858038e0dca00e384388038e12a200e381f48038e0d7e00e384078038e0a7e00e380998038e039e00e380e68139a016707970059c1174016705f30059c17d40167093f0059c1f64016704230059c0fc40167060903a54014616e20051847e801460f5a0051802980146081e005181a280146094a005182c580146082200518009801460ece00518586801460eca0051837c801460e96005181f8801460fb200518028802ce153a00b38193802ce025200b383c5802ce07ee00b3820e80fea00a30abf0028c06f400a301bf0028c0d8c00a303f70028c1cd400a303fb0028c100c07fd000785b88001e005a0007847e8001e0f5a000780878001e01f6000780298001e081e000781a28001e0cc2000782c58001e0826000782088001e000e005180268014600a200b383a7802ce07e600b380bc802ce07ee00b380ef802ce034a00b381fd802ce094200b381ff802ce080a00b38201802ce080200b38045802ce0be600b382fa802ce07fa00b3820c802ce07f200b381fa802ce14e600b381f8802ce0fb200b380598038e004e00e3801a8038e0c5e00e380f08038e11ee00e380a08038e04be00e382a98038e0f4e00e3819f8156a0167002d0059c1984016708290059c1d3c016703f30059c0fdc016703fb0059c0ffc016704030059c117401670b710059c23f4016707ad0059c03ec0167005d0059c016c016700590059c103c016703450059c104c016700af0059c0944016708f70059c097c016704630059c12cc11c100af843d802be0afa04b28028c2dc400a3002d0028c23f400a307ad0028c198400a3058b0028c072c00a300510057c02bc02f100518016801460cee0051833080146023a0051808f80146153a005180b180fea000f00050003c2dc4000f002d0003c23f4000f07ad0003c1984000f058b0003c104c000f040f0003c0144000f074f0003c05e4000f00e30003c065c000f04190003c08dc000f05f10003c23a4000f04a10003c0894000f04050003c013c000f00b30003c23dc000f02510003c035c000f000704444013e07e6004f81fb8013e07f6004f85b88013e11fa004f83d68013e01f6004f83308013e094a004f80788013e009e01e9847b801b2032f074f00cbc2dc4032f08fd00cbc1eb4032f010f00cbc03ec032f005d00cbc016c032f066100cbc1294032f041300cbc1044032f068100cbc034c032f07b100cbc09fc032f093f00cbc0504032f0b6300cbc171c032f00b300cbc118c032f083500cbc2d2c032f04a100cbc07a4134d014183548050611d206aa8071c014401c7074f0071c0fcc01c703f70071c0fec01c703ff0071c100c01c7045d0071c00b401c7058b0071c2dc401c708fd0071c1eb401c701790071c03ec01c7005d0071c016401c7040f0071c0d1401c706610071c129401c704150071c104c01c701d50071c000c01c704190071c20a401c702170071c091401c705f10071c128401c704050071c100401c703fd0071c0fe401c703f50071c1d1c01c703f10071c1f6401c701e10071c191c01c700730071c039c01c7027b0071c02cc01c709190071c23dc01c703af0071c050401c702510071c15f401c70aeb02ff401ce01e2007380398038e10de00e3839f8128a0007002d0001c162c00070b710001c23f4000707ad0001c05e4000701230001c043c000700fb0001c01740007040f0001c0d14000704110001c034c000700030071c128401c700c30071c17c401c7040d0071c1eac01c700fd0071c20641139) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f70032c108c00cb03fb0032c0ffc00cb04030032c117400cb06050032c024400cb004d0032c09f400cb0b050032c09e400cb0a090032c1a8400cb00970032c083c00cb01410032c09fc00cb08990032c1c2c00cb00650076c166c01db076b0076c0d9c0a3d00918016802460cc2009181428024601c600918144802460e9e009181f98024607ee009181fd8024607fe009182018024608ba0091814180246127e0091821180246012200ed8076809e201c70b710071c23f401c707ad0071c048c01c7010f0071c017401c7040f0071c0d1401c704130071c104401c708770071c03f401c706fb0071c15d401c70385042b402460e9e009181f98024607ee009181fd8024607fe0091820180246115e) (ReplayFast.packedGroup 2 0xf0b710003c00b4000f08fd0003c1eb4000f01190003c043c000f00c50003c014c000f040f0003c0d14000f06610003c1294000f058b0003c1054000f04110003c001c00cb07970032c196c00cb04050032c100400cb03fd0032c0fe400cb03f50032c023400cb074f0032c0a0c00cb02750032c0a1400cb03f30032c24fc00cb))))
def a7 : List (Nat × Nat) := [(1,0xba20f007203841900ae04882000f207102080c005e01d), (3,0x1e00e406402b813c091040010406002f), (39,0x1a20ba21c40640244100071027810406002f), (40,0x1c08d105d00e2032012204f02080c005e01f), (57,0xe806ed0b802000e206a027812406002f), (87,0xe806ed0b804a01e0071030812408203801800bc052026), (89,0x6af2e815541e0070), (113,0xe203c013c08003f81e40e004902080c005e01e), (115,0x3a01c08d5e1c404001fc0f204902080c005e01f), (160,0x174838809e0488078038018)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x890067c047c019f08f70067c2da4019f02a90067c2db4019f06f50067c161c019f01c70067c2c54019f06db0067c2ab4019f05d10067c0d9c019f03430067c153c0b35008382d78020e07f6008381ff8020e0806008384578020e0f2e0083802b8020e00a6008382078020e068a008382528020e0b160083847e8020e0826008385b88020e00f60083854d8020e0aee0083838f8020e1132008380118166a00f70123003dc043c00f70057003dc015400f70413003dc104400f7040f003dc007400f703df003dc006400f70039003dc15d400f70343003dc080c00f70387003dc0e0c00f7056d003dc298400f7099f02cd401de000e007785b8801de005a0077847e801de0f5a00778091801de021e0077807d801de081e007781a2801de0cc200778252801de0826007780e5801de00ee007b83ba801ee0e9e007b8132801ee01a6007b81f9801ee0112007b821e801ee07fa007b8200801ee080a007b8250801ee1106007b82f8801ee034a007b8205801ee1432007b8312801ee1516007b8206801ee16ce007b81c2801ee131a007b8041801ee0c8a007b82f5801ee022a047e803bc001c00ef0b71003bc00b400ef08fd003bc1eb400ef010f003bc03ec00ef040f003bc0d1400ef0661003bc01dc00f7004d003dc01ec019f03f30067c10f4019f03fd0067c1004019f05c10067c1014019f04a10067c06940c49007b82d7801ee07f6007b81ff801ee0806007b85b8801ee005a007b847e801ee0f5a007b8087801ee01f6007b8207801ee068a007b8330801ee094a007b82c5801ee023a007b854e801ee0122007b8067801ee059e007b803d8035e034a01488067c2dc4019f002d0067c162c019f04a50067c23f4019f07ad0067c1984019f011d0067c2a74019f00910067c1d5c019f05af0067c0fec019f03ff0067c100c019f040f0067c0d14019f00c90067c053c019f01c50067c04cc019f0ac9014d4032616e200c9847e803260f5a00c980878032601f600c9820780326068a00c980d280772012305af0048c0fec01230165015d401de000e007785b8801de005a0077847e801de0f5a00778091801de021e0077802b801de081e007781a2801de0cc20077803b8024607e60091821e8024607fa00918200802460b820091820280246094200918061802460be2009182068024608320091843c802460b460091806980246011205ea803bc001c00ef05af003bc0fec00ef03ff003bc100c00ef0005003bc2dc400ef002d003bc23f400ef07ad003bc03ec00ef005f003bc016c00ef0053003bc103c00ef0345003bc198400ef04a5003bc24a400ef0415003bc104c00ef0065003bc024400ef00ed003bc0b6c00ef02c9003bc106400ef0173003bc2a7400ef074d003bc005400ef078b003bc0ec400ef033f003bc073400ef0665003bc0b0c00ef00770064c037c019300cf0064c035c019300c900cbc0a7c032f05ed00cbc23dc032f066901554037e090200df81e58037e08f200df81bd8037e01be05ec80b9c00b402e7066100b9c106402e705f100b9c128402e7040500b9c100402e703fd00b9c10f402e705af00b9c0fec02e703ff00b9c100c02e7099b00b9c062c02e70b7100b9c23f402e707ad00b9c019402e7005900b9c015c02e7040f00b9c0d1402e704a500b9c162c02e7041300b9c104402e701d500b9c007402e7000900b9c0ea402e7017300cbc16dc032f00d7008f405ce08260173800e805ce0cc20173814c805ce0e96017381f8805ce0b5e017381fd805ce07fe01738201805ce0832017384cd805ce0be20173802f805ce00b60173802b805ce00aa01738207805ce11ee01738099805ce05560173837a805ce0b0e0173858a805ce0922017382e8805ce11e20173818c805ce039201738233805ce09b2017380e3805ce0db601738556805ce06ce017385898166a023f05b7008fc2bcc023f0585008fc047c02e7051500b9c073c02e7001700b9c2b0402e703ed00b9c0e5c09cd011f80e48047e0ad6011f856081f4a01db0b710076c00b401db08fd0076c1eb401db010f0076c034c01db07b10076c09fc01db093f0076c2a7401db00ed008fc1284023f029302f8403b6005a00ed8209803b616e200ed847e803b60f5a00ed8069803b604fe00ed854e803b6003a00ed83ab803b6081e00ed81a2803b6021e00ed8044803b60f6200ed82d7803b607f600ed81ff803b6080600ed802f803b600b600ed802b803b600aa00ed8252803b60b1600ed8208803b6080a00ed82c7803b6080200ed80c5803b605f600ed81fe803b6087a00ed80768047e0be2011f82fc8047e1336011f808f805ce11ee01738099805ce0b720173837a805ce0b0e0173858d805ce0922017382e8805ce11e20173818c805ce092a017380e4805ce0b360173826c805ce06ce017380e381c8a023f0b71008fc00b4023f08fd008fc1eb4023f010f008fc0164023f0057008fc1294023f058b008fc104c023f05b7008fc2b24023f0a0f008fc0714023f08f1008fc07240fa500ed8087803b601a600ed8044803b6023200ed802b803b600aa00ed8330803b611fa00ed8209803b616ce00ed80f6803b6010600ed8119803b60b9e00ed826a803b60ba200ed8205803b603e200ed810e803b606d605948048c16bc012303fb0048c0ffc012304030048c1174012306050048c048c012300fb0048c015c012306610048c1054012304130048c10440123040f0048c1a640123086f0048c0234012302db0048c1064012308310048c231c012308a30048c2c24012309250048c0c04012302ab0048c06cc012307a70048c10ac0123054d0048c033c084d008d82098023600ae008d809180236082a008d820880236081e008d834c80236021e008d807d8023601a6008d84678023604fe008d854e80236003a008d81ef802360072008d82ba802360aa2008d8255802360406008d85308186200cb05af0032c0fec00cb00570032c2dc400cb02bf0032c0b0400cb041d0032c24fc00cb04050032c128400cb0ac30032c0a4c0be1) (ReplayFast.packedGroup 3 0xd782018035e115e00d7822e8035e000a00d7808c8035e00c200d782078035e068a00d782528035e0b1600d782098035e082200d780ea8035e003a00d780048035e075200d780678035e03f600d780688035e01b200d780658035e084e00d7814e8035e094600d782158035e11ee00d780998035e126200d780ac8035e055200d7855b8035e09f600d784f88035e07420a608067c1044019f03a90067c104c019f001d0067c062c019f02970067c196c019f04050067c1004019f03fd0067c10f4019f03f30067c1d2c019f03f10067c1fa4019f05af0067c0fec019f03ff0067c100c019f08af0067c1984019f02d50067c1e5c019f010f0067c016c019f00590067c015c019f00550067c103c019f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd7815e8035e0cc200d7816a8035e010600d781638035e0cb600d782028035e080200d781fe8035e087a00d781f98035e0d3e00d781808035e0b5e00d781fd8035e07fe) (ReplayFast.packedGroup 0 0xd7803b8035e000e00d780e58035e005a00d785b88035e11fa00d783d68035e04da))))
def a8 : List (Nat × Nat) := [(50,0xba01c40a083e01e00e106402b8100071024010405c01f), (59,0x1e00e406402b813c09104001c4082030), (61,0x1dace046af0e205041c208003c813c09203e01c008003e01d), (65,0x388141078038415c08003c81c009e04902080b803e010), (70,0x35797403881410708244100079038813c09203e01c00c004001f), (72,0xba01c40a083801900c0057024409003e017008003e01d), (100,0x1abc3880f804001e40e2061024810406001f), (103,0x1c40a083c01c20cf06002b814009904882000e006802480f8070030017008003e01d), (107,0x3c01c80e106402b813c091040010406001d), (111,0x3b51abc2e013604001c80e2068028013407c03801b80c8060016), (118,0x17401e00e1057028012208003c81c409c04902080c005c01f), (185,0x5d0078038419e0c8057028013c09104001e00e204101800b803e01d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb98252802e6082600b98208802e6111a00b980df802e6065600b981fb802e6155a00b982b6802e607f600b98189802e603e200b981ff802e6118a00b98218802e602aa00b9817d8178a00ef010f003bc1a6c00ef05f1003bc1d2c00ef040d003bc102c00ef0a61003bc0fc400ef01c1003bc249400ef0203003bc0f2400ef01bd003bc081400ef0949003bc07c400ef03cf003bc07b40a09004d800d8013616e2004d847e801360f5a004d808c80136021e004d802f8013600ae004d802a80136081e004d81a280136094a004d82c5801360826004d80e5801360c66004d81c1801360b06004d83778013610ba004d8260801360af2004d855f80136161a004d844680136001e004d8026801de06de0077806e801de019a0077845d801de163600778397801de0a5e0077805c82af2009b040f0026c256c009b05f30026c17d4009b059b0026c1a0c10e1000785b88001e11fa000783d68001e0d9a0007842f8001e0b720007847b816da000b002d0002c1984000b04150002c1044000b00070002c0834000b0a7f0002c01dc000b00050026c16bc009b02d50026c0b64009b03fb0026c0494009b012d0026c1db4009b03ff0026c0b5c009b02cb0026c100c009b09250026c06dc009b08af0026c06d4009b01b30026c2984009b09390026c24cc009b03c90026c131c009b09490026c0f0c14090005803b80016000e000581068001616e2000580168001611fa000583d680016081e000581a2800160cc20005820a8001608220005800280136009a00cb85428032e177200cb822e8032e0eda00cb82018032e0b6a00cb81ff8032e0b5a00cb849d8032e07f600cb85028032e07ee00cb80f98032e07e600cb83a78032e0df200cb809c8032e025a00cb84178032e037e00cb809482a72000b00770002c001c000b0a7f0002c0834000b0b710002c00b4000b08fd0002c1eb4000b00590002c1984000b058b0002c1054000b04110002c103c000b00050065c09d4019702850065c0a24019701250065c0a1c01970b090065c24940197025d0065c2ac4019701b50065c05ac019701670065c210c019709390065c0934019705610065c0e84090d0005803b80016000e000585b880016005a0005847e800160f5a0005802c800160cc20005820780016000a00cb80928032e05ce00cb84178032e111a00cb853a8032e056e00cb847b8032e054a00cb819b81b72000b00770002c00b4000b0b710002c001c000b08010002c1014000b04010002c0ff4000b03f90002c29fc000b020d0002c23f4000b07ad0002c0164000b06610002c162c000b04110002c103c000b00d70002c0014019703f30065c0fdc019703fb0065c0ffc019704030065c22bc019709c90065c273401970a610065c2c24019709250065c0e840197039f0065c10ec01970ab10065c05ac019704870065c210c08710005800380016041a0005853f80016005a000585b88001610020005803b8001601ae000583cb80016080a000580028032e11fa00cb83d68032e00a600cb82078032e068a00cb83308032e094a00cb82c58032e082a00cb80288032e01960115854e804560e9a011580e8804560f16011581d88045612b20115819380456111a011580598045614da011582da8045603520115847d804560316011584ee80456079204988065c015c019700530065c104c019704110065c103c019700d10065c032c022b0757008ac02cc022b0a6d008ac16d4022b02fb05324035e0f2e00d782028035e005a00d782088035e0b5a00d7820e8035e05d600d781748035e080600d781fd8035e0eda00d784578035e07ee00d785308035e07e600d783f08035e00a20430803bc001c00ef0a7f003bc083400ef0b71003bc00b400ef08fd003bc1eb400ef0661003bc049c00ef012b003bc04bc00ef0087003bc01dc01af074f006bc036405010087820a8021e08220087816e8021e05be008781678021e0eda008784928021e036e008780da8021e03660087849c8021e1266008782b08021e098e008781e48021e0786008784a48287200ef0007003bc04bc00ef012b003bc083400ef002d003bc198400ef0415003bc104400ef00770043c0134010f0bb90043c0bcc010f008705b9401de000e00778095801de024e00778016801de16e200778400801de080a0077853f801de11fa007783d6801de00ba0077802d801de0cc200778252801de00ee00d7806c8035e01ae0290806cc04ac01b30419006cc2dc401b30801006cc101401b30401006cc0ff401b303f9006cc017401b3005b006cc104c01b30411006cc0fcc01b303f7006cc0fec01b303ff006cc100c01b3045d006cc228c01b30605006cc0c0401b309c7006cc232401b30b09006cc249401b3043b006cc06cc01b30463006cc20d401b3042b02134035e16e200d780168035e081e00d7847e8035e0f5a00d780298035e01a200d783308035e083200d782f88035e000e00d784008035e080a00d780028035e068a00d782c58035e00a200d783ab8035e032600ca8068c0c940f1500cb80298032e11fa00cb82078032e111a00cb80b08032e065600cb83c581d5a00ef0419003bc23f400ef0413003bc104400ef040f003bc16b400ef041d003bc0bc400ef02ef003bc0bb400ef0403003bc0fec00ef0b09003bc249400ef093d003bc117400ef062b003bc0ab400ef01b3003bc0c0400ef06f1003bc11ec00ef042b02134001e16e2000780168001e11fa000783d68001e0cc2000782528001e0826000782078001e039600078003801de0b5e007781fd801de07fe00778201801de08ba0077803b8032e0f2e00cb832d8032e04da00cb815e8032e0d3e00cb816a8032e080a00cb82008032e07fa00cb83f48032e000200cb854d8032e01ae00cb81658032e160a01768000c1174000300610000c014c000304a50000c162c000308fd0000c104c0003040f0000c2dc40003078b0000c1c7c000307990000c09fc000308990000c0c9c000300010065c0344019700cb006cc166c01b30491006cc16940945) (ReplayFast.packedGroup 4 0xcb82078032e16e200cb82528032e0b1600cb847e8032e113200cb83d68032e00a600cb838f8032e002a00cb80308032e00ae00cb82098032e070600cb80268032e111a00cb84078032e0b36007785b8801de11fa007783d6801de023200778209801de0706007782bc801de021e00778207801de098200778319801de01f60077802b801de094a0077834d801de0be2007783a5801de081a007781f8801de0eda007784ad801de0fb20077806e801de019a00778427801de09120077839c801de0a3200778102801de040e007780f9801de040204ea8026c103c009b03450026c162c009b09290026c23f4009b03270026c10fc009b03150477400fe0036003f85b8800fe11fa003f83d6800fe0246003f8087800fe00ba003f8207800fe068a003f8252800fe082a003f8209800fe009a003f84c6800fe10ee003f8077800fe01fa003f847c800fe08de003f82a8800fe007e007783a5801de0c8a00778519801de07e2007783ec802e2009b01e70026c07d4009b004d003bc104c00ef001d003bc006c00ef018f003bc2dc400ef08fd003bc1eb400ef040f003bc0d1400ef058b003bc104400ef00770065c1284019705f50065c02e40197099b0065c1f640197040d0065c102c01970a610065c0fc40197076d0065c0704019709250065c1f840197074b0065c05b401970ab50065c22fc044d00b980ea802e616e200b9847e802e60f5a00b9802b802e600aa00b98207802e6068a))
def a9 : List (Nat × Nat) := [(0,0x3a01c08d5e5540e20504100079024810403e019), (2,0x7803901900ae04f0244082030), (3,0x5f80e2024410007d03c8194082030), (31,0x1abcba01c4070832413c09104001e40e204101800bc03e01d), (38,0xe20504100074020807c032005), (59,0x1c0cba05550e202000fa079038810406001f), (67,0x38810007c039015c07e03e01e00c002e), (92,0x1ac0ba05540e2038419209e048820009c04101800bc03e01d), (101,0x357974038808003e81e40e204101800bc03e019), (104,0x460092037010007c03a019), (108,0x174438814107c03c01c80e104081c408202f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b800c805ae019a016b83b181a0a02cf0b7100b3c23f402cf07ad00b3c046402cf041300b3c0e0c02cf057900b3c043c02cf040f00b3c130402cf006100b3c129402cf041100b3c227c02cf011300b3c243c02cf06f900b3c11a402cf033500b3c00bc02cf001104a6405960ea20165847481d7202c30b7100b0c18cc02c3001b00b0c23f402c307ad00b0c046402c3040f00b0c0d1402c304a500b0c162c02c3041100b0c19ec02c3076500b0c1be402c3046900b0c114c0a650159801680566081e015981a28056611fe015982cd80566080a01598099805660802015981fa8056607fa03f8809cc0e0c02730403009cc006c02730b71009cc23f4027307ad009cc046402730057009cc014c0273040f009cc0d14027304a5009cc162c02730413009cc0054027309e9009cc1c7c02730899009cc013402730405009cc10c40273088d009cc1004027303fd009cc0fe4027303f5009cc04cc0273059b009cc227c07b501338087804ce081e013381c1804ce098201338091804ce023201338330804ce11fa01338209804ce08220133834d804ce0be2013383a4804ce0e82013383b6804ce1276013380d6804ce021a0133849f804ce06ba0133825d804ce1416013383ec804ce03e2013380f6804ce085e013380a881352021b03830086c0464021b010f0086c1da4021b0a1b0086c081c09d500b785b8802de005a00b7847e802de0f5a00b7808c802de082600b781c1802de0af200b78087802de081e00b78260802de080600b7800d802de03ea00b7802b802de00aa00b781a2802de094a00b78208802de039600b7800e802de0b0600b7842e802de157e00b7847f802de111a00b78202802de086200b78200802de023e00b781fe802de07f200b781fa802de01ba00b7805b8043607ba06d0805bc0154016f0119005bc104c016f06ef005bc160c016f0633005bc015c016f08fd005bc166c016f069b005bc1d24016f042d005bc1f64016f0321005bc0c34016f035d005bc274c016f0abd005bc24fc016f00b70086c28b408b100dd820780376068a00dd81c18037616e200dd847e803760f5a00dd855f8037600aa00dd808c80376082600dd837780376003a00dd83198037603ea00dd802b80376094a00dd82c580376002a00dd82618037610a600dd837380376113200dd836c80376157a00dd818b80376016e00dd806e804360d9a0458806bc00b401af001b006bc001401af01e7006bc2dc401af08fd006bc1eb401af0123006bc043c01af0061006bc017401af005b006bc015c01af0053006bc103c01af0345006bc129401af058b006bc105401af0413006bc072c01af00d70086c100c021b05b50086c0ffc021b03fb0086c0fdc021b010d0099c04cc02730a9d009cc1d3402730015009cc214c0273071f009cc226402730129009cc203c02730a03009cc172c02730605009cc249c0273014f009cc04e402b3098d00acc21dc02b300ef00acc03f402b306ed00acc11bc02b3046500acc154402b3067d00acc115c02b3044b00acc23bc02b30307029c4053e0392014f83ed8053e03860b0c809cc1054027303b1009cc0544027303f7009cc063c02730413009cc103c02730115009cc1034027303ef009cc23ec0273062b009cc16e402730b45009cc1bc4027301c7009cc04fc027309ab0510404ce07ee013380fa804ce16e20133847e804ce0f5a0133802b804ce00a60133802a804ce081e013381a2804ce094a013382c5804ce082601338208804ce03aa0133800e804ce037e01338501804ce023e013383ab804ce118a013383e1804ce0986013385bc804ce10a60133838f804ce113201338500804ce08ea0133855a804ce062601338238804ce15720133855d81102023f0057008fc0154023f03a9008fc0554023f02fb008fc178c023f0b03008fc07c4023f01cd02b6404360806010d81ff8043607f6010d81fb804360036010d82da80436031e010d85b88043611fa010d83d6804360232010d80878043600c2010d802b8043600a6010d8252804360b16010d820980436081e010d8319804360706010d8003804360982010d82bc80436021a011f854e8047e0e9a011f800a8047e10a6011f838f8047e1132011f80948047e009a011f80a88047e1406011f84078047e161a011f82e58047e0392011f808a8047e081a011f852e8265a022b0aa3008ac0654022b01a302ea4043616e2010d847e804360f5a010d808c804360826010d81c1804360af2010d808780436081e010d8260804360806010d81ff8043607f6010d81fb80436000e010d8319804360036010d82da8043600ae010d802a80436068a010d8252804360822010d80df804360dde010d842e80436157e010d8501804360b76010d858680436001e010d806e804360eae010d80aa8043605f6010d845f804360bc6010d80a38255a01bb0413006ec007401bb01f5006ec2dc401bb08fd006ec1eb401bb0057006ec129401bb058b006ec103c01bb0015006ec226401bb0ab5006ec2af401bb0443006ec0d7408a500d780028035e031e00d785b88035e005a00d7847e8035e0f5a00d780308035e00ae00d780298035e081e00d781a28035e094a00d782c58035e082600d7801f8035e158600d7854e8035e0e9a00d7800a8035e0e3e00d7844c8035e02a200d780658035e01ae00dd84cd80376101e00dd8205803760b3600dd834d803760e9600dd81f8803760fb200dd839c803760c1a00dd80f98037603da05ce806bc054401af002d006bc103c01af0015006bc006c01af018f006bc2dc401af08fd006bc1eb401af00fb006bc017c01af0053006bc0d1401af04a5006bc162c01af0929006bc223401af0129006bc070c01af0327006bc013401af03f7006bc1b4c01af08ef006bc0df401af0203006bc0e1401af03fb006bc07b401af010d006bc041c01af01c5006bc0ffc01af003b006bc10c401af0027006bc1f6c01af04d9006bc1f4c01af013f006bc2b7401af0425006bc24cc01af0481006bc07f401af00ef006bc29840bd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7ad0099c2234026701650099c030c026704310099c00b402670b710099c23f4026707ad0099c18cc0267088d0099c0594026700c30099c1014026704010099c0ff4026703f90099c0fd4026701190099c104c026703830099c15e40267010f0099c103c026704c10099c006c0267018f0099c07d4026701e70099c0d140267013300acc17cc02b3016700acc056402d701eb00b5c0d2c02d70aa300b5c072402c10159801680566081e015981a28056616e2015983198056602ca0159806180566080a015982008056607fa015981fc8056607ea01598099805660bea015982f980566023201598209805660706015982bc8056603ea015980878056600be0159802b8056602b2016b834b805ae10e2) (ReplayFast.packedGroup 2 0x386021e00e1820780386070600e1826080386041200e181f98038607ee00e181fd8038607fe00e1820180386023200e1847e80386082600e182cd803860d2e00e180668038601aa00e1859080386087200e180708056611ee043a8099c00b40267018f0099c02dc026701390099c2dc4026706330099c100c0267001b0099c23f40267))))
def a10 : List (Nat × Nat) := [(91,0xd0e0f0070832412208003e81e40e204101800bc03e01d), (107,0xba00f0072038415c09e04882000f207102080c005e01f), (110,0x7101c208003e81e40d4066026010406002f00f8074032010), (112,0x5fa2e8871028209104001f40f207103001680ac05402400e0030012), (134,0x3ab1c0c2820ff07703901bc0be05b82000fa0790388198078038), (138,0x1fe0e4070834019e0c9050027411c04e), (143,0xa0838419e0c905b826412203e01d808003e01d), (153,0x1a1c1e00e4070832412208003e81e40e204101800bc03e004), (156,0x34387101c80e1068024410007d03c81c4082030017807c038019), (167,0x1740388141067824411e03e01800bc04001f), (176,0x71010007d03901c40d406603001680ac04101800bc03e00e), (178,0x15543880fe04881f8038018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd00d0c188c0343046500d0c15440f1d00db81f98036e07ee00db81fd8036e07fe00db82018036e08ba00db83028036e124e00db80c78036e021e00db802e8036e00ae00db820a8036e082600db82088036e081e00db80ac8036e07de00db82f88036e01b601a18250806860b3601a182028068603de01a1801180686080201a185478068607fa01a181fc8068607ea01a180f4806860b9e01a180f980686128601a181e98068611ea01a181e4806860342020f80e78083e006a020f801c8083e15f2020f83c98083e0a16020f83238083e0aa2020f83538083e100e020f82ff8083e106a043a80f4c055403d3015103534060e1276018380d68060e030a018384f58060e02fe018380be8060e0faa018380c1824ca01b705f1006dc128401b70405006dc100401b703fd006dc0fe401b703f3006dc0fdc01b703fb006dc0ffc01b70403006dc043c01b7005f006dc016c01b70413006dc103c01b70871006dc006401b70103006dc18fc01b7062f006dc154401b708f7006dc17fc01b7043b006dc036c03d3033902a04065e00be0197802b8065e00a6019782078065e068a019782528065e0b16019784948065e11fa019782098065e16e20197800a8065e13d2019780268065e064e019782028065e0682019783698065e11de019782008065e020e019781898065e07fa0197801d8065e0dee019781fc8065e0c5e0197847b810ea02d7013900b5c0fcc02d703f700b5c0fec02d703ff00b5c00b402d7001b00b5c2dc402d708fd00b5c1eb402d7012300b5c043c02d7005d00b5c015c02d7040f00b5c0d1402d7058b00b5c104402d7088d00b5c05ac032f043100cbc27a4032f00c300cbc0594032f00fd00cbc15441139016b8016805ae16e2016b847e805ae0f5a016b8446805ae0272016b81f9805ae07ee016b81fd805ae07fe016b8201805ae0246016b8087805ae00be016b802e805ae00ae016b8207805ae068a016b8330805ae094a016b8209805ae032e016b80b5807a6094201e982f9807a60bea01e98202807a60fb201e98200807a607fa01e981fc807a607ea01e980ef807a602b201e98105807a6131a01e9843b807a60ca201e98077807a601fa01e9858c807a60ec601e98237807a60aa201e980128253203bf05f900efc295403bf074900efc23a4085d016b8091805ae021e016b802f805ae00ba016b802b805ae0826016b82f8805ae02b2016b8328805ae0ec6016a80cbc00b4032f0b7100cbc23f4032f07ad00cbc2234032f013900cbc0fcc032f03f700cbc0fec032f03ff00cbc100c032f001b00cbc063c032f012300cbc043c032f006100cbc017c032f005d00cbc015c032f005300cbc103c032f034500cbc1984032f04a500cbc162c032f041500cbc104c032f001500cbc214c032f09e900cbc1c7c032f089900cbc1014032f040100cbc0ff4032f03f900cbc0fd4032f016b00cbc17d4032f059b00cbc1f64032f01ef00cbc008c032f087900cbc0f6c032f0a8f00cbc1b64032f015900cbc07cc032f036b00cbc0724032f05f900cbc0fa4032f074900cbc00ac032f042f00cbc10ec032f015100cbc0ec4032f081f00cbc23ec032f0115027f405ae081e016b834d805ae0be2016b80ac805ae0416016b84c6805ae10ee016b8077805ae01fa016b858c805ae08ca016b82a8805ae004a094c80acc102c02b3040d00acc298402b3076d00acc0f241731013981f9804e607ee013981fd804e607fe01398201804e6005a0139800d804e616e20139847e804e60f5a0139802d804e600aa013980b3804e6080a01398218804e60802013981fe804e607f20139809c805660dea01598195805660876015985568056611ee015981898056615920438809cc2dc40273002d009cc104402730413009cc1294027308fd009cc1eb40273011f009cc006c0273010f009cc01540273040f009cc0d140273088d009cc04cc0273013900acc056402d7032d00b5c1d4402d7056d00b5c03f40a91016782508059e0c8601678149817c20273002d009cc006c02730133009cc2dc4027308fd009cc1eb40273088d009cc07d402730123009cc015c027304a5009cc104c02730411009cc047c02730159009cc1d4402730879009cc168c02710159820a805660822015983b68056601860159849d80566035a0159820280566140a01598200805660382015981fe805660816015981fc8056607ea0a54809cc104c0273001d009cc2dc4027308fd009cc1eb402730057009cc0154027304a5009cc166c027305eb009cc1a6c02730405009cc1004027303fd009cc0fe4027303f5009cc1d240273042d009cc06f4027307d9009cc0c7c02730739009cc1ee402730ab9009cc2aec08e101338209804ce003a013380fa804ce16e20133847e804ce0f5a0133802b804ce00a60133802a804ce094a013382c5804ce081e0133800a804ce108a013385bc804ce10a601338373804ce0e3e0133844c804ce08ea0133855a804ce0db20133818b804ce06ce01338238804ce15720133855d81102016f03f3005bc0fdc016f03fb005bc0ffc016f0403005bc00b4016f001b005bc063c016f01f5005bc079c016f0b71005bc23f4016f07ad005bc048c016f0119005bc043c016f040f005bc0d14016f0661005bc24a4016f0413005bc0e0c016f04c1005bc15e4016f00b70099c04e40267013300acc070c02b3030700acc0c2402b3015900b3c07ac02cf032f00b3c12e402cf05ff00b3c22b402cf074100b3c25b40861015985b880566005a0159847e805660f5a0159808c80566021e0159802f8056600b60159802b80566081e015981a280566094a0159820a8056608260159847f80566080a015982008056607fa015981fc8056601c201598438805660da2015983178056607ba0159847b805660d12043a8070c046401c304130070c0e0c01c305790070c043c01c3040f0070c130401c300570070c23f401c304110070c038402b3035900acc008c02b3089f00acc044c02b303d300acc11a402b3003900acc113c0d21) (ReplayFast.packedGroup 3 0x15500d0c07a403430b63042a4060607e6018181fb8060607f6018181ff8060608060181822e80606084e0181810080606081e018181c3806060982018180f5806060826018182f8806061146018182ff806060942018181808060611c60181832380606080a0181821580606120a018182008060602fa018181e0806060cce018180f68060607fa0181825e80606163e01818270806060c5e018180c081f9201b7018f006dc006c01b701c3006dc1f6c01b70183006dc2dc401b708fd006dc1eb401b70197006dc0fcc01b703f7006dc0fec01b703ff006dc100c01b70123006dc043c01b7005d006dc103c01b70345006dc129401b7058b006dc036c0343098d00d0c240c0343087700d0c03bc0343))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x197006dc070c01b7001b006dc063c01b70123006dc043c01b7005d006dc103c01b70345006dc198401b704a5006dc24a401b70411006dc1f6c01b70183006dc036c030301eb00c0c0e1c0303032f00c0c250c0303096100c0c13040303043f00c0c0cec0303033900c0c06040343040b00d0c056403430a9100d0c2634034301ed00d0c173c0343) (ReplayFast.packedGroup 0 0x6dc2dc401b708fd006dc1eb401b7))))
def a11 : List (Nat × Nat) := [(91,0x17441e00e4070832415c09104001f40f207102080c005e01f), (109,0xba21c4072038419e0c9057024410007c03c81c4082030017807c038005), (112,0x2fd174438814104882000fa07903881800ac05402400f8070022010007c030012), (153,0x1c407082000f8079027010406002f00f8074032004), (156,0x17441e00e4070832412208003e01e40e204101800bc03e01d), (172,0x1dac3880e4070833c0fc07c), (179,0x1ac43881410780384100079038810403e01d), (181,0x17441e00e4070832412208003e01e40e204101800bc03e004), (193,0x3880ff07203841a00cf064823810804e), (203,0x5d10e205041c20ae04882000f2041017807c032005), (239,0x76a3579748afe5550e20244038018), (244,0xba40e10508244038018)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x747004ec0fc4013b0815004ec1d3c013b03f3004ec0fdc013b03fb004ec0ffc013b0403004ec043c013b005b004ec0154013b040f004ec0d14013b058b004ec104c013b0411004ec072c013b0201004ec1fbc013b07d9004ec0c7c013b0351004ec0c34013b0323004ec0d6c013b035d004ec17d4013b09d3004ec28d4013b057b004ec24fc013b01f1004ec11c4013b0425004ec0274044f0a2f0113c1164044f04630113c117c044f05f70113c1e3c044f055b0113c0764044f062f0113c07f4044f01d70113c0e9c044f013704b5407060e9e01c181f98070607ee01c181fd8070607fe01c182018070607f201c181fa8070616e201c1847e807060f5a01c1809180706021e01c1802e80706081e01c181a280706094a01c182c580706042201c182f9807060bea01c180e08089e0d52022780a08089e11320227811380916131a024584818091610ee024580778091601fa0245847c80916116a02458237809160aa2024581b58115a044f04a50113c2dc4044f08fd0113c1eb4044f02270122c1054048b03b10122c0fcc048b03f70122c0fec048b03ff0122c100c048b040f0122c0d14048b005d0122c043c048b01230122c0844048b05f30122c1174048b06050122c249c048b03f90122c016c048b058b0122c104c048b04110122c0fbc048b01590122c23ec048b08a30122c0894048b043b0122c0c04048b01370122c118c048b08350122c1e9c048b04270122c156c048b042b0122c075c0acd022780a88089e0ac6022780c78089e0cc2022782568089e082a022782098089e0822022782078089e04160227808a8089e02b2022783ed8089e044a022785a68089e074e022785c082d520383056300e0c1d3c038303f300e0c0fdc038303fb00e0c0ffc0383040300e0c0fe40383018f00e0c016c0383005500e0c19840383041300e0c10440383040f00e0c0704044f01c30113c083c044f06f50113c1f6c044f03850113c10ec044f01830113c1c4c044f08f70113c18bc044f0b230112407060e9e01c181f98070607ee01c181fd8070607fe01c182018070600ba01c1808780706024601c18108807060bea01c182f98070607f201c1802f80706125201c1820a80706082601c18207807060382022784c68089e0ca20227807e8089e0dda022782a88089e00760227821c8089e0d060227847b8089e0b0e043a80e0c0fe4038301c10113c1d3c044f03f30113c0fdc044f03fb0113c0ffc044f04030113c1174044f005d0113c016c044f04130113c1044044f040f0113c0564044f075b0113c228c044f02250113c23dc044f043b0113c118c044f002b0113c12cc044f078d0113c292c044f031904704089607e6022581fb8089607f6022581ff808960806022581fc80896021e0225802e8089600b20225831780896087202258323808960d0a022583c8817fa0383074f00e0c0fcc038303f700e0c0fec038303ff00e0c100c0383045d00e0c01740383005b00e0c19840383041500e0c104c0383041100e0c082c0383076d00e0c24ec038301ad00e0c056403830a0500e0c228c038301c10112c1fbc044b0aef0112c094c044b08f70112c10ec044b04630112c00ac044b04b30112c1e34044b0a4b0112c0c6407a102118207808460be2021180ac80846131a0211843b8084601de0211807e8084608ca021182a881e3a027300b7009cc1d3c027303f3009cc0fdc027303fb009cc0ffc02730403009cc00b402730181009cc101402730401009cc0ff4027303f9009cc0fd402730005009cc063c02730b71009cc23f4027307ad009cc04640273010f009cc03ec0273005d009cc103c02730345009cc1984027304a5009cc162c02730415009cc104c02730209009cc0e0c027304c1009cc15e4027300d7009cc24fc027301390108c10c4042300f10108c20540423046f0108c2e84042307470108c1094042303f10108c0684042305f50108c1f64042302010108c083c042306a90108c0544042301a70108c2564042309550108c13fc0423019102ea4083e00b6020f802a8083e1252020f847e8083e0dea020f81958083e0876020f821f8083e11ee020f819b810e204030a7d0100c12440403002f0289406860c7201a18230815320273002d009cc103c02730345009cc2dc4027308fd009cc1eb402730181009cc101402730401009cc0ff4027303f9009cc035c0273093f009cc043c02730383009cc130402730209009cc1d3c027303f3009cc0fdc027303fb009cc0ffc02730403009cc0bfc027303f5009cc063c02730123009cc046402730661009cc12940273058b009cc105402730413009cc158c027300db009cc04e4034306a900d0c05040343015100d0c0ec40343089900d0c05ac034307db00d0c060c0343074100d0c13fc0343061100d0c261c0343083f02cc405ae02a2016b81cd805ae027a016b8332805ae0a02016b8212805ae03e20858809cc0e0c0273074f009cc0fcc027303f7009cc0fec027303ff009cc100c02730405009cc1004027303fd009cc0fe4027303f5009cc2dc4027308fd009cc1eb402730119009cc043c02730053009cc0154027304a5009cc162c02730929009cc104c02730411009cc103c0273085d009cc109402730a95009cc1aac027303a9009cc055402730135009cc066c027306c1009cc13440273084d009cc0e5c0fa900db80878036e081e00db81c18036e098200db80918036e023200db81a28036e082600db82f88036e0d0e00db848b8036e0e8200db81028036e040e00db83b68036e127600db80d6813aa01af074f006bc046401af010f006bc016c01af0413006bc0dfc01af0381006bc290c01af067f006bc093c01af08f7021d402de005a00b780c0802de000a00b7800d802de01ae00b781f9802de016e00db81fb8036e027200db80b58036e07f600db806d80686086203fe80c0c2dc4030308fd00c0c1eb40303012300c0c043c0303005d00c0c103c0303034500c0c1044030304a100c0c030c030305f100c0c1034030300fd00c0c15441139) (ReplayFast.packedGroup 3 0x20f81078089e0402022781828089e064e0227853c8089e08720227847b8089e0876022780158089e0bee022783268089e006a05108107c1d3c041f03f30107c0fdc041f03fb0107c0ffc041f04030107c048c041f00530107c1fbc041f07d90107c06a4041f05f50107c1834041f05f10107c07b416b5009d83a780276080a009d82008027607fa009d81fc8027616e2009d847e802760f5a009d802d8027600aa009d820780276068a009d8252802760b16009d804e8083e041e0227837a8089e06820227821d8089e11ee022783178089e08720227806a81c22013b0405004ec1004013b03fd004ec0fe4013b03f5004ec1294013b0b71004ec23f4013b07ad004ec0174013b00f1004ec11bc013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d802d8027600b2009d802980276081e009d81a280276094a009d8209802760822009d80c080276080a009d82008027607fa009d81fc8027607ea009d805b802760e9e009d81f98027607ee009d81fd8027607fe009d809c802760382009d82188027601e2009d840a8027608de009d83a38027607e2009d804e8083e0d52020f80a08083e02a2) (ReplayFast.packedGroup 0 0x9d800280276031e009d80fa8027616e2009d80168027611fa009d83d68027600ba))))
def a12 : List (Nat × Nat) := [(78,0x7803901c20ae04f0244100079038810406002f), (107,0x5fa0e2050413c09104001f40f207303880e005e01e), (109,0xeac7030e205041f00e4070833c10007d03c81c408202f), (181,0x3581a1c2f80e105e027412208503e81d00e2041), (192,0xd621c40780384100079038810406002f), (208,0x3ab1c0c2e00e404001f40f2071035019809e030), (256,0x6362aa04b815c09e037013c07c03b01800bc00c004), (264,0x38187102fc17809703901c20cf04001f00f207101f00e006002f), (274,0x1da8c6c5d10a082dc15c0a804001e40e203e01d80dc06002f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13f802b804fe081e013f81a2804fe094a013f82c5804fe1252013f820a804fe0826013f8208804fe027e01a381f98068e07ee01a381fd8068e07fe01a382018068e08ba01a382fa8068e0c0a01a384938068e083601a381d98068e034e01a384468068e14de01a380d18089e0fb2022784748089e11f6022784188089e14e20227821d8089e10ee0227837d8089e10f2022782d181952034f045d00d3c1814034f001b00d3c1984034f041900d3c17c4034f018f00d3c2dc4034f08fd00d3c1eb4034f012300d3c03ec034f005d00d3c103c034f034500d3c162c034f092900d3c104c034f041100d3c070c034f07db00d3c060c034f083100d3c240c034f087700d3c03bc034f06fb00d3c188c034f05ff00d3c0cbc034f047300d3c1b8c087d013f8330804fe0832013f80c7804fe01f6013f802e804fe00b6013f820a804fe0826013f80a7804fe0272013f83a6804fe0766013f847d804fe02a2013f85a2804fe022a013f80e3804fe027a013f809f8069e027601a783ea8069e02fe01a785928069e03f601a780d38089e106a022784d582882034f02b900d3c0ac4034f00ef02404028e031e00a385b88028e11fa00a383d68028e00ae00a383308028e094a00a382098028e082200a380518069e075201a7845f8069e162201a7808f8069e028e01a7849c80be2014704130051c0074014706610051c1064014705f10051c1284014704050051c1004014703fd0051c0fe4014703f50051c2dc4014708fd0051c1eb4014700570051c014c014700550051c103c014703450051c1294014700a300d3c0fcc034f03f700d3c0fec034f03ff00d3c100c034f05f500d3c0644034f0a5500d3c1f64034f06b700d3c2114034f047500d3c0fc4034f03dd00d3c0d7c034f036703a94064600b60191802a8064611fa019184468064614ee0191837a8064608720191847b810ea014704130051c0074014701d50051c1984014704190051c17c4014704a10051c07d4014701e70051c2dc4014708fd0051c1eb4014700610051c015c014700530051c0154014704a50051c103c014700b90051c1d5c014708c10051c1f0c01470adb0051c203c01470b790051c0f740147035f0051c11c4014700a30295402ee005a00bb8330802ee013a00bb820c802ee0be200bb8250802ee080a00bb8200802ee07fa00bb81fc802ee07ea00bb8002802ee031e00bb85b8802ee11fa00bb83d6802ee01f600bb802e802ee081e00bb81a2802ee094a00bb820a802ee082600bb8319802ee0176019183a780646042e0191853980646051e019181f98064607e2019181fb806460fb2019181fd8064607fe019181138064608620191807880646102a019185d08064604020191813b80646048a0191811b8064602a2019180d38064612aa019180c881752048b06610122c085c048b04190122c17c4048b04a10122c1014048b04010122c0ff4048b03f90122c0fd4048b0a730122c0fc4048b07d90122c1d3c048b005d0122c016c048b00590122c0154048b08fd0122c1054048b04130122c0784048b06f50122c15fc048b025f0122c00f4048b08f70122c195c04a1022783a78089e07e6022781fb8089e07f6022781ff8089e08060227822e8089e0cc20227810b8089e0832022782f88089e0942022782028089e0802022781fe8089e07f2022781fa8089e14e6022781f88089e0fb2022785b88089e0c66022781478089e1052022780c78089e11fa022783d68089e02320227802e8089e082a022782b18089e044e0245811b8091602a2024581d880916022a024580e4809160fb6024580b58091610fa024581c4812ca044f0b710113c18cc044f06610113c0a3c044f01ad0113c1d3c044f03f30113c0fdc044f03fb0113c0ffc044f04030113c085c044f04190113c17c4044f04a10113c1014044f04010113c0ff4044f03f90113c0fd4044f0a730113c0fc4044f07d90113c20a4044f08fd0113c1eb4044f01190113c017c044f005d0113c0154044f040f0113c0d14044f04a50113c104c044f06ef0113c0784044f06470113c0704044f059b0113c083c044f06ab0113c0554044f08bf0113c178c044f01cf0113c07c4044f063f031a4083e16e2020f8192818da0383011900e0c01540383041500e0c104c038306b500e0c01040d7100bb8016802ee0cc200bb820c802ee0be200bb8250802ee16e200bb847e802ee0f5a00bb8207802ee068a00bb800d802ee017601c182da80706086201c181ff8070607f601c181fb8070607e601c184cd80706037e01c1809482a720177002d005dc2dc401770633005dc082401770661005dc1064017705f1005dc063c017708fd005dc1eb401770057005dc12940177058b005dc02ec0383013900e0c0fcc038303f700e0c0fec038303ff00e0c100c0383045d00e0c17d40383060500e0c20c4038301a300e0c2234038301c300e0c1f6c030501a383308068e083201a382f88068e094201a382028068e080201a381fe8068e07f201a381fa8068e031e01a3820a8068e14de01a383ec8068e11d201a380a88068e076201a385388068e022a01a380e48068e0fb601a3836c8068e073601a3809e8068e03a6058c809cc063c02730661009cc053c0273074d009cc054402730115009cc13fc02730987009cc0654027301a30390402ee16e200bb8319802ee0cc200bb820c802ee0be200bb8250802ee080a00bb8200802ee07fa00bb81fc802ee07ea00bb80c7802ee03ea00bb80f3802ee023200bb802f802ee00ae00bb8029802ee00aa00bb8207802ee068a00bb8252802ee082600bb8208802ee03aa00bb800e802ee0b0600bb8377802ee023e00bb805b802ee07e600bb81fb802ee07f600bb81ff802ee080600bb822e802ee0b3600bb8302802ee003200bb8233802ee07ba00bb8418802ee0ec600bb8478802ee004a00bb835b802ee039200bb852a802ee091a0182805bc015c016f0053005bc1294016f040f005bc2dc4016f0757005bc2b6c016f0475005bc0f74016f052b005bc02ec0a65) (ReplayFast.packedGroup 3 0x1a383308068e042e01a3820c8068e0be201a382508068e080a01a382008068e07fa01a381fc8068e07ea01a385398068e07e201a383ec8068e064a01a385278068e04be01a3847b8068e161201a381288068e051e01a3807782bb2027f00bb009fc00b4027f0661009fc0274027f0419009fc17c4027f04a1009fc0014027f0415009fc006c027f00a3009fc04fc034705b500d1c10c4034702f900d1c0904034703ff00d1c0ecc034708e900d1c23ec034703fb00d1c08c4034702b300d1c0fdc0347065300d1c0fcc1335013f8016804fe0036013f8330804fe0832013f82f8804fe0942013f8202804fe0802013f81fe804fe07f2013f81fa804fe16e2013f847e804fe0f5a013f8091804fe00ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a3810b8068e083201a382f88068e094201a382028068e080201a381fe8068e07f201a381fa8068e14e601a381f88068e0fb201a383a78068e03c201a280d3c063c034f03a900d3c0554034f013500d3c066c034f04d100d3c173c034f039904a14068e00ba01a382098068e0c8e01a383a78068e07e601a381fb8068e07f601a381ff8068e0806) (ReplayFast.packedGroup 0 0x68e0cc2))))
def a13 : List (Nat × Nat) := [(81,0x3880e1064827812208003e01e009c04101800bc03e01d), (91,0x2e8071028209e04e02600fc07803001680a804e024010403e01a), (93,0x7803901c20ae04f024410007d038810406002f), (156,0xba01c40a083f01e00e4070833c1920c0048813807c030017808003e01c), (159,0x7803901c20ae04f024410007102080c005e01f), (200,0x2fd1744aa81c40a08244070030017808003e01d), (209,0x1c40a083f41c20ae04f02440f007101f00e006002f010007803a019), (211,0x3f41c20cf06482dc132091), (224,0x71028208003e815404001d), (263,0x710282057020809803a019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d90149c1e6c052705df0149c155405270a0f0149c071c052701c90149c2b3c052707dd03f5402fe16e200bf847e802fe0f5a00bf8091802fe081e00bf854f802fe00a600bf8132802fe0ea200bf83b6802fe00ae00bf8252802fe082600bf800e802fe0b3e00bf802a802fe091e00bf8087802fe01f600bf802f802fe068a00bf820a802fe082200bf82f5802fe0b3600bf8145802fe080a00bf834d802fe081600bf8200802fe036e00bf81fe802fe07f200bf81fa802fe0e9200bf8216802fe0fb200bf80de802fe06ba00bf839c802fe127e00bf80f9802fe017e0293827580a4e144e0a1a8127c104c049f00550127c123c049f08fd0127c2234049f01910127c2c3c049f03f90127c17ac049f03fd0127c10140801015d82078057616e2015d847e805760f5a015d8029805760cee015d81328057600ae015d8252805760826015d800e805760b3e015d802a80576091e015d800d8057601f6015d80308057600be015d81a2805760b16015d8494805760822015d80ae8093e0eae024f81d48093e026a024f81478093e049e029382da80a4e0862029382cd80a4e07fe0293834d80a4e07f6029383a580a4e07ee0293807a80a4e07e2029380df80a4e0fb2029380de80a4e063e029381ae80a4e017e0293849f80a4e15660293851380a4e09060293851b80a4e126206928127c2dc4049f04130127c1294049f08fd0127c1eb4049f06770127c103c049f00530127c0994049f07570127c1044049f03a90127c04d4049f028f0127c048c049f0a9f0127c006c049f00570127c072c049f01890127c053c049f024f0149c09d40515028f802b80a3e00aa028f80f780a3e0bb2028f833780a3e11ce028f80e780a3e039a04de8145c103c05170b710145c23f4051707ad0145c015c051704a50145c104c0517001d0145c167c051700550145c123c0517010f0145c03ec051700610145c017c0517005d0145c0d14051709290145c1d4c051703f10145c1f64051701bd0145c0c7c0517030d0145c0c1c0517035d0145c1ce4051700bf0145c02f405170ab30145c289c051708730145c17bc05170931058b40a260822028981d480a26082a0289820780a260eda028980db80a2612760289855180a260732028981e480a260332028983c980a2609be028982dd80a2602da028982aa80a2603e604ea813bc104404ef03a9013bc105404ef0413013bc1db404ef093b013bc2a8c04ef0a05013bc0e6404ef0199013bc07cc04ef04df013bc073c0ba102758208809d607520275820a809d6082602758207809d6081602758206809d60eda027580db809d6127602758551809d60732027580cc809d609be027580e7809d602da027582e8809d603e604ea8132c023c0d6d024f85b88093e094a024f847e8093e0f5a024f80a78093e0312024f82078093e00ae024f82098093e003a024f82cf8093e02ba024f802a8093e091e024f80ea8093e068a024f82c58093e111a024f80df8093e0386024f85878093e0656024f81fb8093e155a024f83dc8093e07f6024f80e38093e0626024f81ff8093e118a024f82018093e084a024f809a8093e0b36024f826c8093e0be2024f82058093e081a024f84b68093e033208028122c2dc4048b002d0122c23f4048b07ad0122c048c048b040f0122c19dc048b0a9f0122c006c048b01190122c043c048b00570122c0d14048b06610122c1294048b058b0122c104c048b01cb0122c0824048b09b50122c20dc048b09f90122c0e0c048b086b0122c140c048b04050122c1004048b03fd0122c0fe4048b03f50122c02ec048b013f0122c0fcc048b03f70122c0fec048b03ff0122c100c048b02ff0122c068c048b02450127c0594049f04310127c1db4049f04150127c1044049f093b0127c2dcc049f0a050127c1664049f01f30127c1a6c049f07390127c1d24049f07d90127c10b4049f08e902174091616e20245847e809160f5a0245808c809160826024581c1809160af20245808780916081e024582608091600b6024581a28091612520245844680916046e0245821d8091611ee0245821c809160efa0226811bc0ce40c79022784fb8089e0c2e022785b88089e11fa022783d68089e021e0227802c8089e0822022782078089e0d0a0227806a8089e0f62045680d1c19dc03470b7100d1c23f4034707ad00d1c014c0347040f00d1c1aec00e1013f85b8804fe0396013f8207804fe068a013f847e804fe0f5a013f81c1804fe0232013f8435804fe0176013f8209804fe13f2013f8087804fe106e013f8029804fe094a013f854e804fe002a013f835d804fe011e013f839e804fe009a013f8439804fe0c1a013f8505804fe161a013f8222804fe00220538805dc0e0c01770413005dc0464017709f9005dc103c0177010f005dc20dc0177005d005dc015c01770055005dc23f401770583005dc268401770999005dc177401770acb005dc2afc01770381005dc26a40177031d005dc11640177031f022340276000a009d85b880276005a009d847e802760f5a009d802e80276081e009d81a2802760cc2009d8252802760826009d820880276013a00bb820c802ee0be200bb8250802ee080a00bb8200802ee07fa00bb81fc802ee07ea00bb805d804fe027e01a383a78068e042e01a385398068e051a01a381f98068e07e201a381fb8068e0fb201a381fd8068e07fe01a381138068e0d5201a380f08068e034602378355808de02aa0237809a808de034e0237857e808de0862023782fb8097a044f074f0113c0fcc044f03f70113c0fec044f03ff0113c100c044f045d0113c1054044f03b30113c1984044f08290113c0c04044f028b0113c1064044f05f10113c1284044f04050113c1004044f03fd0113c063c044f0b710113c23f4044f07ad0113c0174044f005b0113c0164044f040f0113c0d14044f04a50113c162c044f04130113c1044044f01510113c23ec044f025f0113c2d5c044f04630113c20d4044f07a70113c04dc044f04270113c156c044f042b0113c075c0acd) (ReplayFast.packedGroup 3 0xbf8209802fe003a00bf82cf802fe049e00bf81f9802fe07ee00bf81fd802fe07fe00bf8201802fe00aa00bf8247802fe024600bf854f802fe003600bf8087802fe00c200bf802c802fe082200bf80e5802fe031200bf805f80a4e07520293809a80a4e051e029382f580a4e05160293820280a4e04ea0293820080a4e0392029381fe80a4e0cf6029384c980a4e07f2029381f480a4e141e0293821c80a4e00560293847b810ea017f040f005fc2dc4017f08fd005fc1eb4017f0053005fc19dc017f0265005fc0754017f0123005fc2a7c017f010f005fc0314017f0059005fc015c017f0055005fc1294017f058b005fc104c017f01cb005fc13f4017f0751005fc24ec017f00bf0149c02940527))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x40f005fc0d14017f0661005fc1294017f0413005fc1044017f001d005fc123c017f059f005fc0574017f03f3005fc0fdc017f03fb005fc0ffc017f00bf0127c10c4049f063b0127c17ac049f00350127c00e4049f066f0127c191c049f05510127c0d0c116500bf85b8802fe081e00bf81a2802fe11fa00bf83d6802fe0cee00bf802b802fe094a) (ReplayFast.packedGroup 1 0x5fc006c017f0677005fc2dc4017f08fd005fc1eb4017f010f005fc0174017f0057005fc0154017f))))
def a14 : List (Nat × Nat) := [(78,0x3c01c80e10570278122080038810406002f), (93,0x71028208003e81e40e206102600e006002f010007c03a010), (95,0xe203901c00c9057027812208003e01e40e204101800bc03e01d), (159,0x5d00e2024410007d03c81c40c204802080c005e01f), (209,0x35787101c008003c81c40b404101800bc03e019), (275,0x5540e202000f207103501980b405602a0104060029), (283,0x4b00fa07101d80bc05a005), (290,0xf0072038012208003e81e40e204802080c005e01f), (306,0x4600f206101b807c03a019), (314,0x76b0e204781c80d0067832413208e04401f80f804e01f008003e01d), (315,0xe204782000ff072034019e0c904c823811004e01f008003e01d), (324,0xd5c1c40b003fc1fa0e4068033c1920990470220100071030813804001d), (325,0xed45550e202000f20710308168082030017807c03a010), (327,0xa0832417009904401840b603e01d808003e01d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37841a800de08be00378387800de0ab6003780eb8159a006b002d001ac072c006b01e7001ac19dc006b015d001ac2a74006b03f3001ac0fdc006b03fb001ac0ffc006b0403001ac0914006b0b71001ac23f4006b07ad001ac048c006b040f001ac2a7c006b001b001ac043c006b00fb001ac0174006b005b001ac0164006b0057001ac0d14006b04a5001ac104c006b0411001ac0624006b0037001ac0594006b00ab001ac0d64006b0353001ac07bc006b05d9001ac177c006b093f001ac073c006b0017001ac00d401ab0039006ac283c01ab01c9006ac191c01ab0551006ac2a8c01ab00e5006ac17fc01ab0145006ac0ea401ab0135006ac239c01ab0399026f402ae005a00ab80e5802ae03ce00ab833b802ae02ba00ab85b8802ae11fa00ab83d6802ae024600ab8207802ae153e00ab8252802ae068a00ab800d802ae048a00ab801b802ae02ca00ab80c4802ae153a00ab81f9802ae07ee00ab81fd802ae07fe00ab8201802ae0cc200ab820a802ae014200ab805580356026a00d5806a805360372014d80db805360376014d84998053615de014d83f98053611ce0adc806ac04d401ab0411006ac0ea401ab08e9006ac072c01ab01e7006ac057401ab0b71006ac23f401ab07ad006ac048c01ab040f006ac2a7c01ab0165006ac24ec01ab076d006ac062401ab0a9d006ac0fcc01ab03f7006ac0fec01ab03ff006ac100c01ab02ff006ac006c01ab010f006ac017401ab0057006ac0d1401ab04a5006ac104c01ab00d500a6c25b4029b0aa300a6c2594029b01c900a6c0814029b016d00a6c1be4029b098b00a6c1544029b061500a6c1af4029b089700a6c07b4029b0a0b049f40356075200d580f580356073200d580cc803560b3200d582f58035609be00d5834d80356080a00d580b680356080200d582758035607fa00d580f98035607f200d5839c8035607ea00d583ec803560e92042e8050c017c0143040f0050c0d2c014308710050c0094014100ab80e5802ae005a00ab80f3802ae0cee00ab80ae802ae093a00ab85b8802ae11fa00ab83d6802ae024600ab8207802ae153e00ab8252802ae068a00ab800d802ae048a00ab801b802ae02ca00ab8330802ae0b1600ab820a802ae082200ab8055803560a0600d582058035616e600d580f581d4a0157076d0055c06240157001b0055c2dc4015708fd0055c1eb4015700570055c1294015704150055c1044015703b30055c06dc015700ab006ac25b401ab0aa3006ac259401ab01c9006ac06d401ab0731006ac24d401ab07d9006ac16a401ab039b006ac04f401ab019f006ac05340a1100ab854e802ae07e600ab81fb802ae07f600ab81ff802ae080600ab817f802ae16e200ab847e802ae0f5a00ab8087802ae00ba00ab802d802ae00b200ab8208802ae081e00ab80f5802ae0b3200ab82f5802ae080a00ab8200802ae07fa00ab81fc802ae015600d5841c803560d0a00d583c88035601aa015f83d881e3a006f0189001bc2a74006f03f3001bc0fdc006f03fb001bc0ffc006f0403001bc048c006f040f001bc2a7c006f01e7001bc043c006f00fb001bc0174006f005b001bc0164006f0057001bc23f4006f0413001bc1044006f088d001bc070c006f0303001bc1f6c006f003700afc0d6402bf035300afc07bc02bf05d900afc24fc02bf01cf00afc00d402bf003900afc283c02bf064700afc154402bf00e500afc17fc02bf040d00afc051402bf0aa300afc0ea402bf013500afc239c02bf0399026f4039601f600e5802e80396106a00e5807580396018e00e582b980396090200e5828c8039609e600e58072814ea028b018900a2c1054028b040f00a2c102c028b040d00a2c06dc028b093b00a2c2a8c028b00ab00a2c0fe4028b03fd00a2c1004028b040500a2c1284028b09a500a2c1914028b048300a2c10a4028b06f100a2c1204028b051900a2c1084028b01db00a2c16f4028b01ff03e2402ae079200ab820a802ae076600ab854e802ae095a00ab8209802ae082200ab81fa802ae087200ab8353802ae11ea00ab847b802ae074e00ab80d5802ae074a00ab821d802ae09d200ab80eb802ae03fe0540801bc103c006f0411001bc104c006f005d001bc043c006f0123001bc2a7c006f0a9d001bc0fcc006f03f7001bc0fec006f03ff001bc100c006f08fd001bc2234006f01c3001bc00dc015707db0055c0c14015703030055c0624015701e70055c016c015700570055c12b4015704150055c0284015701870055c17ac0157059b0055c0ea4015701350055c1014015705f10055c10040157040b0055c1034015703fd0055c0ecc015701b70055c1db40157093b0055c2a8c015703f90055c0e64015703c90055c0664015704850055c137c015707930055c075c015701cf0055c05140157016d0055c10940157041f0055c13ac015701f30055c0f4c015701d30055c00f40157016f0055c12dc0157015f021d40286018a00a1802f80286081e00a1804080286003200a1805580286020600a1831f802860ae200a181e6802860a4200a182788028600f200a180508149a006f01eb001bc0d3c006f098b001bc2834006f096d001bc0404006f00370127c0334049f040d0127c191c0bd90187824e8061e0fb6018780c48061e082a018782088061e0bd6018783a98061e080a018782058061e081a018782008061e0766018780db8061e1276018785518061e07fa018781e48061e07f2018781fa8061e0d4e0187834e8061e0356018780e98061e0296018782748061e0fea018783ea8061e02fe018784f58061e030e024f80f98093e078a024f81e98093e1266024f80e78093e02b604ce80aec2dc402bb08fd00aec1eb402bb010f00aec017402bb005700aec014c02bb040f00aec0d1402bb04a500aec162c02bb041300aec005402bb07bf00aec1aec02bb008f00aec226402bb073d00aec203402bb087300aec183402bb04bf00aec282c02bb08d900aec168402bb00cd00aec111402bb064700aec0c9c02bb045700aec0c2c0a71) (ReplayFast.packedGroup 3 0xab81ff802ae080600ab808c802ae00aa00ab81a2802ae082600ab85b8802ae0dde00ab80e0802ae11fe00ab8202802ae080200ab81fe802ae07f200ab806b802ae127e00ab801b802ae132a09fa801bc1174006f0119001bc043c006f0435001bc17f4006f01030343400d6013a00358002800d603ce003585b8800d6005a0035847e800d60f5a0035802e800d600b600358207800d6068a003582c5800d6082600358208800d603960035833b800d6003600358122800d6017e003580ae800d6153a003581f9800d607ee003581fd800d607fe0035801a800de0b7e00378218800de080200378250800de0c86003785af800de07fa003781fc800de08720037847b800de026e0037821d800de08c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb71005fc23f4017f07ad005fc0464017f0413005fc0e0c017f0579005fc043c017f040f005fc1304017f074f005fc0fcc017f03f7005fc0fec017f03ff005fc100c017f005d005fc0164017f04a5005fc1edc017f0b6f005fc1b34017f08f7012d402ae021e00ab8016802ae081e00ab81c1802ae098200ab83a7802ae07e600ab81fb802ae07f6) (ReplayFast.packedGroup 0 0x17f))))
def a15 : List (Nat × Nat) := [(26,0x78039015c09e04882000f207102080c005e01f), (27,0x75635785041c007d03c81c40c005a02a00ec070037), (80,0xe2050410007c03c81c40c205a02b8138090038017808003e01c), (85,0x141078038013c09104001f40f207102080bc03c01d), (95,0x1c407002b813c09104001f40f2071030010406001e), (114,0x1c40a082000f807903b01c40d4067032015809c04801800bc04c006), (174,0xe202000f20710308120082030017807c032010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d0040c00d4010300ab0040c1d3c010303f30040c0fdc010303fb0040c0ffc010300050040c2dc40103002d0040c23f4010307ad0040c043c010300c50040c01840103005b0040c0154010304a50040c104c010304110040c103c010300bf0040c0204018f00950063c007c018f066f0063c1904018f03430063c1304018f00310063c031c022f0431008bc2d7c022f0645008bc092c022f0463008bc23dc04b100c780168031e082600c7847e8031e094a00c785b88031e0f5a00c780308031e000a00c7804e8031e006a00c780558031e017e00c780408031e003e00c780188031e021e00c782078031e00aa00c783378031e068600c782608031e039a00c7819f8031e0f3600c780e38031e107600c780f78031e06b200c781a28031e0f0600c7807d8031e00b600c782c58031e082200c780c48031e018e011781d48045e026a011784738045e09a20117826f8045e028e0117849a8045e022e015f842f8057e019a015f82318057e131e015f80af8059610060165812b8059611ee024880afc094c02bf08f701304045e026a011783a78045e07e6011781fb8045e07f6011781ff8045e0806011780878045e018a011783308045e081e0117806a8045e0bfe011784598045e0f1e011784018045e084a011782aa8045e0c42011782068045e127600d68063c1ab4018d003180188045e022e03e8806ac1d3c01ab03f3006ac0fdc01ab03fb006ac0ffc01ab0403006ac016c01ab0661006ac2bbc02c900c780ea8031e00ba00c782098031e082200c782078031e0d5600c7827e8031e16c600c782e38031e168a00c780158031e039200c782498292a01030b710040c103c010303450040c23f4010307ad0040c1e0c0103074f0040c0fcc010303f70040c0fec010303ff0040c100c0103010f0040c03140103005b0040c1294010304130040c01c4010300c70040c03540103008100afc040c02bf087300afc12fc02bf052d00afc154402bf034100afc029c02bf043100afc092c02bf064500afc23dc02bf0669012c4029e00ea00a7805381f1a01ab074f006ac0fcc01ab03f7006ac0fec01ab03ff006ac100c01ab00fb006ac018401ab005f006ac017401ab0413006ac166c01ab05eb006ac1a6c01ab0405006ac10c401ab0401006ac03c401ab0075006ac0ff401ab0815006ac1cec01ab03f9006ac10e401ab03f5006ac23dc01ab0747006ac10ec01ab03f1006ac00ac01ab0a31006ac1f64149500c783a78031e16e200c7847e8031e0f5a00c780878031e018a00c7802e8031e081e00c781a28031e094a00c7806a8031e0fde00c783568031e018e015f81aa8057e0102015f80818057e0152015f849f8057e10e6015f825f8057e0a5a015f82728057e0aa2015f83ad8057e0406015f80fd8057a018f0b710063c103c018f03450063c23f4018f07ad0063c1e0c018f074f0063c0fcc018f03f70063c0fec018f03ff0063c100c018f01230063c043c018f00550063c1294018f059b0063c17ac018f069b0063c031c02df031f00b7c0c8c02df035d00b7c28d402df057b00b7c07c402df042500b7c28bc02df014500b7c086402df098d00b7c216c0f1d00d583a78035607e600d581fb8035607f600d581ff80356080600d585b88035611fa00d583d680356021e00d580628035600ba00d5802d80356081e00d581a280356094a00d58209803560c2e00d584fb8035601aa016f8063805be06aa016f8040805be0206016f849f805be10e6016f825f805be0a5a016f8272805be0aa2016f81a0805be0406016f80fd805be0152016f80b2805be02be016f8206805be04aa016f82f6805be11ee016f83348098a02cb074f00b2c0fcc02cb03f700b2c0fec02cb03ff00b2c100c02cb041300b2c102c02cb025300b2c17b402cb08f700b2c19a404c100a982c5802a60152090280afc105402bf03b300afc04d402bf056300afc0fcc02bf03f700afc0fec02bf03ff00afc12b402bf041300afc104402bf093b00afc053402bf04a100afc101402bf00d700afc100402bf096d00afc0ff402bf06c500afc0fe40871014d849d8053608fa014d8387805360852014d850d8053603fa014d83238053602fa014d80ec8251a018f05630063c23f4018f07830063c100c018f01e70063c0174018f040f0063c166c018f05f10063c102c018f014d0063c0db4018f03710063c03ac018f00c700afc040402bf002700afc15cc02bf00e500afc0c6c0a49014d82018053611fa014d83c1805360b36014d82f8805360bd6014d809180536021e014d820780536028a014d820680536131a014d80778053601fa014d8232805360aa2045680a2c04d4028b041100a2c0ea4028b056300a2c043c028b00c500a2c1054028b040f00a2c1db4028b01b700a2c24ec028b00d700a2c25b4028b096500a2c0e5c028b016d00a2c286c028b04df00a2c24fc028b01ed05054035e082a00d780db8035e0eda00d782088035e075200d782078035e079200d781cc8035e033200d7826f8035e0f2600d780b68035e084a00d782758035e03e60554806ac043c01ab005d006ac016c01ab0413006ac104401ab040f006ac1aac01ab086d006ac0fd401ab0b63006ac12fc01ab03f9006ac088401ab03fd006ac118c01ab002b006ac100401ab0a4b006ac101401ab0025006ac191c0c8900bf83a7802fe07e600bf81fb802fe07f600bf81ff802fe080600bf822e802fe16e200bf847e802fe0f5a00bf8087802fe00ba00bf802d802fe00b200bf8252802fe082600bf8207802fe086a00bf8410802fe0eb200bf85b7802fe127e00bf847b802fe04b600bf8231802fe005600bf841a802fe0f6e00bf844b802fe149600bf818c8191a0157074f0055c0fcc015703f70055c0fec015703ff0055c100c01570b710055c00b4015708fd0055c1eb4015701190055c043c015700530055c24a4015704130055c103c015700ab005fc02fc01ab09b5006ac27e401ab0405006ac100401ab03fd006ac0fe401ab03f5006ac050401ab09f5006ac1b5c00e1) (ReplayFast.packedGroup 3 0x117802e8045e00b6011782098045e0822011782078045e07ea011785b18045e07f2011781fe8045e0802011782028045e0b8e011785af8045e0b8a011782318045e106a011783218045e0942011784dd8045e0e1e011780d78053200e30b710038c23f400e307ad0038c043c00e300530038c24a400e309f50038c1b5c00e100c783a78031e07e600c781fb8031e07f600c781ff8031e080600c7822e8031e16e200c7847e8031e0f5a00c780878031e00ba00c7802d8031e00b200c782078031e068a00c782528031e0b1600c782098031e082200c7821a8031e104200c785b78031e127e00c7847b8031e026e00c7812d8031e08c600c7841a8031e167e00c783878031e0ab600c780eb8159a0103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ad007bc043c01ef00c5007bc017401ef0053007bc103c01ef0345007bc129401ef058b007bc104c01ef01cb007bc158c01ef0117007bc050401ef008f007bc1bf401ef080d007bc236401ef0071007bc12fc01ef0a0b007bc220401ef00cd007bc191c01ef00f700afc11bc02bf052500afc151402bf044d00afc0c5c0a6d011780918045e021e) (ReplayFast.packedGroup 1 0x7bc1d3c01ef03f3007bc0fdc01ef03fb007bc0ffc01ef0403007bc2dc401ef002d007bc23f401ef))))
def a16 : List (Nat × Nat) := [(24,0x9d01ac0b603e01e00ec05e01a), (56,0x35787101c008003c81c40c205a02080c005e019), (64,0x78039015c09e04882000f207102080c005e01d), (83,0xb002000e206102c015c09e01d), (84,0xe202000fe071030815c08202f), (85,0xf007002b813c09104001f40f207102080c005e01e), (95,0x3880e0057027812208003c81c40c004101800bc03c01d), (99,0x7101c80e006482b813c09104001e40e206002080c005e01e), (106,0x7102820fc04f024410007c03901c40cc06401800bc04801e), (107,0x3581a1c38816007f83f41dc0d50648264110080038818404001d), (123,0x7803901c00cf064827812208003c81c40c204101800bc03c01c), (162,0x3819ac0d0e1c40a083fc1fa0e4067832413209104001e40e206603080e004001d), (166,0x3ab1c0c2f012e07f83a01c80cf06482dc10007903881980c803e01d80e006002f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16581fa8059614e6016581f8805960fb20165808c8059600ba0165802a80596094a016582c580596082a0165820980596081e016580f0805960dde016583cd805960c8e0165847080596051a016580e38059609460165812f805960766016585758059611ee025080afc198402bf082900afc1d3c02bf03f300afc0fdc02bf03fb00afc0ffc02bf040300afc117402bf04b300afc0c0402bf041900afc17c402bf04a100afc101402bf040100afc0ff402bf03f900afc0fd402bf005d00afc016c02bf005300afc104c02bf041100afc103c02bf00eb00afc050402bf05a700afc071402bf010500afc17fc02bf042b00afc20e402bf025100afc23dc02bf056700afc097c02bf01d70334404160e9e010581f98041607ee010581fd8041607fe01058201804160cc20105810b804160832010582f880416094201058202804160802010581fe8041607f2010581fa8041614e6010581f8804160fb20105802e80416081e010581b880416106a010580138041604be010585768041611ee02508075c198401d708290075c1d3c01d703f30075c0fdc01d703fb0075c0ffc01d704030075c117401d704b30075c085c01d704190075c17c401d704a10075c101401d704010075c0ff401d703f90075c0fd401d70a730075c0fc401d707d90075c017c01d7005d0075c015401d708fd0075c105401d704130075c103c01d701e10075c191c01d708e10075c0f4401d704a30075c097c01d7003d0075c23dc01d708690075c094401d7059b0075c1f0401d701050075c24240ae5008185b88020611fa008183d68020600ae0081820780206068a0081833080206094a0081833b80206003600818040803ae01d6015f82da8057e0482015f84748057e0462015f83df802f201d7001b0075c19dc01d706610075c106401d705f10075c128401d704050075c100401d703fd0075c0fe401d70b710075c23f401d707ad0075c048c01d700fb0075c018401d7005d0075c015c01d704a50075c105401d704130075c072c01d7015f0075c0d6401d707bf0075c008c01d708790075c00c401d7093d0075c2a7401d70aaf0075c0fcc01d701170075c0fdc01d700f70075c0fec01d701f90075c20d401d700eb00b2c0ffc02cb093300b2c10ec02cb040300b2c1acc02cb08f700b2c117402cb042500b2c10e402cb07c102404057e0312015f800d8057e0cc2015f820c8057e0be2015f82508057e080a015f82008057e07fa015f85b88057e11fa015f83d68057e0246015f802f8057e00ba015f82078057e068a015f82528057e1252015f80608057e153a015f81f98057e07ee015f81fd8057e07fe015f82018057e05fe015f822e8057e1146015f83028057e022e015f82598057e01ee015f843b8057e004e015f84188057e0c36015f82928057e0b32015f80e482a8a022f03f9008bc016c022f0059008bc104c022f040f008bc118c022f043b008bc23dc022f062f008bc212c087100f78330803de083200f781f9803de07ee00f781fd803de07fe00f78201803de114600f78180803de08ba00f78302803de031200f782f8803de094200f78202803de080200f781fe803de07f200f785b8803de11fa00f783d6803de00ba00f78252803de082600f78208803de081e00f782ff803de084e00f7841c803de0ce600f7837d803de085600f7821c803de039200f78418803de035e00f780be803de026e00f7858e82a8a018306770060c1984018304190060c2dc4018308fd0060c1eb4018300fb0060c017c018300570060c014c0183040f0060c0d14018304a50060c24a4018304150060c1aec018300bd0060c100c018303ff0060c0fec018303f70060c0fcc018301290060c1d34018303b10060c031c018307530060c0fc4018307d90060c0c7c018303230060c0d74018307390060c1834018300c1007bc03a401ef0ab3007bc289c0bdd00e985b8803a611fa00e983d6803a600c200e98207803a6068a00e98252803a60b1600e98074803de126206928063c0314018f00570063c014c018f05470063c1b7c018f059f0063c0734018f01f10063c074c0c9100bd8029802f6081e00bd835d802f600ae00bd8429802f60cc200bd820c802f60be200bd8250802f6080a00bd8200802f607fa00bd81fc802f607ea00bd8062802f6082a00bd82eb802f60e1a00bd82cd802f60e0200bd82ac802f6002200bd836f802f6039a00bd8193802f603a600bd8248802f603e200bd8537802f6076206488040c1984010304190040c17c4010300570040c0154010304130040c103c0103001d0040c123c0103059f0040c026c0103059b0040c02040b69009b83308026e0832009b82f88026e0942009b82028026e0802009b81fe8026e07f2009b81fa8026e018a009b802b8026e00aa009b82098026e0822009b83df8026e012a009b80528026e0bb2009b83378026e037a009b82908026e039e009b80e68026e14e2009b80f68026e0752009b809a8137a010301890040c103c010300570040c104c0103001d0040c167c010300550040c123c010301d50040c1984010304190040c17c4010300c50040c014c010305cb0040c166c010307530040c1814010304030040c0fc4010309270040c0ffc010301bd0040c0fec0103009b0040c0fdc0103041b0040c0fcc010301bf0040c053c010307d90040c0c84010307390040c2144010300bd0040c20c401030adb0040c04d405110035804e800d6000a003585b8800d6005a0035847e800d60f5a00358087800d6018a0035802e800d600a600358252800d60b1600358209800d6081e0035801a802060e9e008181f98020607ee008181fd8020607fe0081820180206010200c78063803de01ee0117808b8057e0282015f80478057e101a015f846c8057e00e2015f825f8057e1102015f80668057e0c8e015f803a8057e0c8a0430808bc03ec022f005d008bc1044022f03f5008bc2d8c022f03f9008bc171c022f03fd008bc20d4022f0401008bc1014022f05bf008bc1284022f0643008bc117c07b1) (ReplayFast.packedGroup 3 0xb71001ac00b4006b08fd001ac1eb4006b00fb001ac0314006b0061001ac103c006b0345001ac1984006b04a5001ac0274006b00350040c1064010305f10040c1284010304050040c1004010303fd0040c0fe4010303f50040c020401ef074f007bc20a401ef0281007bc0fcc01ef0117007bc0fdc01ef03fb007bc0ffc01ef0403007bc117401ef0427007bc12cc01ef015f007bc059401ef0141007bc041401ef05ff007bc24b401ef0075007bc03dc04f501658330805961052016585b88059611fa016583d6805960832016582f880596094201658202805960802016581fe805960e9e0165808b8059607e6016581fb8059607f6016581ff8059608060165822e8059609660165810b8059607f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18f0040c079c010300570040c1294010304130040c104401030b710040c0204013b0757004ec0ea4013b0155004ec22fc013b0497004ec2c44013b0b03004ec0e6412810081820980206003a008180ea8020600ae008180298020600aa0081825280206081e008185b88020603a20081835b80206108a008185bb8020606be00b6801ac0014006b) (ReplayFast.packedGroup 0 0x103))))
def a17 : List (Nat × Nat) := [(26,0x1e00e40570278122080038810406002f), (64,0x2e80710282100070832413c09103f01e00c005a02080bc03e01d), (77,0x3881410648244100078030816c07c030017808003e01d), (94,0x1abc3881410700244100078030816807c02f010007c038019), (96,0x1c407002441000780388168082030017807c038019), (99,0xa082f013a09104001840ae03e01b808003e019), (116,0x1c404001c40d605002080c005e01a), (117,0x1c40a082b813c09103c01c40c806102d00f8070030017808003c01d), (130,0x38814104f02440f0071037019c07c03801800bc03c019), (139,0xc6c5d10e2050415c091038819408202f), (178,0x3880ae04f024410007803881840b604101800bc03c01d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af82d7806be07f601af81ff806be080601af822e806be082601af8208806be086a01af8115806be0be201af81d4806be026a01af8473806be035e01b98162806e6031201b9813a806e6039201b983ed806e611e201b980e781852035f062500d7c1014035f040100d7c0ff4035f043d00d7c0fcc035f029500d7c104c035f001d00d7c103c035f08bd00d7c0f7c035f0b1b00d7c283c035f06f500d7c0a6c035f08f701534061e08260187800e8061e16e20187847e8061e0f5a0187802b8061e00aa018782528061e081e018780c3806be07e601af821e806be07fa01af8200806be080a01af8312806be091e01af82cf817aa030f040f00c3c2dc4030f08fd00c3c1eb4030f005300c3c16bc030f03fb00c3c0ffc030f040300c3c03c4030f041300c3c0074030f012b00c3c048c030f010f00c3c015c030f005500c3c0d14030f04a500c3c1d5c030f018700d7c123c035f059f00d7c166c035f05eb00d7c1a6c035f040500d7c1d2c035f040100d7c0fc4035f03fd00d7c10f4035f019500d7c163c035f019f00d7c06bc0373099100dcc1f9c037300fd00dcc24fc03730551032e406be0be201af8205806be031201af809a806be082201af81d4806be021e01af802b806be082601af8207806be081a01af813a806be039201af83ed806be028a01af8478806be072e01af825f806be039e01af80f68137a033f012b00cfc2dc4033f08fd00cfc1eb4033f011900cfc043c033f041300cfc103c033f038300cfc2664033f000700cfc130411c90195820980656003a019580958065616e20195847e806560f5a019580878065600b60195802c8065600ae0195802a80656081e019581a280656094a019582c5806560ece019581ef806560e66019583ec80656141e0195853e806560b6e0195837a8065611ee05b880c3c04d4030f041300c3c0074030f05af00c3c0fec030f03ff00c3c100c030f045d00c3c048c030f010f00c3c015c030f041100c3c103c030f02cd00c3c10d4030f093f00c3c17c4030f015f00c3c23c4030f03df00c3c0724030f02c500c3c0624030f016f00c3c09d4030f098d00c3c03f4030f05a300c3c1544116d016f802a805be0b06003680afc043c02bf005500afc006402bf003900afc17f402bf032d00afc15240ad900f1842481ada01630b710058c00b4016308fd0058c1eb4016300570058c1984016304a50058c162c016304130058c103c0163018f0058c02040163012f0058c0054016309e90058c03c4016303db0058c1014016301ef0058c008c016301f30058c02c402bf040100afc2a3c02bf06d900afc163c02bf03fd00afc072402bf043d00afc0fcc02bf074d00afc054402bf081f00afc045402bf05cf027f404be0256012f82e1804be07ea012f85b8804be005a012f847e804be0f5a012f8252804be082a012f8208804be153a012f80f4804be07e6012f821e804be07fa012f8200804be080a012f8250804be0186012f85a5804be0be2012f840e804be0876012f85b0804be0766012f847b804be11f602388078c063c01e3012b0078c16bc01e303fb0078c0ffc01e304030078c048c01e301190078c017c01e300570078c014c01e306610078c129401e3058b0078c23f401e3040f0078c2dc401e300150078c27a401e3071f0078c226401e304050078c166c01e304010078c17c401e303fd0078c10f401e303f30078c1d3401e301510078c027c01e3058f0078c03c4025f020b0097c2a0c025f081d0097c2c64025f01ed0097c221c025f01f302e7403c6082a00f181d8803c602a200f180c7803c602b200f18206803c6070600f180b5803c60fb60114804fc1054013f03b1004fc015c013f058b004fc2dc4013f09e9004fc04ac013f0123004fc0464013f08fd004fc104c013f0411004fc103c013f0699004fc15dc013f01d3004fc0104013f0565004fc1094013f0907004fc102c013f0a61004fc06a4013f03a303244020603ea00818095802060b5e008181fd8020607fe008182018020616e2008180168020611fa008183d680206094a008180e58020602ce00818202802060802008181fe80206087a008181f980206013e008183ab8020601ee0080804fc1014013f0401004fc0ff4013f043d004fc104c013f001d004fc015c013f0411004fc0554013f019b004fc047c013f0233004fc0f7c0b1d0081820980206003a008180958020616e20081847e802060f5a0081802b8020600a60081802a80206081e008181a280206094a008182c580206002a0081835b802060986008184228020616f20081838f80206064a00818373802060db2008182bb802060cd6008182e980206149a00818189802060a6a0081824880206013e0081803b811c2006b0005001ac2dc4006b002d001ac23f4006b07ad001ac1984006b00350040c04ac0103012f0040c020401e3074f0078c0364050100818097802060256008185b880206005a0081847e802060f5a0081820780206068a0081833080206010200f18542803c608ba00f18201803c607fe00f181fd803c607ee00f181f9803c614b200f180df803c602520a9c8040c04bc0103012b0040c29fc0103020d0040c2dc40103002d0040c23f4010307ad0040c015c010306610040c1294010304130040c10440103018f0040c0364010300f10040c020402bf00f700afc1d5c02bf03a900afc055402bf08bf00afc125c02bf0b1100afc2c0c02bf039904a0403de082600f7800e803de00ae00f7802a803de108a00f781b3811d201e3002d0078c198401e30b710078c23f401e307ad0078c036401e3012b0078c049c01e3020d0078c129401e3058b0078c105401e30a9d0078c1d3401e303b10078c027401e300f1007bc271401ef02f9007bc240401ef0949007bc06dc13c900f185b8803c611fa00f183d6803c600ba00f1802b803c6094a00f1820a803c6082600f18207803c6002600f18078803de0aee00f7801e8144a013b074d004ec0544013b018f004ec158c013b0987004ec04e4013b0195004ec06ac0e41) (ReplayFast.packedGroup 3 0x80d00d7c166c035f05eb00d7c21cc035f04bf00d7c282c035f060d00d7c0334035f069b00d7c1014035f045700d7c1004035f066900d7c0ff4035f043d00d7c16dc035f08f702dc4061e0b5e018781fd8061e07fe018782018061e094a018782c58061e11fa018782078061e16e20187811d8061e11d2018781158061e0e3e0187844c817f2002f012b000bc2dc4002f08fd000bc1eb4002f0123000bc0464002f010f000bc016c002f0059000bc015c002f0055000bc1294002f058b000bc104c002f0411000bc103c002f0187000bc21e4002f00f7000bc1bbc002f01af000bc1764002f05df000bc2c3c002f079b000bc005c0373031d00dcc12440373075500dcc0ea4037301350147406be03de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x40300d7c2dc4035f08fd00d7c1eb4035f010f00d7c016c035f005300d7c103c035f034500d7c1294035f058b00d7c104c035f071f00d7c2264035f084900d7c27d4035f) (ReplayFast.packedGroup 0 0x1b985b8806e600ea01b980568247a035f012b00d7c16bc035f03fb00d7c0ffc035f))))
def a18 : List (Nat × Nat) := [(11,0x3880e4070032415c09e04881e40e204101800b803e01d), (26,0xf007202b813c091038810406002f), (64,0x7803841920ae04881e40e204101800b803e01d), (78,0x5d00e205042000f0072038419e0c9060024407c030017808003e01c), (79,0x76b34387102820e104e82440f2071027810403e019), (88,0x7803901c20c905702440f207102080c005c01f), (120,0x6af08c03800f205a01b807c03a019), (123,0x71028205b020807c03a019), (151,0x7803841a00ae04881e40e204101800b8038018), (175,0x1abc2820e005b82000f206002d00ec070037010007c03a017), (183,0x1d58d5e14107001f40f2071030016807603801b808003e01d), (195,0x1c408c038015c09104001e40c005a02080b803e01c), (202,0x18d8bf057e0e202b813c09103c81c40c204f02080c003e01d), (207,0x1c0cbf01c404881f40f2071030810406001d), (215,0x1c407002b812207903881840b404101800b803e019), (220,0x32f8580100071030813c08201f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23f0037c2a7400df006f0052c0834014b0a7f0052c049c010d006f8016801be082a006f81d8801be02a2006f80c7801be0cc2006f820c801be0be2006f8250801be0b5e006f81fd801be07fe006f8201801be16e2006f847e801be0f5a006f808c801be00a6006f82c5801be081e006f8010801be0592006f801e801be03d6006f82ce801be06c2006f84a1801be1296006f80f6801be0b9e006f816e801be09fe006f80b5825b2007b0151001ec063c007b0661001ec1064007b05f1001ec1174007b0605001ec048c007b0057001ec1054007b0597001ec166c007b0953001ec168c007b013d001ec20c4007b07db00c140086081e0021800a80086082a002181d8800860cc20021820c800860b5e002181fd8008607fe00218201800860be20021825080086080a002182008008607fa0021821e8008607e6002184cd8008611460021816d8008608ba002185b88008611fa002183d68008601f60021802f8008600b60021802c8008600ae0021802980086068a0021825280086125200218209800860aee002180e9800860042003d801e801be0aca006f853c801be0586006f814f801be0f92006f80378029601be00a5847b802960f7600a581558029608f604a2804ac07d4012b0661004ac1064012b05f1004ac1284012b0405004ac1004012b03fd004ac10f4012b03f3004ac086c012b02db004ac072c012b0775004ac079c012b0057004ac014c012b0055004ac1294012b0413004ac1044012b040f004ac2dc4012b01d5004ac0074012b0075004ac0b24012b011f004ac08bc012b0adb004ac1f0c012b0475004ac0d94012b035f0300401d608260075800e801d603aa00758252801d616e2007581ef801d6008e007580e7822fa002f0035000bc170c002f03f5000bc0014002f0b71000bc00b4002f08fd000bc1eb4002f0123000bc043c002f00c5000bc014c002f040f000bc0d14002f04a5000bc162c002f0415000bc104c002f0411000bc04ac002f0017003ac1d3c00eb026f003ac0fcc00eb093f003ac10f400eb03fd003ac100400eb0405003ac128400eb0079003ac09ac00eb09b5003ac09c400eb00a5003ac025400eb0141003ac023c00eb080d003ac21cc00eb04bf003ac220400eb00cd003ac091c00eb00750058c26ec0163070f0058c09a40163093b0058c286c0d91009580f78025606a6009581a68025604d6009583a78025607e60095821e8025607fa0095820080256080a009582e18025607ea009580628025600aa009580ea80256012a00b18337802c60f7a00b18320802c6039a00b181d4802c6026a00b18473802c604d200b18268802c609be00b180a3802c602d200b180b6802c60b5600b18401802c604ce00b182aa802c603e600b182f4802c604e600b1849d802c6036e04ea8052c00b4014b00790052c09ac014b074f0052c0fcc014b043d0052c0ff4014b04010052c1014014b012b0052c170c014b03f50052c043c014b00530052c1984014b04a50052c162c014b09290052c23f4014b040f0052c2dc4014b00a50058c0504016308990058c27d4016306d702f54029600f200a58135802960e9e00a581f980296087a00a581fe80296080200a5820280296094200a5813780296127e00a5809580296024600a5808780296018a00a5820780296068a00a582528029611fa00a582088029616e200a583c1802960bd600a583b780296020600a5843980296097e00a58053802960aa200a58123802960e1e00a5813480296137600a580d980296036206c8803cc1d3c00f303f3003cc10f400f303fd003cc100400f30405003cc128400f305f1003cc09bc00f3093f003cc085400f3012b003cc048c00f3010f003cc103c00f30345003cc129400f30b71003cc07d400f300c3003cc09cc00f3081d003cc263400f300fd003cc269400f30551003cc2a2c00f304e5003cc197400f3061f003cc0e1c00f30365003cc276400f307a1003cc0dac0c1d001780958005e006a001782e18005e07ea001780028005e16e2001780168005e11fa001783d68005e02460017808c8005e021e001780628005e00b60017802c8005e00ae001782078005e068a001782528005e0b16001782568005e082a001782098005e0822001780588005e002e007980dd801e6069a007981ac801e6127e007980c2801e60f7e00798052801e613f2007982ec801e60bbe0079854e801e6039e0079801c801e6141e007980e4801e607e6007982a8801e608720079821e801e611ee007981d3801e6026e007981fe801e6087600798200801e603720079859d801e6080a007980c4801e60942007984dd801e61546007982f8801e608520079847a801e60816007981d9801e6036e007981e4801e6074a007980eb801e60cd200798322801e608420079825f801e60cb2007980f6801e60abe0079826f801e60f260079803c808a2030b005700c2c048c030b0b7100c2c21e4030b041300c2c008c030b011900c2c23f4030b041500c2c103c030b023b00c2c0b4c030b08e900c2c0ec4030b022b00c2c1b64030b057700c2c11d4030b01c900c2c0b14030b01f300c2c227c030b018900c2c24ec030b096300c2c061403a309eb00e8c0b4403a303c900e8c06ac03a3069d00e8c05f403a30a2900e8c237c03a303c50523406ee025601bb85b8806ee11fa01bb83d6806ee021e01bb8062806ee00a601bb8207806ee068a01bb8330806ee0b1601bb820a806ee082601bb80c3806ee035e01bb854e806ee07e601bb821e806ee07fa01bb8200806ee080a01bb8250806ee136a01bb82f8806ee081601bb80dc806ee0b7e01bb80dd8074603d601d183c08074610ce01d184c580746081a01d1810280746036e096480ddc1284037705f100ddc190c0377012300ddc043c0377005f00ddc015c0377041100ddc103c037705eb00ddc1dbc037709ad00ddc168c0377087100ddc00640377010300ddc15c4037704bf00ddc13940377040d00ddc07640377055100ddc07940377070f00ddc286c037701fb00ddc24ec09f1) (ReplayFast.packedGroup 3 0xb1808f80b2200df00350037c00b400df06610037c005c00df04190037c17c400df04a10037c101400df04010037c0ff400df043d0037c0fcc00df01cb0037c1dd400df05af0037c0fec00df03ff0037c100c00df045d0037c2dc400df08fd0037c1eb400df00530037c129400df04150037c104c00df040f0037c01bc01630a850058c0b3c016300a50058c08fc01630a9d0058c0ec4016306bb0058c031c0b3500a5802b8029600aa00a5800e80296091e00a582cf8166a00df00350037c00b400df06610037c005c00df04190037c17c400df04a10037c101400df04010037c0ff400df043d0037c0fcc00df01cb0037c1dd400df00050037c2dc400df08fd0037c1eb400df01f50037c025400df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x40f0066c2dc4019b018f0066c02c4019b023f0066c2a74019b01510066c1734019b06d90066c15dc019b08310066c0724019b01150164402c60cc200b1820c802c60be200b18250802c6080a00b18200802c607fa00b1821e802c607e600b180e5802c60eea00b1802b802c6094a00b18209802c6082200b185b8802c601ee00b1803a802c6045e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6610066c1064019b05f10066c1284019b04050066c1004019b03fd0066c10f4019b03f30066c16bc019b03fb0066c0ffc019b04030066c1174019b06050066c015c019b) (ReplayFast.packedGroup 0 0x19b04130066c072c019b07750066c008c019b))))))
def a19 : List (Nat × Nat) := [(11,0xf007202b813c09103c81c4082030), (16,0x3880e1057027412208003c01c409e04101800b803e019), (30,0x35787102820e4070833c19209d04882000f005a02a013804001f), (55,0xf007202b813c0910388168082030), (58,0x174038811e070832413c091027810403e01d), (60,0x7102820f007082b813c079038810405c01e), (74,0xe205041c20c9057027812207802d010405c01d), (82,0x1c08d5e141030816807c03b01b808003e01d), (88,0xe205041c20c9057027812207802d810405c01d), (102,0xe205041c80e106482b813c09103c016c08202e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fd0019c1eb4006700610019c017c006700570019c014c0067040f0019c0d14006704a50019c24a4006700150019c1b64006704750019c07cc0067036b0019c0fa400670033007dc00ec01f7002b007dc083401f70109007dc207c01f706d3007dc209401f703270446400ae081e002b8252800ae002a002b8494800ae16e2002b847e800ae0f5a002b802f800ae068a002b802b800ae0826002b8011800ae0db2002b8030800ae08ea002b81b5800ae07d2002b8019800ae0076002b8080800ae005600fb819a803ee002200fb8429803ee006200fb81ac803ee06b600fb807d8041e0876010780cb8041e11ee0107822a8041e10be0438807dc103c01f704a5007dc005401f70929007dc2dc401f708fd007dc1eb401f7005f007dc0d1401f70057007dc104c01f70023007dc1b6401f70061007dc11d401f7036b007dc0fa401f70033007dc00ec01f70053007dc203c01f7088d007dc237401f70107002640276031e009d832d80276080a009d82008027607fa009d81fc8027607ea009d83cb8027616e2009d80168027611fa009d83d680276081e009d81a2802760cc2009d804e803ee153a00fb80f4803ee07e600fb81fb803ee07f600fb81ff803ee080600fb8457803ee0be600fb849f803ee084600fb806e803ee086200fb8092803ee111a00fb80e1803ee0fb600fb807d8049e030609c8807dc0fcc01f703f7007dc0fec01f703ff007dc100c01f702ff007dc063c01f7010f007dc198401f7040f007dc03ec024f059b0093c1664024f03870093c250c024f096d0093c2074024f0a910093c07b40b9d0125832d80496080a012582008049607fa012581fc8049607ea012584128049611d207ec807dc0fcc01f703f7007dc0fec01f703ff007dc100c01f7045d007dc0fe401f70123007dc046401f7005f007dc016c01f70057007dc104c01f7040f007dc21c401f70019007dc18fc01f705a3007dc18bc01f70159007dc23dc01f7043b007dc1bcc01f706cd0251403760f2e00dd82f980376127e00dd82118037608ba00dd830280376115e00dd85b88037611fa00dd83d680376081e00dd81a280376082200dd8009803760df200dd84458037603e600dd839a803760d5e00dd806e803ee041a00fb84e6803ee0a0e00fb83ca824e201bb0013006ec19ec01bb0605006ec048c01bb0119006ec23f401bb040f006ec033401bb019b006ec2d6c01bb05cf006ec07c4171100cd81c3803360c0a00cd832d80336080a00cd82008033607fa00cd81fc8033607ea00cd808c80336021e00cd802e80336125200cd847e80336043e00cd83f680336120200cd8446803360d4200cd85c480336065e00cd8294803360a9200cd825c82daa013b065b004ec1e5c013b0b71004ec00b4013b08fd004ec1eb4013b0053004ec1984013b04a5004ec162c013b0411004ec103c013b071f004ec02d4013b009d0066c0fcc019b03f70066c0fec019b03ff0066c100c019b04310066c1174019b059b0066c1814019b08990066c271c019b08c90066c0834019b076d0066c24ec019b01ad043f40276005a009d83cb80276081e009d85b88027611fa009d83d68027600a6009d838f80276016a009d8252802760b16009d820a802760e9a009d81d880276019a009d81068027614fe009d809280276013a00dd817b8037605ea00dd848080376036e00dd84f282522019b002d0066c1054019b074d0066c0ec4019b01510066c1e5c019b040f0066c2dc4019b08fd0066c1eb4019b00530066c1c7c019b00b50066c0054019b018f0066c043c019b005f0066c0d14019b06610066c1294019b058b0066c104c019b08990066c166c019b05cb0066c100c019b05b50066c1814019b08b10066c0ffc019b014f0066c04e4019b03fb0066c0454019b08fb0066c0fdc019b06af0066c2c64019b05b90066c2d14019b0a830066c18c4019b01c70066c04f4019b013b0066c07b4019b06f70066c204c019b03410066c07ec151500b58207802d6068a00b58252802d60b1600b5847e802d6082200b585b8802d6002600b583b3802d60eca00b5837c802d60e6a00b58201802d607fe00b581fd802d607ee00b581f9802d6025200b583a5802d607e207d88037c063c00df0b710037c00b400df08fd0037c1eb400df01cb0037c01bc016b00f7001a401be031e006f85b8801be005a006f847e801be0f5a006f802b801be081e006f81a2801be094a006f8209801be0822006f8037802d6019a00b583ab802d6016a00dd81d480376117e00dd808f80376024a00dd858880376028e00dd849c80bd2019b065b0066c1014019b04010066c0ff4019b03f90066c0fd4019b04130066c1044019b03f30066c0644019b03f70066c1fb4019b03fb0066c047c019b043101ff402d600de00b5832d802d616e200b58016802d611fa00b583d6802d6094a00b58209802d6082200b5805c802d60eae00b58059802d6023e05b48037c00b400df04130037c007400df065b0037c101400df04010037c0ff400df03f90037c0fd400df0b710037c23f400df07ad0037c015c00df040f0037c0d1400df04a50037c0f7c00df00750037c073c00df01910037c22fc0fd900358209800d6003a003580fa800d616e20035847e800d60f5a00358087800d600b20035802b800d600a60035802a800d6081e003581a2800d6094a003582c5800d6002a0035835b800d6098600358422800d616ee003585bc800d60e3e00358192800d60dce00358042800d60db20035823a800d603da00358189800d603e20035855c800d6149a003580f9800d60a0a00358106800d6026600358319800d601ba0035855e800d610220035805a81a3a002f0005000bc2dc4002f002d000bc23f4002f07ad000bc015c002f0661000bc1294002f0413000bc1044002f01cb000bc00d4002f00170037c106400df07750037c17c400df04a10037c101400df04010037c0ff400df043d0037c0fcc00df006f0066c033401f702cf007dc1efc01f70a9d007dc08bc01f703a9007dc04d4051d) (ReplayFast.packedGroup 3 0xdd82008037607fa00dd81fc8037600ae00dd80798037616f600dd841180642013b0057004ec014c013b06b7004ec1c7c013b0265004ec0f74013b043502e5400ce002e0033832d800ce080a00338200800ce07fa003381fc800ce07ea00338002800ce16e200338016800ce11fa003383d6800ce02460033802b800ce0cc2003380c7800ce00de0033804e800ce03de00338547800ce006600dd854e8037603d200dd80928037607e600dd84468037607ee00dd80e18037607f600dd81ff80376080600dd822e8037601ba00fb8302803ee086200fb83ed803ee030600fb84e3803ee10f206ae8019c00b4006704130019c008c0067065b0019c1014006704010019c0ff4006703f90019c2dc40067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3fb007dc0fdc01f703f3007dc16d401f7001d007dc048c01f70057007dc244401f70875007dc181401f708b1007dc03ec020306af0080c2644020308510080c24fc020303210080c108c020307d90080c18240203074b01f8403ee041600fb813b803ee04ea00fb81048140a01e7045d0079c0294086900dd820980376003a00dd832d80376080a) (ReplayFast.packedGroup 0 0x1f7040f007dc104c01f70797007dc03cc01f70403007dc0ffc01f7))))
def a20 : List (Nat × Nat) := [(11,0x78039015c09e04881c4082030), (21,0x5fa0e2038415c09104001e40b604101800bc03e019), (25,0x3c01c80e1057027812207902080c005e01f), (26,0xe203841a007902d010406002f00f8074032010), (55,0x78038419209e04881e40e004101800bc03e01d), (78,0x38105041c007902d00f806e02000f8074034019), (90,0xe041c4048815009e04101800bc03e019), (102,0xe806ed0e205041fe0f807803841bc09804001e80f207002a80e006002f010007c038018), (110,0x388141078038012207002780f8070030017808003e01d), (121,0x1c08d5e141070016807c03b01b808003e01d), (125,0x155438814107c03c01c80e006803241800ae04c8238110080038016809c03e018008003e01d), (146,0x15543880f004881c0038018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ad0019c1e0c006704150019c0a0c0067093f0019c108c0067074f0019c0fcc006703f70019c0fec006703ff0019c100c006701190019c043c006707970019c2824006702870019c0ecc0067045d0019c1814006708270019c196c006704050019c1004006703fd0019c048c006700c50019c01740067005b0019c0154006704a50019c162c006704130019c1794006709210019c1ffc006707370019c116c00670aa90019c1abc006701f10019c2054006702010019c06dc006706f50019c244c04b9001f83a78007e07e6001f81fb8007e07f6001f81ff8007e0806001f822e8007e0c0a001f84578007e16e2001f80168007e11fa001f83d68007e0cc2001f820a8007e0826001f82088007e081e001f80c78007e0066001f80f78007e151e001f80208007e0446001f800f802b6046a00ad80a8802b6076200ad804e802b6041a00ad84e4802b6139a00ad85a9802b6036e09e4804ec048c013b0119004ec01a4013b05d5004ec1354013b06af004ec07cc1109006980f8801a6035200698350801a602260b888020c2a3c008303a90020c0554008301350020c22fc008304d10020c051c00830399049a4007e005a001f82098007e003e004184138010616e20041847e801060f5a004180308010600b2004180298010600aa0041820780106068a0041825280106064a0041835880106149e004184868010604ba004180178010611ee0041853c809320067074f0019c0fcc006703f70019c0fec006703ff0019c100c0067045d0019c1814006708af0019c196c006704050019c1004006703fd0019c0fe4006703f50019c1e5c00670b710019c00b4006708fd0019c1eb4006706610019c1054006700330020c08d4008301410020c0ec4008300390020c0834008309c90020c273400830b530020c06dc13c9003982e9800e6021e00398029800e6094a003982c5800e612520039847e800e6082200398207800e616e20039844c800e611260039836b8166a0067018f0019c1d3c006703f30019c0fdc006703fb0019c0ffc006704030019c1174006706050019c22bc00670b710019c00b4006708fd0019c1eb4006706610019c1054006704130019c10440067040f0019c00a4006702230019c0ea4006701550019c22fc0067019b0019c2c0c006701470019c05a40067016d0019c0734006703990019c0e5c006709350019c00e4006700330020c09e40083096d0020c069c103900398106800e612de09c88019c048c006701190019c015400670b5b0019c07c40067019d0019c14340067004105c4400a60e9e002981f9800a607ee002981fd800a607fe00298201800a6104e002983cb800a616e200298016800a611fa002983d6800a6021e00298029800a6081e002981a2800a6094a002982c5800a6125200298209800a6082200298192800a60ba600298367800a6149e002982c8800a60e3a002982cd800a604ba0029801c800a60dae002981c3800a611ee0029828e800a60052024c8011c005c0047065b0011c1014004704010011c0ff4004703f90011c0fd4004707970011c0014004701e70011c2dc40047002d0011c23f4004707ad0011c048c004701190011c043c004700570011c1984004704a50011c1054004704130011c10440047040f0011c00cc0047009d0011c01a40047034d0011c07bc004700230056c01f4015b0a9d0056c0494015b03f30056c2234015b03f70056c070c015b03fb0056c0ffc015b04030056c1174015b08af0056c281c015b06050056c2a14015b04350056c2e44015b08850056c1be4015b03db0056c27ec015b04310056c1abc015b01c90056c073c015b040b0056c0624015b0aa30056c23d4015b00ad0083c0404020f021f0083c0ea4020f01350083c239c09bd010180a581a72015b01890056c1fd4015b07d50056c05fc015b053d0056c2c74015b015b0056c055c0999007d8016801f60826007d8011801f6069a007d83cb801f616e2007d847e801f60f5a007d802b801f60f7e007d823a801f61046007d8503801f60252007d8201801f607ee007d81ff80fea00d3065b0034c1e5c00d30b710034c00b400d308fd0034c1eb400d301190034c043c00d300c50034c017c00d3040f0034c0d1400d3058b0034c105400d301cb0034c021400d30a9d0034c049400d303f30034c223400d303f70034c0c0c00d303fb0034c0ffc00d304030034c117400d308af0034c17cc00d306050034c2a1400d304350034c24fc00d305e10034c108c00d30a090034c102c00d300130034c10c400d300970034c281c00d3059b0034c148c00d305210034c006400d301030034c18fc00d30069003ec15c400fb0531003ec01f409e1001382088004e081e001385b88004e002600ad805681be2010b0b710042c00b4010b08fd0042c1eb4010b00530042c103c010b071f0042c0404010b0ac50042c04b4010b05cb0042c208c010b00850083c2234020f0327036940406005a010182078040616e20101847e804060f5a01018029804060e3e0101802b8040610a6010183cb80406021e010181a280406094a010182c5804061132010182cd804060b960101820180406086a010181ff80406011e010181fd80406141601018369804060c1a010181fb80406064e010181f98040602520101850182542013b065b004ec1014013b0401004ec0ff4013b03f9004ec0fd4013b0b71004ec00b4013b08fd004ec1eb4013b0055004ec103c013b0345004ec1294013b0413004ec1044013b009d0080c03dc020300fb0080c2c3c0203088d0080c1fb4020303a90080c04d4051d00fb802d803ee00aa00fb847e803ee104600fb8446803ee14ee00fb837a803ee054600fb847b80ad2013b0b71004ec00b4013b04a5004ec103c013b0345004ec23f4013b07ad004ec0374013b0413004ec0074013b0797004ec1984013b058b004ec027401f700f3007dc100c01f705b5007dc0ffc01f70189007dc0fec01f703f7007dc0fcc01f701bf007dc1d5c01f7014f007dc04d401f700fb0080c04b41045) (ReplayFast.packedGroup 3 0x278013802b60d5e00ad8310802b60cbe08908013c09e4004f01890013c1d3c004f03f30013c0fdc004f03fb0013c0ffc004f04030013c1174004f04270013c04d4004f02830013c24fc004f04230013c0c04004f08270013c1054004f04130013c1044004f076d0013c24ec004f00270056c239c015b01990056c279c015b096d0056c2a8c015b042b0056c070c015b01c90056c0de412f5002780fd8009e0822002781d48009e082a002781d98009e05060027849f8009e0846002781808009e095a002782078009e1012002782718009e09c2002783098009e02fa002783ea8009e1266002782158009e0dc200278013802b606f200ad84708097200670b710019c103c006703450019c23f40067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2780028009e002e0027800f8009e150a0027813e8009e11fa002783d68009e0f06002781418009e127e002782118009e0232002780878009e0f2e002785048009e050e002783028009e00ba002782528009e0b16002780e58009e0bc20027801c8009e0b36002781118009e0206002782728009e0a5a002781018009e070a002782138009e0066) (ReplayFast.packedGroup 1 0x2785b88009e005a002782078009e068a002780118009e0e9e002781f98009e07ee002781fd8009e07fe002782018009e08ba))))
def a21 : List (Nat × Nat) := [(9,0x7100c204f02080c005e01f), (15,0x7803901c20c904f02440f207002080c005e01e), (17,0x1e00e4057027812207902080c005e01f), (19,0x3c01c80ae04f02440f205a02080c005e01d), (20,0x7802781220790380168082030017807803a019), (28,0x702357871028208003c8168082019), (32,0x1c20da06482dc132091), (52,0x39f85f01f00f0070837413a080038016c07803b), (62,0x1e00e004881c00b604101800bc03e019), (66,0x3c01c009103c81c00b404101800bc03e019), (78,0x39f85041f00f007083601a00a004e82000f207002d80f0076037), (125,0x1c40a083c01c00910380180070030017808003e01d), (128,0x1fa0d505d827412208b)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d83a5800760816001d81f8800760766001d80db80076037a001d80f8800760132001d840281092001f002d0007c002c001f01d50007c04ac001f001b0007c0014001f0b710007c23f4001f07ad0007c043c001f040f0007c0d14001f04a50007c162c001f01f50007c0604001f04050007c1004001f03fd0007c0fe4001f00150007c003c003b0403000ec16d4003b03ff000ec16b4003b018b000ec0fec003b00d3000ec0fdc003b006b000ec1ec4003b0089000ec0fcc003b01bf000cc05540485000f80958003e03ee000f85b88003e11fa000f83d68003e021e000f802e8003e00aa000f82078003e068a000f82528003e0826000f822e8003e002e000f800780066078e001980088006614c20019845180066096600198471800660032001d8196800760a92056c800cc0f1c00330415000cc0ecc00330413000cc00740033010f000cc01840033005f000cc015c00330055000cc23f40033040f000cc165c0033059b000cc24e400330871000cc0064004703dd0011c1d14004708db0011c164c004704e50011c0fa4004703430011c034c004702070011c1ee4004708050171400460256001180878004600aa0011820780046068a001182c5800460826001185b88004612060011807e800460c4600118196800460a92056c8007c103c001f04130007c005c001f05f30007c1174001f001d0007c043c001f005f0007c0174001f005b0007c015c001f00550007c1984001f04110007c102c001f0aef0007c228c001f05f90007c12cc001f068d0007c238c001f00110007c003c004700230017c166c005f05570017c15240ad9002382098008e081e0023800c8008e07ba0023831f8008e0b26002382728008e0946002381a08008e01a6002383348008e05420023847b80aba002f001d000bc043c002f0057000bc0154002f0583000bc166c002f03dd03684005603ea001580fb8005602460015802e800560be20015800a8005e0816001781e38005e14c2001784c68005e10ee001780778005e08ca078e800ac1a6c002b0119000ac043c002b0055000ac104c002b040f000ac0e0c002b0583000ac15e4002b04c1000ac0484002b078f000ac0d74002b0355000ac0dfc002b057500704002e0256000b85b88002e11fa000b83d68002e00a6000b802a8002e094a000b82c58002e0826000b82078002e0396000b800a8002e0986000b85bc8002e01a2000b81328002e0dce000b833b8002e0626000b801a8002e111a000b80c68002e031e0ad08002c2dc4000b002d0002c23f4000b07ad0002c0464000b00570002c1984000b04a50002c104c000b040f0002c072c000b00050005c005c001707970005c002c004705af0011c09b4004702d50011c0fec004703ff0011c100c0047045d0011c22bc004706050011c00340047023d0011c2a6c004700150011c007c004700390011c07bc004707bf0011c0f6c004702cb0011c07cc0047018f0011c01a4004701510011c2a3c09a9001f820a8007e0762001f83028007e158a001f84e48007e139a001f85a98007e036e0b588006c09b4001b002d0006c1294001b04130006c1044001b0b710006c0034003f01ef000fc03dc003f022d000fc0ea4003f0135000fc0104003f028f01654003603aa000d82d78003607f6000d81ff800360806000d832d80036080a000d82008003607fa000d821e8003607e6000d8016800360cc2000d816a8003604da000d83cb8003600ae000d802980036094a000d8209800360822000d82078003616e2000d80798003600ea000d816380036023e000d8116800360ba60ada8005c005c00170b710005c00b4001708fd0005c1eb40017040f0005c0d14001706610005c002c001b02850006c20bc001b04190006c22bc001b04030006c0ffc001b03fb0006c0fdc001b03f30006c06fc001b0129054e4002e002e000b832d8002e080a000b82008002e07fa000b81fc8002e07ea000b83cb8002e000a000b85b88002e005a000b847e8002e0f5a000b80918002e0232000b80878002e00ba000b802c8002e00a6000b82078002e068a000b82528002e0b16000b82098002e0046000b83a78002e0506000b81f98002e127e000b81fb8002e0846000b81fd8002e07fe000b82018002e08ba000b83028002e003e000b813e8002e150a000b85048002e050e000b800580036046a000d80a0800360072000d840680036011e000d837e8003613ea000d844c80036069a000d80fd8003611b2000d80e280036001a002f813c800be0312002f8017800ce0d5e0033807e81312005f04150017c0ecc005f074f0017c0fcc005f03f70017c0fec005f03ff0017c100c005f07970017c101c005f040f0017c0d14005f058b0017c104c005f04110017c2dc4005f076d0017c06dc005f00270017c0f24005f01ab0017c2c74005f08df0017c05f4005f01ff0017c2574005f055b012e4009e0866002780da82592004b01890012c138c004b04e10012c05fc004b017b0012c10cc004b01010012c05d40fa9000d8413800360826000d82fb800360afe000d812e80036005e000d847b8003614f2024c8005c00b4001704150005c005c001700230005c0a0c0017093f0005c108c0017074f0005c0fcc001703f70005c0fec001703ff0005c100c00170b710005c23f4001707ad0005c04640017045d0005c00140017001f0005c2a140017010f0005c1e5c0017027d0005c2824001702870005c0ecc001708270005c196c001704050005c1004001703fd0005c0fe4001703f50005c101c0017005f0005c01540017040f0005c0d14001704a50005c162c001709290005c104c001704110005c0754001707830005c009c001703530005c07bc00170b0f0005c1e6c0017066f0005c1ef4001708e70005c2b1c001701cd0005c0ea4001701350005c137c001701cf0005c051c001704330005c0f24001707930005c2aac001709210005c002c001b000d0012c09e4004b04910012c0974004b01e30012c0094006708f70019c00ec0067024d0019c042c0e11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d8247800760b3e001d80a1800760bd6001d82d680076080a001d820180076083a001d80528007607f6001d834d800760be2001d81fb80076081a001d81f980076033e) (ReplayFast.packedGroup 0 0x3e001e001d833b80076153e))))
def a22 : List (Nat × Nat) := [(2,0x3c01c80ae04f0244082030), (5,0x7101220790388168082030017807c03a019), (6,0x2820f006482b813c091038010405c01d), (7,0x7102fc1780b8058028211e08e03c01ca0c805d82b813c09104001e40e205a027010407c03b01c00dc06002f010007c03a01a), (8,0x1c08d5e1c40a081fc0f207102080bc03e01d), (10,0xe065fa0e205041ca0e104882000f207101f00e006002f010007c03a018), (11,0x702357850410007d03c816807c03b01b808003e01d), (12,0x5f82e8155438814107803841a00c004c824410007903901c40a804e02480f8070030017808003e01d), (15,0x3b59bb43880f80780274102041), (18,0x6da35783f41d00d8067832417609d04882200ac054), (19,0x1b68d5e0ff07d03901a80cf05f02dc0ac054)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1514 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1514 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1514 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1514 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1514 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1514 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1514 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1514 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1514 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1514 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1514 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1514 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1514 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1514 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1514 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1514 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1514 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1514 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1514 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1514 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1514 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1514 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1514 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1514 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1514 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1514 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1514 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1514 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1514 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1514 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1514 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1514 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1514 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1514 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1514 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1514 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1514 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1514 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1514 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1514 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1514 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1514 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1514 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1514 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1514 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1514 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1514 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1514 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1514 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1514 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1514 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1514 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1514 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1514 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1514 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1514 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1514 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1514 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1514 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1514 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1514 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1514 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1514 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1514 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1514 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1514 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1514 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1514 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1514 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1514 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1514 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1514 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1514 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1514 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1514 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1514 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1514 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1514 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1514 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1514 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1514 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1514 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1514 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1514 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1514 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1514 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1514 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1514 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1514 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1514 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1514 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1514 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1514 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1514 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1514 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1514 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1514 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1514 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1514 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1514 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1514 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1514 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1514 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1514 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1514 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1514 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1514 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1514 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1514 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1514 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1514 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1514 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1514 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1514 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1514 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1514 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1514 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1514 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1514 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1514 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1514 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1514 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1514 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1514 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1514 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1514 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1514 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1514 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1514 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1514 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1514 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1514 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1514 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1514 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1514 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1514 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1514 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1514 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1514 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1514 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1514 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1514 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1514 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1514 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1514 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1514 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1514 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1514 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1514 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1514 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1514 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1514 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1514 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1514 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1514 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1514 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1514 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1514 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1514 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1514 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1514 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1514 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1514 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1514 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1514 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1514 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1514 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1514 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1514 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1514 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1514 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1514 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1514 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1514 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1514 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1514 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 10, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1514 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11274) : outRef i%2≠0 → outRef i/2<1514 ∧ newAt (outRef i/2)=i := by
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
        · by_cases he165_171 : i<10944
          · by_cases he165_168 : i<10752
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
          · by_cases he171_174 : i<11136
            · by_cases he171_172 : i<11008
              · have h := routePg171 ⟨i-10944,by omega⟩
                rw [show 10944+(i-10944)=i by omega] at h
                exact h
              · by_cases he172_173 : i<11072
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
            · by_cases he174_175 : i<11200
              · have h := routePg174 ⟨i-11136,by omega⟩
                rw [show 11136+(i-11136)=i by omega] at h
                exact h
              · by_cases he175_176 : i<11264
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11274 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11274 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11274 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11274 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11274 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11274 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11274 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11274 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11274 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11274 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11274 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11274 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11274 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11274 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11274 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11274 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11274 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11274 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11274 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11274 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11274 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11274 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11274 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 42, newAt (1472+i.val)<11274 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1514) : newAt i<11274 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
