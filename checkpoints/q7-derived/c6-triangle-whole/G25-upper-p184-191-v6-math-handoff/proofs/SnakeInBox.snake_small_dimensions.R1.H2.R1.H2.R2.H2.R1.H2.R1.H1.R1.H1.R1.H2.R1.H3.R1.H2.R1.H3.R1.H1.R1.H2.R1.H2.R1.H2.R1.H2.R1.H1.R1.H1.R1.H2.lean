import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xaa86a94aa0ea76a996a533d90f653e98f6755d970d558987755a17085c1cf095198eeb59f8ef95152a51214486d21daa80a9cea5045a6a4f0e852e00e76a4e45b821e458c21aa9c2a5fa936a4c113438e32e838ca92c20d168c5b2168459716581e80d8443c10ec3540d3c2fe0be01d6 else (if page < 2 then 0xab2aa8aa9f2a5a70b9cf0abb6ac9a9656a47025cda520547e4eb92afab76ac7aadaaaeaa92a87a9e6a573c80f343c7db676d8db6537fce0d37f8e0c37f4e0b317da6c69a48c3231c8bf230aac6a95858c172c5ca6d59b4d6a16a5567c99ef67b9a7e0c60317064c19267dd9f1aad6aab else 0x9276492a512973a626942a5aa1fa6e229137fc69246811a0f6839a0c96c19c966f19c695ee5859d7e58d9da27e95d6176a585161e9abe7209a2275b9a6a7119b8e6b07fa5fe8990a6419126564908241f93120f9912a3ae8ef23b37f3a3af883dfa86536aefab2eab2a9f6a5b7132adf)) else (if page < 4 then 0x64ae8fe6779d9f763dd7475c1d5274e9d0973e5ce7736dcc27259c5070e9c1d6fb1bbb6b598b55c595b252852f64ad5180446cf3b3840cd53190a7c27c85ce11843ab0c7422d065e8eca3c69fca3ca9fda8be874a0467b89deea269ce674ba616747a88a6c89b4e6d0a54aa179692493 else (if page < 5 then 0x8381db0760180ace2b35aca1ae66b91a456905a265ca172357ad41d503d3f94fb53db4f2534f4d3132a4c1120047c51ef47891e0475d0a341fd07a39e0e7739d4e6738fce3938b0b3d2c5cb0c2c00af42b8cadb2afc94e252c6dc1b6c6da1b646cc1aec6b419bc65e192860017805dc else 0x8e1a91ba465ee3a27a8519c8e85091de6bba0fe4769aea7dd91aa6b29f72389989e7cb98867c498660e17eddf077bedefc7bb5d4a4bd5ced45f911567f59fc334ccd23344a7b29e49ed67d99f537dd70c311129259249e55c549ea444c9e9443110641b506c276c922244c9120e48221))) else (if page < 9 then (if page < 7 then 0x6d14b5f7345caf7089bda6f65ab873a5ce801b5a5a75a9d6175b68c96cb57707669d8aacd2b2eac9eb26ac8eb22ac86b20ac7eb1eac76b1a762003e05c2467879a87b919a982a54677d3e0a838a5010033ffaa359bbe6f3a58aa24a88ea219956a1aa85a624a47e91ea4769e0a5729ca else (if page < 8 then 0xa262235a0e82c793761b6878e99e108a059976e7a99e9e831806221e88b25f5998e23d856a605a79a8197da00a9acca69e98316bc1a2696e6ca29179b2a5fc6b41c9dacadeeb71d1f83772c0389e24053299eb296dce6ae82e69c241a4012007401a00596395089360486d76d7221bc7 else 0x6f2a872500d6d77da960a9cba48026690bb0ed83491f4278c9b1273da0e697ba19199b5cb833ca39de5f556c76d22047975fd01763ff01f3a5bc37f26bdf9b0f89806151400542f90dc0af82bb10c985a61704da13dc55809782390ee02810f603e07d6287fa20a878977699d88868cd)) else (if page < 10 then 0xae874d00b9842acc02809a9808e02b03d1100162a00ae994726e7134f7093b6dd809202a9bbc11e43c405650b60dd497007eab331c1184c20b5c976f04459925db606d6c0300918c5d0dae82c7db9cc56f2db5e4f49cb06ae5aba4d8921d6d1dc235dbd63b5091a5c46adc576a71bc0 else (if page < 11 then 0x1d5c7d3211059b0a2c79b1be09a51c14c7758b0f2727e0c6a2d9d688761c638180e45850813fa486a97f42e88f6020c52c0eb984713ac4bd06904a51a6de1c5211b5c3cb2b2c42dc97145d46df46b1a486a7531472182e46d7e1de034118a1e2c2e3462d1ae68fda40463096e91321c1 else 0x5fd44c5234e9be3d85b54756e9339e393d36fc5cc3234aa15095019a625175b7db1896624d6f09d6278d97d0fa45b412406d483fb6fbdee11734205317829615ec58e5241ef172f819ca6f21531ca8db802dc41f3f6d8976d751224608f2d614588561c4b1972843bc42fc4d60cac08d)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x12a1468077c25a59bcf815b687ac7d42889956000147c1c9898626b806c04971e78883a84c8a6023d3dd2391edf3c5493724d85043dd634f748988b6224e411b80ea53a58b6158d9bbf2d65c7a6ad4eaa23944f15d9506a41ace119e0ddad966e57095766b975168351250f433ee44f5 else (if page < 14 then 0xf1e54e211e47d583db5a07f59c47f2872b75a4e2f71b2a072398079879455606955869b5158a9dc5dbe515d7513f406f778aa9bb5dade764d78ac650427077859f78785c9117865da559c07ab8e4d93d98d983e60c983f61427885d9824d78a45517ba6494a6bd11c278a89614c9af0 else 0x67082b5960d71090a668029d9bf7912158506d9f545874c3d560db446fb51cc1789b4306591b83f5d13f810610cacaaa087a3822217500827b980501d1c99445340bf56e10063e7847475cc25236e50d72e783730f182515b48bdd11a03bb0fd560d267968d5a2c498432ddf6127c8b6)) else (if page < 16 then 0x4c656377a8118777dde937b75ec17b025be237daf7a2427189211ebe99b66896c4de069661e9091fded27aaa566726a71278027999ab616c9df9ed9969e98c991268ca661d3c74ee9c09bc248396869a8a8150e8acd90ca50249721c447961f7d62d5c4570965594b662208597f4ddd2 else (if page < 17 then 0x6d856687a7d4eaa460cd41035af3a1880c39caa72c97019a9667e87ea1c599d1a228de9cb449e065663f6b71e8c02064db56755887b1672f6d0958b6f32b181b95f35ac5d5001e6575e527c0a4876008c02c5cbd585a48696727c05b5a74c7ce68673d003b002cc6dd78106c36ad1e97 else 0x1c4848d2b05bee9d35c4e99917f26a598a06a61a9711915ea871424295e454601464b27ae576c4bfe05a576407311d68173ce1197233d5da5864be64660f2f3c6851d0b98dbf08b836f7c343af1fbc09392c014d205458d163dea75d7c7686cadd4642d46de25bdfc571ec1995509cc1))) else (if page < 21 then (if page < 19 then 0x3e40db7698593064c40c953fe6bd5fc4527a35c0916219b271f11b2612a96071e11e9930223643e203c3290d9cf8e5d25b6b742d49dc07526ba56125c3c2b65b56935765c8cb1c19f6b67e988066d187286ed5dd1e083201e41b75582575058009296fc8ea72e21c4f3949d441b91aff else (if page < 20 then 0x5b110ea43588cd5630fc13f0d57f95d1980018ddf9987a39137e9c820661f5671c1fb30c94fd95c4e89b401dbb11f686c41b145630c7a94d1bbc52d5d1df0e383c4891215965a52676e965e45e79fc52816680757a8d9b397f66b72291ee21b364951e265aea84a48d7211c851e2a440 else 0x3acf243b7dd42870e4ab7ab8fba3c295d553c410103f8f210b74eea9f6e5b452894b30444c720b7166761bd32c2e1cb2b30ac0e301f44c20e0c577144a3ce13b033223a05640df405f4228ecd08449965778a185329031720d4ce612d42a90e6445029644265065c401ed3640481849)) else (if page < 22 then 0x1ee47b791948aa90d07c675a019d078c3ad66da55544a58091611d956cdc5266bbdeda661e805153011360e983c7b383977aedd6b26c5e817821edb3ad18391484eb5531d7e549081225d4975371e01b92e9cfe416bcdca422091e3af40ee05dcdda51e924401980ed01a43331414b66 else (if page < 23 then 0x915a8d5213a444222849a90a223c1f3146e7b365997afc8a093687867ae80ab6e3e43512548bb22898a975b07cd64c849c126e6782d787b82378e2e9a587929c2479336ea6a41f4642687b257395b449921008a91c2256c88b47816a654c01eb47a71eec49d1310791689c7ba6a68889 else 0x2b391e200801ec9ed568f47b41f0c5991240594123c0851ebc78d99d00c568d80721f088987ac9a2c23307ce37b87a15d0cdf26565ea11bc1a3c0159a3e1c665df0626804ac66b1b9ab255e11ad95856447c91ed86f509e196836ed7f3188062165ac60537acde9921db20187e1cb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xad5eb57ad5eb57ad5e7441262b571f0eb57ad5eb575cceb5723147c15e22b5737f586dad5c0b800050d761a4dfe1a8c46557b186a1ef557237dc7a866964d6669a2557bf00c37a788ea370461e1c884bc5348dc00460dff1f2098b186c6de7a9078f9b68e03027ce0137e8e0011907d6 else (if page < 2 then 0xad5c1a11e56b57ad5eb571e22b57ad5eb57ad5eb57ad5c7bbad5eb57ad5eb571e1c72601c87c4ad5eb570316b571e8ab5737cc7a3ad5eb57ad5ce0aad5d62622247901e3478cad5eb57ad5e38cad5eb57ad5d3eead5eb57541e739165185c121448612547b9ad5eb571e46b57ad5eb57 else 0x5878496ad5df13ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5d63dad5d725ad5eb57ad5c715ad5eb571bdab571e9c7c7ad5eb57ad5eb57ad5eb57224eb57ad5c0c29ad18a7ad5eb57ad5eb57ad5eb57ad5eb57ad5c8bdad5d63ead5d6e8ad5c00bad5c78ead5e45521eab57)) else (if page < 4 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb573792b57ad5eb57ad5eb57ad5eb57ad5c7a5ad5eb57167eb57ad5eb575cbeb57ad5c490ad5eb577a82b575326b57ad5eb57ad5eb57ad5eb57ad5eb57ad5d9d6ad5eb57ad5eb57ad5eb57ad5c8a2 else (if page < 5 then 0xad5eb57538ab57ad5eb57ad5eb57654ab57419ab57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb570204073ad5eb57ad5def2603ab57ad5d9651f14592ad5eb57ad5d558ad5c5a0ad5eb57ad5eb57ad5c7baad5c7be1de6b57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57029ab57ad5eb57ad5eb57ad5c849ad5eb57ad5eb57ad5eb57))) else (if page < 9 then (if page < 7 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5c77cad5eb57ad5eb57ad5eb57ad5eb57 else (if page < 8 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb576966b57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57)) else (if page < 10 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else (if page < 11 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else (if page < 14 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57)) else (if page < 16 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else (if page < 17 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57))) else (if page < 21 then (if page < 19 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else (if page < 20 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57)) else (if page < 22 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else (if page < 23 then 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57 else 0xad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5d1e1ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57ad5eb57)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x50425b41094d0423f4108ed0423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801050018008002080f0070030010608204082031c104081040738204101c80c70410204101fe0810407e031c102080fc0730204101f80e7f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80be6e111820310148046080c405a0118203101780465e11f9784765e111de02f015809e5a111d602f015802f580bc05a02bbc05a02b005ca42239c06e02f013ee02f013801f380bc052027bc052027003c7c23b1f08cc7c2231d088dd00e806c01b6c03a01b005db00f8074037f00e806c01719088d700f805c00f4409e011007cf017807c01f3c05e011007cf00f804401f7807c02200f9e011007801e7804401e00b9a01d0088036d00e804401b6807401a00be804401a00b920290088026900c804401348044012007,0xabb0aa50a8f0a790a630a4d0a3709d3096f090b08a708780849081a07eb07bc078d075e0730070206d406a60678064a0634060605d805aa0594057e0568053a052404f604c8049b04850457042a03fc03cf03b903a3038d03770349031b02ed02c102ab027d024f022101f301c50198016a013c010e00e100b40088005a002d0000) else (if page < 2 then (0x5f42837d08fdf423b7d088ff03e81ec0b7fc0fa07b035de42c3790a0de4223fc0f207701bff03c81dc0affc0f2077033ff037813c05fbc0d604f017fd036813405be40d2067014d8429b610a0d8426f61097d8425b6108fd8423b61088ff02f813c03ffc0c205f00fe102f813c03ffc0c205f027e102f815c09f840be05b027fd02e813403bf40c205d00ee102e813403bf40ba05b00edd02d813403b840ba05b00ef90308164033e40c2059024e102c815c093840a204d008e1028813c0234409e049008d102781340234f0a0d3c2234e06701b80bc050027811801d9e06f027803f3c0be04f007e781bc0a204fcf02f814409f9e051027812e9a111da05d02681176814409a045ba05102681175813c09a04bd20490228026c812408a009c5032811400b8a0550228017140ca055022e2815409a045a084de8212f,0x9df09c909b3099d09870959092b091508ff08e908bb088d085f0831080307d507a70791077b0765074f07390723070d06f706c9069b066d063f061105e305b505870559052b04fd04cf04a104730445041703e903bb038d0377036102fd02ce029f02700241021201fc01ce01a001720144011600e800b9008a005b002c00160000) else (0x1f20e106c8267841b20c904cf883841a20c9f1070834419be20e1068833fc41a20cf064f8834419e0cdee06f034019e0ca063023b4419e08f027f6837419a0c5d7067831c10fce0cf064831f9418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00504041820b1020e082c4142041c105c82c40837e0bb057827efc1760b704fdf82ec16e0afc105f82ec13f820bf05d82bf0417e0bb05bdf02f01760b20550268075f40be05e02ec1640aa01d5f02e016e0b2053025806dec0be05c02dc16409601b7883041620a9f106082c415be20b105682a7c41820b1057f882c415e0a9f105882bc15b760af05682afc41d20b1054db82bc14e087e7054829c10fce0af054829edc15e0a9053f08304142099e1060828413fc20a104f82670414209f04ced82ec13e09bbb04f826c117c20d905082668413e09904beb82dc13e097d705b826412f6e09904b821edc13e09904be782bc13e08fc9054822410f020790308106fe161bf8506fe12fbf8476fe111fe07b03b817efa14d,0xc150be60bb70b880b590b2a0afb0acc0a760a470a1809e909ba098b095c092d08fe08a708770848081907ea07bb078c075d072e06ff06a9065305fd05a705780549051a04eb04bc048d045e042f040003d103a203730344031502e602b702880259022a01fb01cc019d016e013f011000e100b2009c00860070005a004400160000))) else (if page < 4 then (0xcf062830409e045020f14189c5022404103fa07dfb03dfc81e7dc0efe2071ef037f681b7a40d3ce067e5032f081877c0bfba05dd902cea8157440a39a04dbf01fdc80e6c40635e02fab015d480a69c04f4a0259f00fce80766c037320199700bca80563c01f1a00d8b005c480261c00f0a0058083c41c20c18083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20f1fd07d836c177f20f707382dfc41da0e9058f883bc19e0af8083f41e20edf1076833415bfa0f107682b7f41e20ed066f883b41d60adfd07883b41d7e20e906482a7e41e20e9054f883a41ce0a9f1074839c193f20f1074839f841be0cf04ffc8364192099,0x7d4078b0775075f07490734071f070a06f506e006cb06b606a1068c06770662064d06380623060e05f905e405cf05ba05a50590057b05660551053c0527051204fd04e804d304be04a90494047f046a04550440041003e003b003800350032002f102c2029302640234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x4e017003ce009003dc0120078a025002f6a3abf40396ec2357ff038019c07e030013be01c00ce03c018009dfc0ce06401f809c048e006703200c004e0247003301900600260123f81900ba03f0120075980c805d013009003acc06402d809804801b7f03e015c07e03c00bbf81c00ae03f018005dfc0cc05701f809802ecc06402b80980480177f02e815c07e01d00bb3016c0ae02600d805dfc0e005601f80c002ce005601cc0c002cfe05d02b00fc03a0166702b815804e01700b38019c0a803001380519c0c80540138090028cc06402a00980480147f02e815007e01d00a3e01740a803c00e8051f00b605401e006c028f806601e0098023ba05700e805c023e00560180058023e006402780c004800f67032013c04e024007b3019009e026012003dfc0ba04f01f807401efe05602780fc02c00f6702b013c04e016007bf815009e03f00a003dc00ce04c018009c018fe05d02600fc03a00c7f02d813007e01b0063f815c09803f00b8031fc0ac04c01f8058018fe05402600fc02800c6602a013004c0140063f813c09803f0078031fc0ac03f00b0027c00ac03000b0027fc0fc04801f80f8010fe07c02400fc0780087e03e012007c03c0043f812007e0398043f81c009003f0180021fc0cc04801f8098010fe06402400fc0480087f02b012007e0160043f815009003f00a0021fc09003f008c021fc09804801f8030010fe04801f8026010cc0480130026010,0x108710671047102810070fef0fd70fbf0f760f2d0ee40e9b0e520e090dc00d770d2e0ce50c9c0c530c0a0bc10b780b3c0af30aaa0a610a1809cf0986093d08f408b8087c084007f707ae0765071c06d3068a064105f805af0566051d04d4048b044203f903bd0381033802ef02a6026a022101d8018f014600fd00c10078003c0000) else (0xd50628257d41aa0c5d906a8317901a80cc0640314109fa0c105efe82f41777a0bb056e082f4177f20b904cfc82e4153f20c105ce082e4133820b9054fc82e416f720b704cdc82dc153820b905bfa8257d414bea0b3b3052dd82dc1675a0a9052d5823c1172e08f043e2823410b8a089042c582161c10bf40f2075f606b015fb03681afb819c04f9408a025da065022e90328117d816c0377c0b601bba05b00df702b805ec815c02f5408a015ba055022d902a8116080f403be40820398203900cc101c80a6080e406f28057a80e7900af2025cc02b9405a025b40520259c0472808fa01900aec0277009d40275806c0171c04e007,0x7a407820760073e06f506d306b1068f066d064b0629060705e505c305a1057f055d053b0526051104fc04e704c504a30481045f043d041b040603f103d003af038e036d034c032b030a02e902c802a70286026502440223020201e101c0019f017e015d014a01360123011000fd00dc00bc00a90096007700650053004100210000)))) else (if page < 9 then (if page < 7 then (0x6b0343833809d6a0afe09800c72c38b83980cdcb0e060e403270236c83680b5b68d620d402a6d835783500a9ac0d0e0cc02674038b83a80d5cf8e2a0ea0355540450210014004d1065d0640123b483f81f007e03c76907e03e00f8078ed60f803c71419c0c0e2830009dc401d76b07f01fbb583f00f9cf8e2fc08db7ac0d13ab8d0fa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698affda41fc0fc03f01f2aa021810800600247008a03c01000740340058003841820be05e02c0133dc0bb05802bc14c08e8003f41f40f906e02efc41c20c105f02f0160099e2839419bc50728326000f107603a01a00afa0030010004101f00c00410007c83d81e20e505c71419a0c9b002000c205e02e01400416003081780b80580280083f41f20f5eb06582afec1d60abfb075832fec1de0ebfb07683afbc1da0ebef073829fdc1de0e7ef074839f9418a0a5f50728317b41ca0c5e90728317ec1ba0dbdd06d832fdc1be0d7,0xb270af50ac30a910a5f0a2d09fb09c909970965093308f408c208830844081f07fc07d907c3079e07790761074907310719070106e906d106b906a1068906710659061a05db0584052d04e4049a0444042103fe03b4035d031302f002990242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 8 then (0x10007e83d01d80dc05e6002c415c0ac0540242000f907b03d01d00b89401a00600290130023801ba0da06a0330139bc0be04f826812c08eee05802bc1540a60474001e20ee07603a01a12c03600c005a02a0067403601a00c90630222000e106f03601a00a08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e3601700a004c8250111800a104f0270130090e0060028413c09c0487402e01600a90530293e01d20e60720320151c00d10670330190090ec05e02c015a0a40467602f01600ad0550292000fd07d03b01b90007c83a01aa0c505c714192085aa801f008803c009d00e07e20e505b82bc153e20eb05d82c015a0a4e282dc06f6c09001b0043f41f20f107703a019e0cde282c414204e8003841bc0d50680316000f107703b01a00a9f107402dc15e0a90527140ca04de806ed03501980c9c08d63e20e406a034419e0c50427141f80e006603200f8060d604f026012e086cc04e024011a08a0425540050018009e20ec07403841a00c105853825c0ce03901b80bc054028013c09203e017806c02e00e0050013901a80cc06402d015006e02200f805f761abfab1c0c1c807f037819009fe20ec073834019e0b0054f503681980cb0457f03e01ee0e606b5ec0e406a0330190045c80b405602a008802400a003001256022009002800c0048d808802400a003001212022009002800c004c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eb811bb41c0060db46af06b03500ac054,0x1161111710ce1084103a0ff10fa80f5f0f150ecb0e820e380dee0da40d5a0d110cc80c7f0c360bed0ba40b5b0b120ad50a8b0a680a290a1109d5098c0969093a08e408b4086a082007d707b40775075d070706b00674062b05f905a304ca044e043603dd0387034b030f02c50256020c01c201780146011400e200b0007e004c0000) else (0xe046af06b81680a90007e83d01c20db05deb006702b809c02ebc02000f207602a8114071c50668216f81700b205702a014e09604300da000f1077034019a0c1056c001c20de06803241820998e013407802000e80680292802480e0060029013009220049018008002200e00650409402a00d003801800bb001fc0fa061027807402300078839419e0c50584001f20f406c03241530007883b81d00d0056fe83e41ec0f107402e3f41e20ee074038419b0007e83e81aa0c505dff03f01f00e00408106f407c03d81a80b403a9501a807402e015802bf41f20e806c03075013809804a8212000f107703a01a00c005702a01200308f01fc09e03e010007c034011a001fc0c204101e00dc06001196010405a02a01200740237c04001f40f405502280f23807d030811404001d002d8010006102e015c0a00208c00dc04001900a004400f0007e83c41dc0e806783363805c01e008003a014005c700f605b01e008003a014cf064829812c08e044021e3807d030808003a0140065f010007d03d01d00b803c9701b807c030017809801d0802400a003000900300125006801c00c00520260124b00d803c01800b40540249401a007003001480900112801c00c005202601200229806c02e014009a04a0065f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e00646007002000c80580280088e00f004001d00d00500191c02e00f004001d00a0033141780b005682a810b0007e83d01e20eb05dc001fa0fa07a03b01770007e83d01d80dc05dc001c20de06e03401410007083781b80d806870030014209c04c0242020fe07e03e01c00c0,0x14901451140713c81371134e12de1287123011d91182112b10d4107d10330fe90f9f0f560f0d0ec30e7a0e300de60daa0d6e0cf00c8c0c280bd10b7a0b230acc0a750a1e09c70970091a08c3086c081507be0767071006b90662060b05b4055d050604af0458040103aa035302fc02a5024e020501bb0171012700dd0093004a0000))) else (if page < 10 then (0x12801c00c0052023004554088013c09a0300100064023d000e405a02b015002400a0030012fc08003f81f40dc05b02780fb9f1bb6300380100064026008f9078838419e0af054f56381955025c06e03200f806002f014803800955009e0110078012aa04400a004f02280c00400110065040d805c02080bc05a02000e8033d81760b805b829813e036d403a01700ac02400a0030013e41e20ee07603a01c20cfed46af03501980c9e20e505d82bc15b9701e20ee05f02b411c03a0174d816c03e01c00dc04c013e806ed03f81bc0c804feac7032aa04b80dc06401f00c005e02d0070012aa00bc02200f0026af07001800b405602a44009e04901800800320110075802780c005202000c805002200c88013c08a0300168080022005ed46af011c400a004f01800b4040011005f02357804e2005002780c0052020008801fb51c0e3c05e02780f804001f00b0046fc08003f81cc09e03e9401a00920300148098023da8d5e07203501980c9ac40b405602a5f010007d03a013408a03c006c001f20e106f03701a0099e046af03f817c0a804fe046af030817c0a804fac036011007802e00a00300122004f018008002200c00470235781e40b405900cc7007802000e8068028011005fe83e41d00e106c02e357071410bab838a065d620d702d01535883500fe05f02a013f1b02d815c0360177140720193448330099ab819804cbf00ac0165f805400a357033809db6c1b405acb80ba01d63405b00db1a02b805da18190048bf40ac05400b0051c581c80e0032018358033819804e02670235781680ac054,0x122911df1179110610a2108a10400ff70f5d0f1e0eab0e3a0de40d820d2c0ced0cb10c4b0bf40ba80b0e0acf0a830a1f09b0094c092708c3089e083a082207be0774071d06d1069f063b05e40598054c04ea0493044703e3039a03750350031e02d20293026e0249022401ff01da01b50190016b0146012100fc00bd007e003f0000) else (if page < 11 then (0x18004101f00f00520260120064023100278124060029010007c0232e037013c07c03701780a402355022004f02280c0040011007e0010407c03000e806402c0089601b006002d01200740231c03e813404001d00a00463807d02680b404001d00a4780c204f01f007c02c0118f01fc09e02f010007c035f20d705d82dc13e036e046af030817c0a801f8c016008201d00c805a3807d02a808003a01a8e017008201d00d0066f007f03e81e4092037e7e0fe07e01f80f974813c09000f0042e9026012001800878832415a0a904cd5507f02b80fc02eaaa0cc057013005d5541fc0a803f00a3f41f40f1070833781808efc07f03e81e40e406e03301900bc05401f0088025ac4aa811e06a01780a803e010007c03a00e0026002000dc04101f00c005e026010003a800f006002000e80680280110070032fc08003f81f40d605e02780fa3c05702780f804001f00c803a5c06e02080f805e02a008803b901a80cc02d012804801400688013c092030014808002200efe057027812004101f8043601900b8054028013209404802139f1c540de04f017eb1030817c0a804fd6207f02f815003fd5cd63ac4047ac40278d8ba20ae05400dc04f5f8120010bf00f107602ec15402c01465d07883841a204e02468707883841a204e02663406082c405c02cd620e00305540148044014009d5e0e003f817c0a804fee05d82c015e0ad04f823aaa0538220084037017809e04d02280c004001100263406682ec05c02c014554088013c092030010007402355003201100500271b17441d80bb01700b00517e8ba20ec05d82bc058028d6065d0e28130091ab838a04c02463407602ec05c02c014554009fc83241600a90520267781760b704f826813208e,0x13d513651301129d123711d4117d112610cf107810210fd80f8c0f420ef80eae0e640e250de60da70d6b0d2c0ced0cae0c720c5a0bb50b1b0a9e0a2209be095a08f60894083007da076a072b06ec06ad0695067d0665061905f4059b054f050304c4049f0460041403be031702cb0265022601cd01740135010300b7009f00560000) else (0x5f010007d032817008a03c8f00f804001f009803b5707140a204f008eae0e28356800c002080f807803701800835707140c2051027f6b076037018207c03c6b032e87141980c88003c41ca0d006282c31a030417e0360176ae0e2815758197438a065d6065d0e2814409e011d5c1c5072c400a003000e804401c008d6065d0e280175416c0ae02080ffe817c0bb0550268075ac0cba1c5042e362fc82d815c04101fdd02d815c04101fde010007d03c81a00b0038f107603a01a00cf05802bfc41dc0e50680314161920c505c02c01520a60526002000fe076037017808203e01e00e00417e0bc02000fe07903a019c0bc03e01c4b00a204d02280f006002d014eb032e87140c2051027c700b802000e8068019ac0cba1c502ac001fa0ec07203301900c505e02138a0c0028803e3005801c0080032014003eb103c81680b2019c002c010407c03000e8064011ac425c07b03b81b80c803e01800bc01dac429c0ce03701900bc054028013c09200ed6207f037819005f6e0a004f8264110085d601c5042819757071400bac0cba1c506add82c015a0aa052023230058024810403a019008eb10b002000c2054027812408a02000ed5402780bc01e0049601b007803001680a40196004001840aa05002280831a02d815c04101feec030817c0a804f94019408a03801800a404d8d016c0ae054009f7601fc0be05400ff4035785f810007f03e81b80c805e02a00fbf816c0ae04f010407f8d816c0ae03f810407ffc0ae04f026008203f00c75638183981c80660325e02e00f807802000f807403400e0066002000d004101f00f006002901300937017807c030017809804001f00b003aaa04a0070030014809804801100555409701b807c02f01680a401c004,0x140313ac1362132312fe129a125b120f11d011861147112210f010a4107f10280ff60fba0f710f3f0ef30eb70e600e0a0dc10d6b0ce10c630bff0bb30b690b370ac60a960a3f0a00099d091d08900851080807d607b1077f073606df065f062005c90572053304f4049d045e041f0392034902fd02a7025b01df016200e600730000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x880140092041014808002200ecb80b302080fc05f4006e02d014804401c00c003e001fc0a004101e00e006002000880380117e04001fc0f407902780f806f8008003f81d80dc05e02080f8060020bc02000f20760328114071ac0cba5540e2830010004101c00c003a011c505c02c01520a6042c001fa0e506e0314179fc0e006f833813dc50268016aa871415004c02400a38181c80d40660327203141580a8052fc83c41aa0c506082e015355008a01d008803400d10024810405a01d008803a5804101680a805201d008f6b07f03f018006e02f010407c037018004758197438a0e5bf40ac0540104062011eac7032aa04b80dc06402080f805e02900700132e02fc13e03a0177f03e41ea0c0008f883b81d80e8072035019e0c50580212fc08003f81e80dc04f020807f0010004f02080f8078038010007c0278004f02080f8078038018008003e013d6211e02b015009e03e010007c03a00ea001e40c204101f00f0060020d806082dc13e09904a6b108083040fc070c680b604f010407f8d015c09e02080feaa82b013c02c00f5d00480042aa83f813c07e00f55507002780c001eba009800c4001f20ea074039017c0b705780dbb5169c0b405602a55507f02600fc018aaa0fe07001f80c15541fc0cc03f0132e8027803dfc0fc07c830002374023c09e02b813c07c022010006401de20ee06282ec16e0af056827c075740b4e022ba45a90115d22d3827804401e8003e41e20e806c03401700b0bb04f826c10c084e106a830413fe20e106082ec15209f8003041760b8058028013f0007c83d01e20d805c02a75881ce000fd07c83d81b00b888013c09a030010007402200eb004b010006102f013408a03c01800b4052020a003000f206102080f80780208f018409e03e010007c03400e,0x147c141813d9137712ed1289120c11b5112810df1095105910360fea0fab0f6f0f190ecd0e760e1f0d920d600d140c7a0c3b0bff0b820b1e0aa10a2409a4094008f708b80879083a07fb07d607970758073306c206830644060505c605a1056504e504750450042b03ec0388034c031d02d4027d0226020e01c4016000c800640000) else (if page < 14 then (0x11002801040520190088032000fe070835418a0a004f4b80fe04f01b80bc052011f9070837819a0c50608267d816e0af04f821c06dabc1fc06102f815009f2803400bc052011003fd03041760b705501073c1920af054825810f1c03e813403a019008f3f07f03e00fc078aaa0a804f00a003dabc1c00730307d83dc1de0e48083e41e20119701c80dc06401f00dc06002f016804801c004f105f02bc1540a60474b80fe04f01f00c005e02a0075d0016809402400a0035f80560240082031fd07c83d81e20a9c680ae04801040630007883b01a00cf06082bf901980c806282e01400990440212fc08003f81e40bc04f01b80bfac1b60be05d822c07597c38a0900208082000fa074036013404001d00a00478a0fe07e83e81f20f107703841a80cf0480213b5155438a0d5ee06282f81760b005782b4075bc0cf05f02ec14009f04c8212aa83f815807e0165d0060828403c018aaa0e0057018005ddc0cf06282ec16e0b005782b6bc13e08f0427602ec1600ad046021b3c13e08f04257e2aa804b3c15e08f042450218109ac42fc08003f81b80c805e02a00f806f4006001fc0820380180074023ec0de06b833c19209904b6b10a081f40f206c0340150083c507b02f81700b7059029b5885f81a808003f81f40dc06402a013c07dac42fc0e406a01fc0f206402a013c08203ed6217e072035010007f03c81900a804f01f6b10bf035010007f03c81b80c805e02a00fbc41d80e707083401820b0fd06d82f81760b204f80eac0140070030010006402801100700238a0fe07e83e41e20ee07403841a80cf04802125c06702780f806002f014803be41e20e906a033018a0848003e41e80f106482676107141a97e8ba20ac0540096e9027813809800f0056000fd07c83ac1b80bc9700f806002f011803b8a0fe06702840fc04e,0x14dd1486142f13d81382133912ed12a3125a121111c711881149111710e810b810200fd70f730f270ee80eac0e6d0e160da60d420cf90cba0c4a0bb20b800b1d0aba0a7b0a3c09fd099a096b092208f308ce089f087d07fd0799074306dd068605f9056c04df045203fc03a6032a0292022e01d8018e0169012a00de0094004a0000) else (0x1820ad0548106e80278138098040010407c03801b80c00400088003841820bb05c02c013ff00b604c01040730006082ec1700b004f82678a0e505e02e01600ad054dd004f026006e017e0465d0e281680ad0007c83d81d00b805802a4142099c6c0ae0560240082031aa811c02d811407802000e80640280110037883141820b605702a410bce0be05c02dc16409601b5e010007f03c815406e019bf00a80480104063ac038a0e5067013b2e87141ca055c6c0f106082c405c028ba409c04c024002a010cba1c5072833809d97438a0ce02700171a030416409601b00b8051abc2c00fe04001840b005002781140412e067814409e03e01800bc04dd00b00548298111ce0e406782c015e0ad054822fb51d04d5fc58d6065d0e283935019e0bb05b828013e0849701b809e03e01800bc052007b505550480048021d0023c07202f015007c037010007c03a00e0027e83e41e20ee07403501a00cf06403141095500bc03e01c007c0320140088038014004aa8110042014009e04501800b4040019008de023008003c81d009204501000640297809b02d810007903a015c07c03701355402800f007003000f80740320110025e026c0b604001f40f206701f00dc065c08cba1c50b002000fa06102f01400418007f03c81b80bc04101e00dc041e40a004901800a4040019008803bab1cb417c0bb05782680fe07d03de001fc082038016807402200e0045f023808003e814409a04501000768208003e81e409204501800a4049f40f2049022810407c03000e80677014007c03001780b4040011005e0014008203e01e00a40320110067002d014809804001d0088038011ac428207d03c81840aa04101c5402000f204901800a4040019a00300168074034019008803be01e008003e01d00980380191f01800b405402000e80680197c0b705902a413208701b4700fa0610100074034014bc02000fe079030815406f7804001fc0f205802a80de2005002080b403a0110074a00f206701800bc052024de05d82dc14009f04702122006102680c003a0110075800f206102f0124082011,0x17e917ba172016c9168d163615df15a0156114f014a4141713c1136b131412d512961264121811cc118d114e10f5107510110fd50f720f4d0f0e0eb80e540e150d7b0cf10c640bd70b590adb0a5b09dd095d08ed087e080b079b072a06b9064a05db056b04fd0497043403d20371030d02b70260020901b2015b010400ae00570000))) else (if page < 16 then (0x39019e0be05802bc10803a01b00b2000f907883a81c80be05b82bc06dc80cf05d82c015e09f0426362e8839019e0be047021005c02c0146f035017c0bb050027c11c084d406782f81760a004f8212000f9078835019e0c906282c01090007883b81a80d006283041520848003c41c80d406783141820a90424001fa0e106a033c1920c50507e83e41e20e406a033c18a0c005802100235501dc0e406f03501a00cf062823810804e8003f41e80df06b03501790007883b01c80d005782b7e41c20d006683041330007883b81a80d006282c0152084f105f02dc15e0aa054f883901760b705682a7b81c80de06a034019e0c9047013bb81c80be05d82c015e08e0427c83841a80d0066830413fa80cf05f02dc14009f0424001c20d40678324182099e406782f81760b005782139019e0be05782a814c084e406782f815e0aa053027f819740aaa06a0330193c419a0bb05b82bc15be20e405f02bc15208e0424001f20f107703901a00cd0584001e20ee072034019a0b0054c001e20e406803341820ad0467883bc1c80afe406f034019e0ca06302bc109c20df06a027f841be0d4067f5039016e0a9053f8839019e0cd05d82b4153e20ef072033fab81cbb51d040e5fa0e106e835bbc1d20e4055c001c20d40678334182099df06a033c13fb40d606a7503981c974825809c04801b009a03c01800b4049da0e7fabc2500fe07c01f80d406401800bc052024aaa0e006082c40e00600176ec009c7007802d0100074034019008cb0078030016808c03a0119700f806002f011807c023c506b82f81700b7059029806d8d8ba20af0538104073dacb4c0e1067830413c04e02080e79f83f81dc0e4068033416008103f01c00838d02820b605702a010806e02780f8070030cbc63605d02b813c04101fcb80dc04f01f00c005e02a008f402c0152097043ef033c17c0b704f8268114084,0x157e150e149d144713c71364130e129d122c11bb115710cd10400fe90f920f490ed80e8f0e460dd60d730d1d0cc70c700c1a0bc40b6e0b220ad90a830a1f09bb0957092808c508960867082b07d507a6078e0769073a070b06b406850663064105c105a9051c04c304ab044703f00399033502e9027601e9015c0103009f00630000) else (if page < 17 then (0xd6207f02f815009fac42fc08003f81e40dc05402780f806fdc0e405f02ec1600af04f8213b583901aa0cc06403141820bb04201f00f00410184001e20ee072834018b74013c09c02d806ee8027013008002e010407c03001000338a0810274001fa0f907883841820bbba0554070830414205001e00e00600190088012000f107703901a00c9062830415b0007e83c41dc0c9062830415b0007e83c41c20de0648314141cfc1fc0fc07c0204083bb41fc0fc07002040830007e83e41e20e905dc001fa0f90708364177bb41fc0f80700204083ec0be05d82e012c09001b00438a10007e83c41c20ce0668306000f1072033c19a0c1056c001840bc04d018007402200ee283381980c802700171c16c0a8053f1419c0cc064015409ddc0de06082c015e0a004f82135895501a808003f818408a04101c00c004001f00e8038009fa0f107283801a80cc0628304139c502700c70415c09002080c6000f107203841a80c506082c015e0ad0424001e20ee07083341820adcba1c506a833809d7e018209002080c78103380fe06102f8153589740aab1e01f00bc04001f0098046dc1520a004f826410bda8d5e5d02aafc83541820a902080c25806b02080c005a02400e80472f18d41f40be05e02c813403acba1c507f03380de02feac7032fd155025c0ac05401b80c803e01800bc01c004de06e83641a80be050027c11dabc25c072037019007c03001780b40520220070012d4024009e02f009003c00997438a085032e362fc82f81700b2053025806dac0cba1c508003841a80cf0608267841be0c104ffa03901a80cc06403141780b80596b10bc031410007f03c81a80aa04501c7883941a00ce06282c015df20d80628280132085fd07c83c41c80cf06682ee800c002080f806002501044005e029010006402200e006554027807c01e004d625d22aa8240021e20e405f02dc1600af04702138a0e006a82400a204f0085d02aa83f019807c0267703501a00cf05f028013e084,0x16a8166915e9158614df1495145613d613b3135c12c2125111ed1189113d10f110a7105d10110fae0f4a0ef30e900e460e170dcd0d6a0ca90c390c160bda0b4f0af80ab90a7a0a2e0a0909b20969093708ee088a082407d8072406c1061a05c1058f052904b6048704170397034102f802a2024b01e701a80169010600af00630000) else (0x13408a04101800b405202000e806402300050026810407c038018008003a0110075d006a033c1820be0420078031ac038a0e502ac001fc0f107283141600aed5e1c507f03801980c804f017fe01de0e907203201517c04001f40f206b02e01040799c0cc06081380999c0cc060813809803fe1067033018204e02670834019c0cc060813809941026811408203001000740280110076a030417c0bb05b82bc152099042010406dc506082dc14009f04c823bb817c0b005782a807003001480900400110060023c41c20c105d82e015e09fcba1c509703f819c03e01800bc04c00ed6265d2e815502820c104c013808203e00f804401c00a0027141f40c105d82dc1350007883901c20d4062830415e0a90427703141820bb05782b40758d8ba20ee062830417603a01700b3c41d00e106b832418c088e406d83041780bb05c02dc13409601d00dae804b80dc04101f00c005e01b00b804802200e0026b032e871422004f01800a4040019008803bf41f20ea06c03141820b8d6065d0e283f819c05f00fdfa2e8830408202c01465d0e283800a204f008e5c07b030412c03a01b6362fc83041760a604b00da8008002080f80780300100066fc030408202c01470235783800be05400feaf07f017c0a804f00ff1423c0fc07203681820bb05c02dc0bc03e010007c01d55008a0170050026c006102f01600a004d0100076e8155400f1c020807c03a019008802f3813c0900478217f01e00e006002f01680a40400190088038019ab8aa81c5088013c05a0290100046aa04b80dc06701f00c005e02d00700138a0fa05f02f01760b204d44008a030010004401c005b002000c205e02c013c040011ed46af0a703380dc06402f01500a004f024803b2e871429c0e006701b80c005e028013c09200e8003e41e20e407083781a80c50500213e81820bc05d82dc13403a8003081780a004d0100074034011f905c813b7601ceaa008fb51554120010ed45a7009ec032417009904b025010fd041fc0e003f01835807141980c8002eb132e87141aa0ce04001fc0f204f01865d0e28330190065,0x17ed177116e71681164f15f81592154914e514a91460141713c1134312b9126211be116810e810270fdd0f5f0f090e960e400db60d0f0c820c2c0bd30b870b3b0aef0a960a3209f309a7095b08a9086a080607e1078a074e06b9064605c6056f051804b4041a0380030202ac023c021a020201ea01b80193013d00fe00bf003f0000)))) else (if page < 21 then (if page < 19 then (0x5d008802781380900278134060020e046af0b001e40c205e028010404001de28138093e20e407083781a80cf066032018209e048022810c04e020f883901c20de06a033c18208e0270106aa04440dc05e02080f806002f010007c022004f9078833c18a0c105481040610007c83c41dc0e40668304153ac42f817807e038010007f03c815008203cdd85d02aa04781c80d4060817808203e00f803a000fd07c83941c20c5060f6a357955025c06e03200f806002f01680380098d816c0ae04f010407fc504f813b8a061027013407c01d008f1419c09f027756381955025c110037019008a03e01800bc05a020008803b781a80c105f02dc15209f04c821006d4104001840bc04902280c005a02000e8047b81c80c105f02bc15209f0426b10b002000fe07b03081780a002000cf141f00e406a030417c0bb05c02dc15c0a8052028013e0948083e41820410180082e9047013809804800f004001a0080032fc046015009c04c0240070016f1072833c18a0c105f81078a0c105c02dc1640a604f825b1a04d825c12805b02b815006e02280f807003001780a743071419c0550274a00ca04501c00c0052008f907883901a00cd06082bec0080030817809202000c80472e871419c0650275f02e016e0b205702a012c08f01b5fa0540260082039bf0110056027012005001800800117804001e40d005502280e35707141980c8aaa1c507f033019007efe06603200fc0510278046e8046013809801c00a402c011e2835410b9741980c8062815408b820af042810407f820be05d82c815409e04e02280838207f02080fff81ee0e006702f814009f04b023b2f17e438a0c105f02bc13e03a01b5d00b0814009e04501e00c005a02000e80463811a01e00e804001e00e805001800ad62160062830417008003f818409e02000e80475881fc0de064027f2035019e0cd06582f816e08401b7141f40be05e02ec16408b01d4201fc0fa07b03c81dc06d1c02e00f004001d009f020e282140d406603201680adc507c838419c0cd04f007aaa044418a05502280f007002000e80678a0f9070833819a05fbf40c104f024008203100f75635781ce3803c016808003a013008eb00e2833810a04e,0x192b18b818381815175716da164015dd157914ec145213fb1361131512f2129b126b11aa112d10a2103f0fbf0f000eb60e360dd00d7a0d160c620c230bcc0b760b120ad30a630a2409b1095a092808dc0886082007fd07b10775070506d6066605f3056604e8044e040f039f033b02e5029b023501de015e011400bb0096003f0000) else (if page < 20 then (0x35785f02f00fe07e03e00fc06402e016008203c01c4b00f606b01e00c005a024c004001dc0ce04101f00f00600290126b006603200a204f008e3407883b01d00d00678240082031d621c508083f81e20e5060024008203e0106b10bf05801a808003f81e40c8061027811407c020e2833815009f0480104063c507203041760af056827f9f83f81f00f107403401600ad0408106bf00dc03e0170050013781a80c105d828013e08e0424001fa0e605d82b414baa0c505c0280132096be02000fa079035813408201dd5e5550e283801980c803065d0e28330190005e806282e01600a9042f4107c03800f0060cf06482dc15e099047021ee8155023009c04c00e0040016008802b5785801fc08003081700a004f02280831b02d815004101cc001fa0f707a03bc1d60e405e5801fa0f9062830417008003081780a0020f906602400c2051cb81c50bf04781fc0f9078835419e0c105c01fc0fa05e02080f806002000f8047e41980900308144021ac41f20cc04801840a2010c6c5f909703501820be05d82dc0dc03e01b00c005e00ebf00a804c0240013c20da06c83263007902480e004001900a004758997438a0c004282000fe04f02080f806002f010003be41ee0e406f036c19e0be05d82dc13e08401d6702b812008f042f0236c9ac0d0e1c508003f41f20f107201840ba01dd6065d0e284400a004f02080c005202000e804401d40078030016808c04001d008803a040fe0418003e41ce0d7064c001e20ec06803141820af8003f41e20e1064831418209fe807083401920c60548266000f907a03c41d00e40660314132084ba011e04f02600ae04f01f008804000ee045540e283040c004f01c00c0040011007dd02aa04001fc0fc07c83841a00c5060817808203e01e00e004001f00e804401c0048003c41c80d006082bc13e084e284001f80f907883901c20d40660304108041f107503901700b705802a41490007c83d01ce0b7054e3605702a01200410188046000fd07c83c41c80d40688314182084ba455507002400c00108003f41c20de068033c19a099d5c1c508003c41c20d4067033018209902780f006002000e8047c41c20c105e02ec1700af05076a358155438a0e58003e41ca0e10628267579740aaa0e003076a2e815541c0060cba5d00e2844019804f02480c004001d008c001c20d40678324140099,0x1ae61a3f19e8196b191f18ac181f1778172116ca164a15fe159b1551150814a4144b140c13c31384132e12ae122e11ef118b110010c40fc20f790f200e6c0e2d0dfe0d9a0ce60c4f0c130b6c0ac50a560a3409f709a0093c08e6086807e8075b064c05e8055004ed04a3044a03cc0380031c024e01eb01ac0162012300e400570000) else (0x2aa071417c0bb05b82b410801f00e806c00997438a0fe02f813c03fdac38a14107883841800bc05d82dc10004101f00e806002f00fdd02aa81cf5019e0bb057828013e09904771417c0bc05d82dc15409ae283e41c80cf05f02ec1700b70578298109974ba01c50a0838013c09c030015009e03e01e00832f17e41c80d4068033c1920af04c823810804101f807f2f17e41c80d4068033c1920be057826411c08401d00dafc05001800ac0540200082030d5e5d02aa05041c009e04e01800a804f02280f80780200026af2e805041c009c030017809e04502080f806e01f0026c307f03800be04f00fdd008c027013005802080235885f81a808003f81e40c805401f00bc03fc506f835017c0bc05d82e016f0007f03841aa0c506082832e05f818208404001fc0dc05e02080f807803a01c00d80618d038a14106a03041760ae054027810806e027810407c03801873e2aa071425c06e02780f806002f01480123c05e02780f805e02000f806ae8030013809802c010407c03000476b07f03e018006e02f0104078037c6c0ae04f01fc08203fc6c0ae056027808203f0166102f015c0a004d01b808003a019e2826010a04c0240063811ac0cba1c506002000c204f02080f005e019aa80c004001b809e04101f00c005e01d00c8012aa030010006e02080f806002f00e806401c004ba01c5060027013008003901b808203e01d00c005e01e009003a3803c015808003a019005e340e284b81a80c105f02ec1700b205702a00dc04101f00c005e00ec6c5f90e284781c80c105f02f01760a902f00f806c02000f803b8a0e505e02e016409c04c65d2e8071423c09c02f00f804001f00c803b2e95f838a05a02a00dc03e01700565d2e8071413801f00d806402e012c6c5f909703501820be05d81b807c03601800bc01d2c08e00f006002d012008003a014005dfa2e8955025011805602a0070030010006402800a0025fa2e8871425812805602a0078038018008f2e871426c0b602d00f8070037011807f0008203e018009c03a019003c60180080024811408202d014806402997019e0c505802bc15a03a01b4d816c03e01c00dc046016ba017c04e026010007d03a013408a04101f00c2080872e87141e20d106781835887141a80c004001fc0fa07902c010407c030d6265d0e285f81980c804001fc0fa06e02780fbb59ac0c6a1c508083c41c20c002080f806e030017f883841920b00548280133ac0cba1c508003841bc0cf0500267ab1c0cc6855409702d815c06e03200f806000e0024001c20de0678334140099d6214103e81e40b8058020f883841bc0d50628283ab1c0cc6c5d109702b8158072032013c07c037018004801c004e284b81fc0f807002040c004f02080f806002f016f563819978c6c5f92aa04b81a80cf05b828013e084032013c060004cba1c50bf03f01f00d4066032010007f037019009e03e,0x20d620491ffd1f2f1f0a1ea71e501dc51d1e1c6a1bb61b501a8f19db198f193618a9184517ee172d165f15d2156e14fb1488143c13e31374132a129011f6115c108e10370f5c0e8e0e370daa0d370cc40c1d0b9f0aeb0a5e09de097b08fd0897084007a60792074606ac0612056b051504a203fb03a4034b03020234018f00b40000))) else (if page < 22 then (0x3581974aa81c5088013c08203000e8047811abccba5540e282000c204f02080c003a011fd07883841820be05c02bc133c507e83c41c20cf02080c4023fa0f1070833c13e099e046af0b002000f2061027811408201d008dd02aa83f81f007e03c5d02aa801620030013808002200c003dd02aa802e440830007f03841aa0d0067031413d2807883b81d80e105e02c015a0aa01c00c0052026ed617c07e03e010007a02e00f32e07141a80c105c02b81580a804001b808203e01e003b2e87142000f907a035416e07ecba1c5067032009db68d5e5d007c83841b20d404e02600a804f02080f803e00ee283e019c0c803c013b8a0fd07883901c20d4068033c1760b00426ed07f03e41e20ee07203801a00bb05b82040830007e83e41e20ee07403901a00b79704b00d603e01e00c005e02d014803ba0155025c0e407001900c004f01f00c005e02d0026b10bf02000fe07d03201780a804f01f6af0bf03901c008003f81f40c806002a013c07de20ed06a032018a0ad0424b007803001780b404801d005c001e20d4068033c18a0b005482132e87141e20e106a033c1980c805802100f141026811408203001680a403a014e2837819e0bb05b82b413e09a0427703901820bb05802bc11c084fe07c03c41dc0e807003501a00cf0628300160084d6065d2bf071425c11e07f033807c030017808003fac42fc0d404001fc0f206402f015009e03eaa810007883b81a00c0040017808a04101f00e006002d014807c01dabccba1c50a0838019e08003f81e40e005e02780f805e02000ff6b3581974bf45d10e285041f80f805602a010003c01876a32e87142fc0c004001fc0f206e032017808203e01e5f025808003e81e409a04501e00c005a029ed471735798d025c0ae05602a009e03e0024001fa0fa07703841ac0d4068033c1920c505d82c815c0ac04700eb2f18d42000fd07703841ac0d4068033c1920c505f02ec11c03ad5e0f107203801bc0d406082f81760b703f0183901680ac05401b007802e01200365d2aa07141c00cc06402000f204f0208074033ac0cba1c50b002000f206102f013c098020d621c50b003e0180080030808003a00fd6216007c038010005e028008003b2e02780f806002f011e5d0e285040780380100074032013cba5d02aa071428209c04c02100bc04f01f00f007002000fe5d2aa07142820fe02780f807803801800b405202000f807400997438a12c09403900f203c01c00c005a02900e8016aa04b025010007883b81a00b001e00e006002d01480775783f80de06402780beaa0300100065022810407c03001680a6aa04a018004101f00e0060029012007403200a0025540a0817809e04501f00f007003001680a404001f00e8012aa04780bc04f01f00dc04001f00500132e95f838a05a01b807c02e00acba1c508f02140ac04f01f008003e01d0076b034384701e20e406a034019e0be05b82b410804101b0074034019,0x215220d220381fd51f711f281e9b1e4f1e2a1dd31dae1d991d351c901c2a1b761b101ad11a1019c6193b18a1183017b2170b168b15f1159b153714c6143913c8135712f4125011a9111c10410f730ebf0e0b0d800cf30c1a0b4c0ab20a4309a9091c089c082907df076c06ab05dd05360482043603b6030f024e01ce016800db0000) else (if page < 23 then (0x1ac0cba1c507883901c20cf05802b41520998003f41f20d5062830757174038a11004f027009e04101800a40230007883841bc0cd0500267b51abcbf0110070030413804f0228104060011cba1c50880380182060027810406001d008803a000f106082f015e09f04cc001fa0f9078838019c0c506082bc121c507f03f01e20e40708378182099040810403a011e2a0fe07e038010206f032013c08202f8003f41e20ee072035018a0c1056821358197438a10007e83c41c20ce060827e000fe07e83e41e20e406a03141820b805b02a410997438a0fe078830010204101880478a10007e83941c00bc04e6ec0e2850409e03e01800bc04001d008c001e20d4068033c18a0af0548213f813c07e027804401e0048003e41c80e1067831413e099027eb032e87142000e1067827c133ac0cba1c5060013c08203e01800a403a01100773f07f03f018008102080475807141e20e10608210082031008f141e20e506082bc13809003f00ff2e87141e20c105c02d815e0a904f81e2fd17442580ee07203041600af04f823810804100e804758197438a0f106082bc09c041d6065d2e887142200c1027810406001d008803afc155438a14107f03f01c00c1027810406001d008803bc419e0c505b82c015e0ad054eb12e91554130018cba5d00e285041f80e0040013c08203000e80479f83f81f80c003f01e00237e81e20e106783141800be05c02dc15e099014007b3c18a0be05c02dc1600af054eb132e87142c00fc070020009e02000e804758197438a0cf05f02c015e0ade046b032e87142c00e0040013c04001d008eb10b003f01c0080028013c08a02000ec001e20e4067833415e0a9d5e5d02aa85801fc0fc070013c03a011e106002dc15e09f04ceb032e87141e20cf06402bc15a0a90477141e20cf05b82bc15a09ff1067831416e0af054827f2e974038a0c005602a010005002080f806001d008803ae8155438a141035013c09804101f00f006002f0148046fd17441820410188046e9155425811c04c00f006002d0100074030011e2830416e0af054827f8a0fd078833c1600af05682a4138090aa8110028013c08a030014808003a011aaa1c5067030409c04ced65550e285001e20cf06082000c204c024010407c03c018678300100061028013c09a04101f00c003a011d5c5550e285041fa0ec07001fc0c004f024810407c0300178074023ac0d5e65d2aa871425811c08803f41e20e1060027813206002080c003a011d6065d2e8871422010007e83c41c80c0028010406001d008803b819ac0cba1c508f838019c08003f81c80c005e028013c07c022009003bb59abccba1c50b004041fa0f1040018409e02000e80478a0e006a8180098048cba5540e284401fa0c104f81c00c0041018007402397438a0ce06081380997e0aa811006082700a004f0228104060011,0x205d1fd01f861ef91ea21e081d6e1d171c991bf41b741af61a7619d1195e19071887181617c0174f16e9164f15f615831512149213de137812de122a11c7118810ee10950fee0f8b0efe0e980e0b0d8b0d340cb40c6b0beb0b940b3e0a8a09d6098a08f008a6082807a8075c069b0604052904340366027e01ca018000d9008d0000) else (0x358197438a14107f03f01e20e4070033c18a0c104f02000c0054027013409004502080f806002000e8044019ac02820fe07e03c41c80e0067830413c080030013009003e01e00e806002000e80471a05041820bb02f00f8074030017808003e01d00700135805041fc0fc078839019e0c1040018408203e0180074023e20e406783041760af0426b00e28354098048d600fe07e03901c00c004f020008203e0180074023fc0fd07883901c00cf040010407c01d008e342aa03c41dc0e406082ec03e011007eb12e805041a809e04001fc0c204501f00c004001d008803b589974ba012c09403c41820b104f010406001d008803f5898d82820d405702b015009e04001fc0c204501f00c004001d008803b5897402820d404f02000fe06102280f804001d00700135883f81fa0f1070033c10004f02080f806001d008eb032e87142820fe07c03c41d20e4070033c10004f01f008003a0118003f41e20ee07203401980b005602a758174038a11e08803f81c009e042818009003e018008003a0110026b00e28214098048d5e5d008f04401c009e03f81800a804501f00c004001d0088030009fc0f1072038019e09f040010407c01d008eb031a84001e20e4067827c08203a0188046000f107703501a00c505682a410997438a10007e83c41c80cf05801c0098048d601c5042814409e011d6063408803f41e20e4070035019e0bb05b82b813e04100e80471a03f41e20cf02080c403b5f819e080027810407c03701800bc05a01d008fe83c41c80e006a033c1800bb05b827c13809004200ea080ec03bcfccba1c507f03c41a00cf05802040e0041ee07083041600af04f8212aa871423010007f03f41c20cf03f012407002000c805002397438a0d50260122fc17402820a804e010406e03000c8044014004aaa1c507281300917e8ba21c508803c419e0b7057827c06002000e8064023ac0cba1c508003e41e20e106f035014155438a1100278104060005fd07c83841bc0d806802df9f15579f169e000f9078833c18a0b0054eb032e87141e20ee06782f814009fd6065d0e2818408203000e806402200ed5e0fe070033818a0c105782040e0041d600f106082bc13e041018eb032e84401c00c1057018009e04100e8047581974ba01c508803800c004f02080c003a0118e018409a03c0100074028011aa8110028013c08a0300100074022008dda0fe07883901c00d4062830415e0840408106c0080030815409e0450100076e887142800f106002dc15e09f0400104079c50b003801aa080030817809e0480208074021ac438a16004282000c2054027810403a010d6065d0e283c41c00cf057827c132081020f022d405040a804f022810407c01f00e8068021c08d6065d0e2838018008002080f806001dd620f807002000a004f022810407c03000eeb032e87141e20e106f0304133ac0cba1c508003841a80c104c813b5887141fa0f9078838018009904001fc08203e01800bc03a010d6065d0e283f41f20f106f033c13208e,0x223620d91fca1f161e551dff1dc01d191c8f1c0f1b4e1a9a19b218fe1857177c16fe162315e41509147f13f2138112f412a811da118110e7103610150f880f320e710e320d980d590ca50c250bcc0b760b5e0b460aef0a7c09fc097c0923089607fc07980718067e061a058d04f5046803db034102b4022701c1014e00800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1535 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11065 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000200000000000000005002001100008022000000004000000100000001001061224001000120021000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11066 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11066 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11066 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11066 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11066 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11066 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11066 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11066 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11066 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11066 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11066 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11066 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11066 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11066 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11066 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11066 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11066 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11066 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11066 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11066 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11066 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11066 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11066 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 63, refAt (1472+i.val)<11066 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1535) : refAt i<11066 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11066, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1535) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11066, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1535
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb580e2802d6069600b581a3802d6068600b580d3802d605ee00b58153802d6016a00b781ad802de06c600b78064802de113e00b78380802de016e00c585f9803160c6200c5835e8031616e600c581748031602be00c5824580316028200c580a180316002e00c5807382b8a016b0343005ac070c016b0075005ac2f14016b035d005ac07ec016b0361005ac02bc016b0b01005ac22bc016b0a79005ac2bb4016b0af1005ac2ebc016b0a1d005ac0374016b0b97005ac069c016b02f7005ac1314016b0b77005ac1ebc016b0509005ac02d4018b083b0062c256c018b09410062c125c018b06310062c1af4018b01410062c0ba402bd00b580d3802d605ee00b5806e802d600ee00b5803c802d6054e00b5850e802d60dd600b58380802d6016a00c580628031e018e00fb82d3803ee09f600fb8318803ee0d7a00fb8481803ee043a00fb8174803ee0282015e8071c07dc01c703610071c0d3c01c705c30071c0d4401c7037f0071c1bd401c700af0071c2cd401c703250071c131401c701df0071c02fc01c703710071c2a8401c7019302f94033615d600cd850e80336178a00cd81ae803360d9600cd81a680336069200cd80fe8033603f600cd8153803360f6600cd85eb8033617de00cd807180336076600cd828f80336098a00cd81ad8033606b200cd807d8033603fe00cd84238033612f600cd84b18033606ca00cd8039803360c8600cd822580336162a00cd80e980336053200cd81508033606c600cd84a98033612e600cd84e980336070e00cd824a803360c4a00cd81a380336019a043781a5810de070a043785de810de075604378178810de05aa043780a6810de14be043781d8810de048a043785fa810de0fd204378243810de03720437849e810de0016043780de810de086e046780178108206cb0bc501b2c0d7406cb01fb01b2c07f406cb0bef01b2c038c06cb051f01b2c0ecc06cb04c501b2c03ec06cb01ff01b2c211c06cb035901b2c0d6c06cb0bd701b2c1ecc06cb02a701b2c287406cb007901b2c01ec06cb010b01b2c111406cb024301b2c0d8c06cb089301b2c254c06cb097301b2c0d9408cf034b0233c123c08cf03470233c0d0c08cf04950233c189408cf08390233c0a8408cf00cd0233c272c08cf0bed042540d9600fe0365803e80d96178a036581ae80d9603f6036580fe80d9603fe036584b180d9612f60365842380d960f660365857580d96143a0365836580d96054e036585de80d960756036581d880d96048a036581b28119e070a046781a38119e06860467824a8119e092e0467841c8119e17ca046785f48119e05420a9081d5c11dc075703cf01d5c126c06d1036585e280d9606ba036580fd80d9603fa036580ff80d9612f6036584b180d96177a0365803f80d9600fa0365842380d960a5e0365829680d960f660365857580d96143a0365836580d96069a036581a480d96068a0365815380d9617ea036581d880d96048a036585f380d960536036581c580d9606860365824a80d96092e0365841c80d9617d20365815082a4205370013014dc135c05370619014dc0d040d61024581d8809160f660245842b8091610d602f88121c03fc048700f10121c0ecc048704c50121c0d640487051f0121c0a940487071b04b7403ee06b200fb81ad803ee178a00fb81ae803ee054e00fb850e803ee06be00fb8311803ee08ce00fb81b1803ee01ba06028071c2fbc01c707b30071c2bac01c70a1d0071c2f1401c7035d0071c1b2c01c7034d0071c0d2401c701fd0071c07ec01c702a70071c038c01f701d1007dc211c01f7004b007dc013401f7004f007dc07fc01f70623007dc100401f701d7007dc16ac01f705db007dc03ec048703b10121c01bc04870ac70121c0a7c048702a50121c265c048706550121c090c048b06b901224075e03a201d785e28075e06ba01d780fe8075e038601d785758075e069601d782478075e068e01d7836a8075e0a0e01d7828a8075e0db201d783b18075e032201d7809b8075e05e601d781698075e0f4601d782078075e0b5201d783a680eaa01f707b3007dc07f401f705ab007dc176c01f70be1007dc0ec4157900e385f78038e17ae00e383d98038e178a00e381ae8038e03fa00e381538038e143a00e385f88038e0b2a00e380398038e117a00e3814c8038e053600e3814f8038e054a00e381508038e01f600e385ee8038e076e00e382428038e06ae00e383cf8038e03ae00e381a58038e068e00e3845d8038e092a00e384b98038e06ca00e3807181b2203af01d7050dc2f141437035d050dc07f414370a1d050dc0d3c143705ab050dc176c14370a1b05fbc0d4417ef03a105fbc0e0c17ef03cb05fbc131417ef09db05fbc0d6417ef095305fbc1a3c17ef06c905fbc07ac07e10bdd80fd82f7603fa0bdd80ff82f7612f60bdd828582f760a120bdd81a582f7607420bdd81a382f7607060bdd824a82f7607960bdd84b98276a01f70bc5007dc0d7401f701fb007dc07f401f701ff007dc25ec01f702a7007dc287401f70963007dc142c01f70bdb007dc142401f7034b007dc123c01f703a1007dc0d1c01f7048d007dc0bc401f704f7007dc0d0c01f708bb007dc125401f702d5007dc053401f7079f007dc18c401f7000b007dc25cc01f70711007dc0d9401f706ad007dc030401f70437007dc245401f700fb05eec07d40869059585e28165606ba059580fd8165603fa059585eb8165617de059585f88165603fe059584bd81656054e0595850e8165600f20595803a8165600f60595807f8165617ee059585fd81656076e0595833481656010a0595800681656090a059581ab8165617fa059581a581656091e059581a3816560686059583128165617ba059585fa816560916059580098165617f20595820b816560e4e059582af8165606b2059582ca82ffe098a038285fec287417fb02a705fec2f1417fb0bd705fec2fbc17fb0bf105fec0d7417fb01fb05fec07f417fb01ff05fec25ec17fb0bf705fec2fec17fb000d05fec021417f9) (ReplayFast.packedGroup 3 0x963005bc120c016f03270244402d6143a00b585e2802d606ba00b58066802d601ba00b58071802d6069600b581a3802d6068600b581b0802d6034e00b5817b802d600ea00b580e1802d612ca00b5805a802de001a00b78381802de017e00b78439802de002e00b785b98122a016b0a1d005ac2f14016b035d005ac07ec016b00dd005ac2594016b0b97005ac02bc016b00cd005ac038c016b048f005ac0d84016b01a7005ac07f4016b00b5005bc0bac016f0321005bc2184016f0b7d005bc273c016f040d005bc0fec016f06f5005bc1e8c016f04a7005bc1264016f0311005bc2654016f019301f8402d6178a00b581ae802d606c200b5850e802d601ba00b58071802d6091e00b580a8802d612ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x327005ac0d3c016b0947005ac120c016b034b005ac19a4016b000d005ac0d1c016b034305ec4009e01ba0027803d8009e00ea002780668009e178a002781ae8009e143a002780718009e0696002781a38009e06860027805a8009e0c4a0027805b8009e015e0027800a8009e0196002783008009e082e0027801380c92016f097b005bc0dfc016f) (ReplayFast.packedGroup 1 0x5ac01ec016b0075005ac07ec016b0961005ac25ec016b026b005ac09c4016b037f005ac124c016b))))
def a0 : List (Nat × Nat) := [(19,0xd6014107f03f41e20e407002000c204101f00c003a011), (90,0x6b00e285041fc0e0067018009c03e018008003a011), (91,0x358071419c06102700f803a011), (102,0x1fc0f1072038019e08002080f803a011), (113,0xd6065d0e285801fc0fd078838019c080030808003a011), (235,0xcb80f1072033c08203101700b005001d), (289,0x6b10a083f01c008003f81e408203c), (290,0x10007883901a80cf062830415a084), (333,0x2e9027805e022009004401e004), (469,0x65d0e28214098048), (1518,0x35807141e20e006783040f00600260104060028)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d84728121a020703610081c0e340207014d0081c005c0207082b04e24038e01c600fa8065c2f140197035d0065c0d8401970aeb0065c2874019706cb0065c0364019700c50065c0d1c019700b701c240316178a00c581ae8031603f600c5815380316143a00c581a180316123e08ba805bc0d74016f0361005bc0544016f034d005bc0e34016f0921005bc0e2c016f0017005bc20ac138900b585e2802d606ba00b581b0802d6054e00b5850e802d6108e00b584bd802d606fe00b5805b802d600e600b5845e802d6091200b580e9802d6054a00b58150802d6045a00b58137802d6049a00b580c0802d612a600b580a1802d60c1a00b5816d8140a004f0bc50013c0d74004f00cd0013c0d84004f0aeb0013c2874004f06cb0013c0d34004f03490013c0a9c004f01c30013c09ac004f00b50013c009c018b083d0062c2114018b0b210062c2e8c018b03470062c0d2c018b05c305384009e143a002785e28009e06ba002780668009e04d60027805a8009e004e00c5807f8031600f600c5803a8031606c200c580fd80316054e00c580e180316018a00cb81a58032e091e00cb81a38032e05e200cb80d38032e068600cb82fd8032e003600cb81398032e16ee00cb84c38032e114200cb81ad8032e06b200cb80658040e0c4a010385348040e14ca010382268040e088e010385338040e0382010380fa8040e112e048c8065c009c019701c30065c01d401970bc50065c0d74019700cd0065c0d840197026b0065c2874019700b50065c03140197034b0065c0d1c019701fb0065c123c019701a70065c17ec01970b770065c0d640197035b0065c2f3c0197001b0065c07640197010b0065c03fc019700810065c0a9c019701510065c032c020709530081c267c0207048b0081c039c020706dd0081c10cc020701cd0081c040c02bb01f500aec108c02bb0447028d4040e0392010381758040e091e010381788040e0696010383788040e0292010382cb8040e05ae010380a18040e031603dc8065c2f140197035d0065c0334019703610065c09ac01970a1d0065c02d4019700c50065c123c019701510065c009c0197034b0065c069c019705fb0065c0e84019703830065c0f2c019701c30065c01d4019703470065c07ec01970b770065c0d640197035b0065c2f3c019700ad0065c02ac0197010b0065c03fc019700f10065c0a9c019700cb0081c276c0207015d0081c0a940207010301b2c031c06cb048b01b2c1efc10f50103828d8040e088e01038081811e2018b00750062c0314043900b58423802d204d700270135c037404d70bc50135c0d7404d700cd0135c0d8404d70aeb0135c287404d700b70135c02bc04d700fb0135c0d2c04d7048f0135c0d1c04d7083d00d3c0d1c034f034300d3c0374034f007500d3c2f14034f035d00d3c07ec034f01c300d3c2c04034f0b4700d3c2cbc034f01b900d3c005c034f04a700d3c122c034f07bf00d3c04f4157d00fb8057803ee03f600fb81a7803ee166a00fb81a8803ee098a00fb84ea803ee018203588013c0374004f0bc50013c0d74004f00cd0013c0d84004f0aeb0013c2874004f06cb0013c0d34004f03490013c0a9c004f01c30013c009c01f70847007dc20f401f70845007dc2c8401f70ba3007dc0d1c01f7034b007dc170c01f700e305384009e178a002781ae8009e019a002781b08009e034e0027803a8009e03fa002780fd8009e0386002785758009e143a00278013803ee016a00fb807d809ae043a026b81a5809ae091e026b81a3809ae0686026b8312809ae12fe026b800a809ae1142026b8188809ae0a12026b813580d9604e6036585b880d9614ca036585fc8122a062300150188c28740623057d0188c19741175026b803a809ae143a026b85e2809ae06ba026b80fd809ae043a026b81a5809ae068e026b81a1809ae0c4a026b800a809ae1142026b8575809ae0386026b84bf809ae0216026b80fe809ae054e026b85ed809ae0a12026b8139809ae0742026b85bb809ae0dce026b84c3809ae14ca026b81c1809ae06b6026b81b1809ae0f62026b8534809ae14ce026b8152809ae010e026b81cf8296a043b0bc5010ec0d74043b0b75010ec2bfc043b00150319403ee143a00fb85e2803ee06ba00fb8066803ee004e00fb805a803ee00ea00fb81b0803ee03de00fb80fd803ee038600fb8062803ee069600fb8247803ee068e00fb81a1803ee01f6021d8055808760c0e021d8580808760372021d800b80876130e021d835d808760f36021d8253808760f7e0abe807dc2f1401f7035d007dc033401f70361007dc009c01f70a1d007dc02d401f700c5007dc0d2c01f70347007dc0d0c01f7048f007dc069c01f70081007dc01d401f701fd007dc07ec01f701c3007dc2bac01f700fb010ec2f6c043b0509010ec2c1c043b00cb010ec2ddc043b0987010ec0bac043b0321010ec2184043b0b71010ec0d6c043b0579010ec1034043b03fb010ec122c043b07a3010ec039c043b019f010ec10cc043b0b6702cb403ee00ea00fb80f7803ee178a00fb81ae803ee143a00fb8289803ee130e00fb8314803ee094e00fb824c803ee032600fb8588803ee0d7600fb83cd803ee0f7e00fb835b82afa01970bc50065c0d74019700cd0065c0d8401970a1d0065c02d4019700c50065c0d2c019703470065c0d0c0197048f0065c042c019700f10065c0204019700750065c07f4019701fb0065c070c01970bdb0065c1424019703a10065c2ddc019706e70065c261c019703830065c0d6c019703630065c1ec4019705790065c2c04019702a50065c2284019701d90065c267c0197048b0065c039c019704330065c0724019700c70065c146c019702a90065c021c019704790065c1c2c01970a0f0065c07c4019702df02744031e01ce00c781528031e178a00c781538031e0d9e0a5a8062c01fc018b00750062c2bac018b0a1d0062c2f14018b035d0062c1b2c018b034d0062c0d24018b05db0062c2e84018b0b9f0062c1efc018b013d0062c1adc1699) (ReplayFast.packedGroup 3 0x181845d8060605aa018180a6806060c62018180058060602ba0181831280606002a0181820b806060a8e018180208060603820181822480606039a014a80aec053402bb02f100aec07f402bb012500aec045402bb083500aec279402bb0a5f04ae40366019a00d9801380366016a00d9805780366054e00d9850e8036600e600d9815080366053e00d9814c80366117a00d985e28036606ba00d981b08036615d600d9836580366069a00d981a480366069e00d982d5803660bb600d980718036601a600d980688036601b2015d806280576173a015d81a380576071a015d81b880576070a015d80a6805760206015d81c5805760eba015d8403805760f92015d80dc805761692015d8384805760c62))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd980e980366117a00d9806680366016a00d985e28036606ba00d981b080366015e00d9806c8060606960181824780606068e018182468060605e2018181a180606092a) (ReplayFast.packedGroup 0 0xd9801380366054e00d9850e8036600e600d9815080366053e00d9814c80366052e))))
def a1 : List (Nat × Nat) := [(19,0x1ac02820fe07883901c008002080f803a011), (90,0x1ac02800f1070033810004e02080f803a011), (91,0x1978cba5f909703f81a80ce05d827c09e03e01d00d8060011), (98,0xbf0161060814009e04101800a003a011), (99,0xcb817e060821010007f03c817809e04101f00c005e01d), (101,0x19742c20fe06a033813e050027810407c03601800a003a011), (108,0x35803f81e20e407002000c204101f00c003a011), (113,0xd6065d0e285801fc0f10700338100061027808003a011), (125,0x6b032e87142c00fe07e0380100061027808003a011), (129,0x1974c6c5f90e284b81fc0d406702ec09e03e01b00c005e011), (174,0x1c506082ec1700b7054827c132036), (270,0x35819742200e006082780c004f02080c003a011), (392,0xbf0110060813c092041018007c03a011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df006ac122401ab0513006ac1c0401ab098b006ac2cbc01ab0363006ac0bd401ab06e301ff40336178a00cd81ae8033603f600cd80fe80336004e00cd80b280336065e00cd8198803360bca00cd815380336038600cd850e8033606be00cd84238033612ca00cd84bd80336109200cd847a80336016a00cd81d9803360a3e00cd82628033612c600cd81ad8033606b200cd85dc8033611de00cd824d80336046e00cd81b480336069600cd81a380336068600cd80668035600e600d5832180356054200d581b18035612e604948066c01e4019b0beb0066c1114079900b58197802d612f600b58244802d612ca00b58423802d6066200b582f2802d603f600b580e1802d60cae00b5847c802d606e200b58442802d6069600b584b1802d6001a00b581a3802d6075e00b584f0802d6047600b581a1802d6018600b581e6802d60b1200b5843a802d6004200b5826a802d6075200b5800e802d6084200b58017802d6005600b5807e802d60e4e04168013c2bac004f0a1d0013c2f14004f035d0013c1b2c004f034d0013c0d24004f01fd0013c070c004f00cd0013c0d84004f0027005ac0ecc016b052f005ac147c016b04c5005ac0d6c016b00b5006ac211c01ab083d006ac211401ab0b21006ac032401ab0347006ac1efc01ab061d006ac0d2c01ab0385006ac235401ab0341006ac0bc401ab014f006ac195401ab02e7006ac246c01ab00d5006bc043401af00f3006bc035c01b30907006cc005401b3056f006cc113401b30a3b006cc21d401b3002105424035e05ce00d781a38035e070a00d780a78035e069600d783df8035e019200d781ae8035e124200d7858e8035e12b200d785a78035e125a00d784108035e0e1a0ab8805ac009c016b03b3005ac1314016b035b005ac147c016b052d005ac2f14016b035d005ac0334016b0361005ac2bac016b0a1d005ac1b2c016b034d005ac0d24016b01fd005ac07ec016b02a7005ac02d401af00af006bc2e2401af02eb006bc246c01af00d3006bc037401af00d5006bc034401af00d7006cc01cc01b308bd006cc112c01b30297006cc0a6401b302a1006cc2e7401b300d90071c036c01c708c50071c1c2401c704cf0071c132c01c7082f0071c112401c700110071c005c09cd00db80578036e107200db83128036e09da00db85cd8036e0ade00db813d8197a01b30bc5006cc0d7401b30361006cc031401b30347006cc0d2c01b30aeb006cc287401b306cb006cc0d3401b3038d006cc0bac01b301fd006cc07ec01b300cb006cc0bec01b30163006cc0bfc01b30661006cc1904044100b585e2802d606ba00b581b0802d603fa00b580fd802d6054e00b5850e802d612c200b584bd802d612c600b58581802d6162e00b58477802d6069600b58247802d6064e00b5823b802d602c600b581a3802d605e200b5811c802d6068600b5804b802d617d600b58039802d6117a00b58321802d6089600b580e9802d6054200b58318802d615b600b58246802d6049600b584a9802d6031600b5816a802d6029a00b58388802d6028600b580af802d612e200b583b7802d60d5a00b5837282452012f0bed004bc004c012f07bf02454009e178a002781ae8009e019a002781b08009e15d60027850e8009e0d96002781a68009e0692002780fe8009e004e0097805a8025e012e00d980268036600ce00d9841e80366108a00d9859080366174600d981a3803660f7e00d9848380366069600d981c28036611aa00d9846380366002a00d981a7803660bc200d984618036605e200d980a7803660caa00d981a880366074200d9806c8036e043600db811e8036e04aa00db81298036e070600db830e8036e161600db81a08036e083e00db82618036e147600db8010827aa01b30361006cc0bc401b30347006cc0d2c01b305c3006cc005401b308c7006cc070c01b300e3006cc035401b300db006cc15bc01b30601006cc28ec01b30875006cc008401b303c5006cc28d401b30a29006cc18740681009780668025e004e0097805a8025e178a009781ae8025e06c2009780fd8025e054e009780e18025e15d60097850e8025e00e60097845e8025e03a60097814b8025e05320097814f8025e05420097806c8025e012e018181a580606091e018181a380606091a018181788060606860181824a8060611760181816a80606029a01818318806060016018183888060602ba01818335806060c4a0181800a806060296018184bf80606099e0181838480606095e01818188806060bf6018185e780606160e0181813980606130e018185538060611ca0181853280606067a018182458060604fa0181813d8060601ce058480a5c002c02970bc500a5c0a9c02970a1d00a5c00a40297004100a5c104c0297044900a5c0704029701cd00a54025e01b2009780138025e054e0097850e8025e00e6009781508025e05320097814b8025e019a0097805a8025e178a009781ae8025e06c2009785758025e0d96009780fd8025e069e009782f08025e0bd2009782e18025e1186009781a88025e0742009783738025e0706009783d88025e0796009784438025e0a36009781cf8025e0302009781c28025e068e009781a18025e1176009785cf8025e130e009780058025e0052009780208025e014e009782778025e0822009782ba8025e11360097804b8142a03030a1d00c0c2f140303035d00c0c03340303036100c0c03640303002700c0c0a9c0303007300c0c0a940303034f00c0c0d44030303a100c0c0e0c030303cb00c0c276c0303095300c0c02d4030306e700c0c1ec4030305e900c0c221c0303039f00c0c170c0303051b00c0c1314030302a100c0c0a7c030301d300c0c22f40303018100d3c0874034f010500d3c2b34034f042500d3c0d64034f01f100d3c218408bd018185e28060606ba018181b080606030201a781a18069e092a01a783188069e0286077680c0c2f140303035d00c0c0d840303015100c0c16ac03030aeb00c0c2874030306cb00c0c02dc0303092100c0c01141741) (ReplayFast.packedGroup 3 0xd5806a8035e03a200d782328035e13ea00d783718035e0cae00d782008035e06960bca806ac2f1401ab035d006ac0d8401ab00cd006ac07ec01ab0a1d006ac0cac01ab00dd006ac035401af051f006bc2f8c01af00af059940356143a00d581958035600ea00d5806680356178a00d581ae80356004e00d5819780356066200d582f280356110a00d5806a8035e13c200d782778035e0a2600d78303809a201ab0027006ac2f1401ab035d006ac195c01ab034b006ac0d1c01ab0343006ac123c01ab032f006ac0cc401ab00cd006ac27e401ab08f9006ac287401ab032b006ac037401ab0075006ac0d8401ab01fd006ac0c2c01ab0309006ac179401ab06f5006ac2c4c01ab0325006ac0dc401ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd781838035e0bca00d781538035e143a00d7832b8035e13f200d781a58035e068e00d7806b8036600e600d9814f80366054200d9824680366092a00d981dc8036602860814806bc0d0c01af0bc5006bc0d7401af01fb006bc070c01af0075006bc037401af0b2f058040356004e00d585e28035606ba00d580fe8035615d600d5850e8035606c2) (ReplayFast.packedGroup 1 0xd785758035e178a00d781ae8035e004e00d781988035e065e00d780668035e03f600d780fe8035e01aa00d780ff8035e07b200d780e18035e02ca00d784248035e061a))))
def a2 : List (Nat × Nat) := [(19,0xfe07883901c008002080f803a011), (75,0x6342aa03c41c80c105d807c02200f), (90,0x6b00e283f01ca0e0040017809c03e01e008003a011), (102,0xfe078838010004e02080f803a011), (106,0xfe078838018008002080f803a011), (107,0xd600fe078838010004101f00c003a011), (109,0x6b12e8047822009e030813c08a03e018008003a011), (165,0x44417c0bc05d82c808202d0120074028011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65100d3c2f2409190181850e8060606560181803a80606178a018181ae8060603f6018181af806060af20181845080606068e018181a18060600ee018181b08060603fa0181809f806060fba018183da806060ff6018182468060605f201818245806060ab201818318806060516018185218060608820181804f806060cbe04ec8079c0d1c01e703430079c287401e7032b0079c020401e7007f0079c01ec01e70bc50079c0d7401e703610079c05dc01e7035f0079c0a9c01e701a50079c03cc0303062500c0c0054030305fd00c0c0604034f06b100d3c0d04034f061d00d3c1e54034f079300d3c125c034f048b00d3c06540fc90181850e8060606560181803a80606178a018181ae8060603f6018181af80606068e018181a18060601e60181831280606002a018184508060600f6018182fe8060615d6018180e18060612fe018180d28060606c2018183d9806060102018180bb806060a26018185ed8060617e60181856c8060601c60181824a8060605420181858c80606013a0181804f8060609860181820f80606156e0181846680606092e0181809c8122a01c701a50071c0d1c01c703430071c2f1401c7035d0071c0d8401c707b30071c05dc01c701fd0071c0eec01c700e300c0c04d40303018f00c0c064c0303063100c0c1e8c030302f900c0c05a4135100f380d2803ce068e00f381a1803ce178a00f381ae803ce06c200f383d9803ce143a00f38195803ce00fe00f3803c803ce02ee00f38153803ce038600f380e2803ce15ee00f380798060615e20181857680606115e01818086806060776018180f580606032a0181824b8060612060181836d815d2021b03430086c18c4021b02a30086c01f4021b00770086c2bac021b04950086c253c021b09c30086c2eec021b0a530086c13fc021b02af0258403f6068600fd85e9803f6077600fd824b803f603d600fd8481803f60db605748079c0d1c01e703430079c2f1401e7035d0079c0d8401e70af70079c18c401e701a50079c05dc01e701fd0079c060c01e703bd0079c1ecc01e70a1d0079c0cac01e700750079c0d7c01e701fb0079c2bac01e705130079c15e401e704fd0079c2f6c01e708a10079c2b6401e700e30079c125401e709c30079c2c6401e704190079c027c01e7000b0079c290c01e704970079c04e4091500e3850e8038e065600e3803a8038e178a00e381ae8038e03f600e381af8038e0af200e384508038e068e00e381b08038e03fa00e385af8038e17a600e382458038e092e00e385228038e013e073a806bc2f1401af035d006bc0d8401af07b3006bc2bac01af0a1d006bc1b2c01af00e3006bc0d1c01af00d701c24038e069e00e381a88038e178a00e381ae8038e143a00e381958038e00ea00e381af8038e15fe00e382ed8038e0b5600e3803f8038e00f200e380138038e06c200e380bb8038e03c600e381a18038e106600e380468038e034a00e3806c8038e0c6200e385ac82c3a01b30343006cc01fc01b30bc5006cc0d7401b301fd006cc0a9c01b30a1d006cc0a8c01b30a99006cc1ac401b30341006cc187401b3028d006cc0a3c01b30795006cc15fc01b30497006cc2f4c092900d781a78035e06a200d785e28035e06ba00d7850e8035e065600d7803a8035e06be00d7857f8035e0bb600d782f08035e00fe00d781b08035e004e00d785758035e0d9600d781a68035e069200d781a28035e019a00d780468035e098a00d782668035e106600d782648035e0d6200d781a08035e011e00d780078035e002200d7800b8035e072600d781c58035e01aa00d7800a8035e0ff60618806ac2bac01ab0a1d006ac2f1401ab035d006ac1b2c01ab034d006ac0d2401ab0139006ac04ec01ab0389006ac1a2401ab0387006ac196c01ab082f022a4023e178a008f81ae8023e06be008f82f38023e069e008f81b08023e15d6008f850e8023e0d96008f81a68023e0692008f85ab8023e0c0e008f83848023e070e008f81b88023e0f6a03888046c188c011b0bc50046c0d74011b05db0046c2874011b032b0046c042c011b00f10046c01d4011b03610046c0d7c011b02a70046c0d6c011b03590046c0d8c011b02a50046c0234011f00a30047c0284011f05cd0047c108c011f072f048940236054a008d85e28023606ba008d81af802360bce008d80fd80236054e008d850e802360cf2008d8303802360a16008d80468023e011e05d48066c0d3c019b03510066c2f14019b035d0066c01d4019b035f0066c2bfc019b05db0066c16ac019b007f0066c01e4019b03610066c05dc019b01e30066c0694019b0ad90066c033401ab0b59058740336178a00cd81ae8033600ea00cd81af8033615fe00cd82f3803360bb600cd82d58033600fe00cd803c8033606c200cd857580336143a00cd836580336069a00cd81a480336068a00cd80fe80336054e00cd806680356161a00d5800b80356071600d585af80356027200d581c380356071200d58005803560e3e0b1e8066c0204019b007f0066c2f14019b035d0066c0d84019b035f0066c2bac019b0a1d0066c1b2c019b034d0066c0d24019b01fd0066c0a9c019b06310066c0a8c019b0a990066c1ac4019b03410066c1874019b028d0066c0a3c019b07950066c2a6c019b057f0066c0e2c019b0b5f0066c04e4090d002780f78009e178a002781ae8009e03fa002780fd8009e0386002785758009e143a002780138033603ca00cd819880336065e00cd80b280336019a00d5806a8035e03fe00d784248035e07b200d7806b8036603a200d9841e803660bde00d982e880366068e00d980d58036603da00d981a5803660cae00d9859c803660c7e00d980868280201af01c3006bc2f1401af035d006bc07ec01af01fd006bc009c01af0165006bc0cc401af00d5006bc212401af00cd006bc079401af0a1d006bc035c01b303b3006cc147c01b304c5006cc02bc01b3035b006cc2e2401b30b33006cc246401b300c9006cc254c01b302eb006cc0ca401b3010d006cc07c40849) (ReplayFast.packedGroup 3 0x18182bc806061142018181a580606068e018181a180606091e018181b0806060f6601818575806060d66018180c0806ae092a01ab8150806ae163201ab804f806ae034e01ab8318806ae138601ab8521806ae083201ab8328806ae001601ab826f8125a034f06b300d3c049c034f074700d3c29dc0f11018181a580606068e018181a180606111e0181830e8060606820181850e8060606560181803a80606178a018181ae8060603f6018181af806060af20181845080606091e018181b080606030201a7824b8069e0e1201a7804f8069e034e01ab8093806ae0c6201ab8521806ae091601ab809d81fea034f0bc500d3c123c034f034b00d3c0d74034f036100d3c0d7c034f07f500d3c1d1c034f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21b83848086e095e021b804e8086e0986021b820f8086e004208b280d5c1ed403570559017c40606143a018181958060600ea018185e28060606ba018180fd8060606be) (ReplayFast.packedGroup 0 0x21b85e28086e06ba021b80fd8086e06be021b850e8086e0af2021b81b08086e0016))))
def a3 : List (Nat × Nat) := [(19,0x7f03c41c008002080f803a011), (70,0x3b59ac0cba0fe07e030010004101f00c003a011), (71,0xd6065d2e884401e20e406002ec08203e018007402200e), (102,0x1ac0cba5f90a083f41e20e4070830017604101f00c003a011), (106,0x2e884b02540f105882bc082030017007402200a), (107,0x35819741fc0f1072030010004101f00c003a011), (108,0x65d2fc155428210007883b81a80d0060021008203e0180074032011), (113,0x6342aa03f41e20e407083501800b1054821010004101f00c003a011), (121,0xd6063407e83c41c80e106002ec10004101f00c003a011), (126,0xbf012c08e04001e20ee06a034018a0a904200f006002000e8044014006), (134,0xbf014106002a013809802080f806001e008802800c004), (192,0x1970aa80f107203841a80c004f821010004101f00c003a011), (211,0x18d02820e106a033c1760a804f826410806e02780f8070030), (213,0x1e20e406a033c18a0bb05682a4132084), (269,0x155023c110060010407c030016807c03a011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d006bc0d8401af0177006bc07f401af0b5f006bc287401af032b006bc01d401af01fb006bc0d7c01af0579006bc228401af0081006bc01fc01af0aeb006bc1b2c01af034d006bc0d2401af00d700dfc0e2c037f038900dfc039c037f057500dfc0a4c12bd013781d9804de098a013781ad804de143a01378195804de0216013781af804de03f601378311804de06b2013781b1804de143201378154804de0d3a0137815c804de057606a4806bc2f1401af035d006bc0d8401af0177006bc0d7c01af0aeb006bc287401af06cb006bc0d3401af01fd006bc069401af0af7006bc2d7c01af0631006bc0e2c01af00e7052240286143a00a181958028600ea00a185e28028606ba00a181af8028603fa00a180fd80286038600a185758028601ae00a1819880286065e00a1818480286061a00a1832b8028613f200a181a580286091e00a181a380286068600a1807980286014201378312804de12fe0137800a804de1772013780df804de0cfe04948050c2f140143035d0050c035c014303310050c0cbc01430a1d0050c07ec0143035f0050c0cac014300750050c03cc014309330050c195c0143034b0050c0d1c014303430050c29e40143098b0050c123c014309f90050c07f40143030d0050c0c24014301670050c05940143010b0050c0d84014300270050c0394014301370050c188c014303590050c0d8c014301bf0050c028c014300a10110c1964044304250110c244c084501bf850e806fe082e01bf8384806fe036e01bf824b806fe05e601bf809f80f5a026f01c5009bc0d1c026f0343009bc2f14026f035d009bc07f4026f030b009bc0c24026f01fb009bc059c026f0165009bc2874026f032b009bc01e4026f0361009bc05dc026f035f009bc0a9c026f01c3009bc0694026f02f5009bc0ffc026f0af7009bc21dc026f0b5f009bc077c026f01ed009bc122c026f0911009bc005c148100f38289803ce0af200f38244803ce0c0e0370806bc287401af032b006bc03c401af0083006bc020401af007f006bc01f401af007b006bc01d401af0027006bc2f1401af035d006bc0d8401af0177006bc0d7c01af01fd006bc0a9c01af01c3006bc2bac01af07b3006bc035c01e7034b0079c123c01e703470079c0d0c01e700f3009bc188c026f0221009bc06fc026f0625009bc25fc026f0015009bc17f4026f06b1009bc0d04026f061d009bc0a34026f028f009bc1e54026f0793009bc125c026f048b009bc0bcc026f01370116c04e4045b040f0116c1ae4045b0a230116c1abc045b029f0116c2884045b03f30116c1dcc045b022d011bc06ac046f0495011bc2144046f04ff011bc2b9c046f0587011bc06cc046f0acb011bc07a4046f017d01f6408b603fa022d80fd808b602c6022d85f9808b61006022d8313808b60ac2024080dfc035c037f034b00dfc0d1c037f034300dfc009c037f0bc500dfc123c037f00f300dfc188c037f022100dfc22bc037f0aed00dfc2bc4037f0a1d00dfc0cac037f00ff00dfc0204037f035d00dfc0d84037f035f00dfc07f4037f01c300dfc0714037f018300dfc08b4037f01bf011bc1254046f010d011bc049c046f00e5011bc11dc046f03cf011bc0b2c046f05b1011bc24cc046f048d011bc1bec046f048b011bc044c14ed00e580e180396069600e581a380396038a00e581a180396115e00e585788039615da00e5808680396024e00e5824a80396054200e585e280396091e00e5803a8039606ba00e581b08039606be00e5815380396143a00e580d3803960fea00e58051803960ca200e583038039601ca0b2280dfc009c037f0a1d00dfc0cac037f00ff00dfc035c037f034b00dfc0d1c037f034300dfc2f14037f048f00dfc03cc037f062300dfc0884037f035d00dfc0d84037f018300dfc08b4037f010b00dfc03c4037f007500dfc0d7c037f02a700dfc06fc046f04a7011bc11dc046f03cf011bc16bc046f0833011bc24cc046f0363011bc0d64046f02a5011bc0b14046f0237011cc028c047300a1011cc1734047304f9011cc1514047305cb011cc03ac047307cb0487408de178a023781ae808de179e023781a3808de143a02378303808de0e12023785ed808de092e023782b0808de0fba048c80dfc2f14037f035d00dfc0d84037f035f00dfc06fc046f0017011bc122c046f013b03fd406fe038a01bf81a3806fe068601bf8457806fe15da01bf8578806fe0c4601bf850e806fe065601bf803f806fe00ea01bf803c806fe178a01bf81ae806fe06c201bf81af806fe03f601bf8153806fe0c0e01bf80df808de0c6202378151808de051602378269808de0a1202378419808de06b6023781b1808de06b20237811b808e6092e02398005808e61206023983ca808e60722091c811bc0d1c046f0343011bc042c046f00f1011bc04fc046f07dd011bc0b4c046f07fb011bc1234046f03c7011bc122c046f0765011bc1b3c046f00ed011bc19dc046f07a3011bc12d4046f0673011bc03d4046f01e703e5406fe039601bf85e2806fe06ba01bf81b0806fe06be01bf80fe806fe054e01bf850e806fe037e023780d5808de092e02378005808de1206023783ca808de0cba02378257808de071e04308116c2f14045b035d0116c07f4045b01fb0116c070c045b06c50116c2824045b03630116c0d64045b01270116c0b14045b0a1f0116c18c4045b072305f9408860696022181a3808860686022185e280886091e0221850e808860656022180408088600f60221803a8088600f2022181ae8088606c2022181af8088603fa022180fd808860a0a02218289808860af202218450808860c0e022185ed8088617e6022180c0808860c4a0221810d80886092e02218110808b6092a022d858c808b6013a022d804f808b60986022d820f808b60042022d8466808b6150e022d8245808b602720a228110c0d1c044303430110c189404430bc50110c0d74044301fd0110c070c04430a1d0110c1f74044301ab0110c1234044307790110c18c40443077d0110c22b40a21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b300dfc1314037f035b00dfc042c037f007700dfc01e4037f02a700dfc2c94037f03fd00dfc0274037f009f00dfc1094037f042300dfc07c4037f01f500dfc10ec037f06c700dfc0d8c037f0a5100dfc16ec037f038d00dfc1bdc037f05bd019e4035e004e00d785e28035e06ba00d781b08035e15ee00d780d28035e143a00d781958035e00ea00d780fd8035e06be00d782bc8035e014200d781d98035e098a00d781ad8035e0a6200d7803f8035e00f200d780bb8035e03fa00d781538035e15d600d781dd8035e17a600d7809a8035e03d600d783498035e06c600d781528035e01ae01bf81a1806fe092e01bf8318806fe001601bf8394806fe07de01bf851f8144201af01a5006bc2f1401af) (ReplayFast.packedGroup 2 0xdfc009c037f0bc500dfc0d74037f036100dfc2bdc037f063100dfc0a2c037f0aeb00dfc2874037f06cb00dfc0d34037f034900dfc0cac037f007500dfc0d7c037f051300dfc07ec037f057900dfc181c037f0bbd00dfc0eac037f00d700dfc24ec037f08a100dfc0284037f))))
def a4 : List (Nat × Nat) := [(80,0xd600fe078830010004101f00c003a011), (107,0x55407f03f41e20ee06a03001620a904f821010004101f00c003a011), (114,0xcb85550a083841a80c0054027c10804101f00c003a011), (121,0x1ac0aa8110066032009e045018008003a011), (155,0x35887141fc0fc072035018008002080f8060011), (223,0xcba5f92e815501fc0fd07883b81800b1056027c10004101f00c003a011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181820d806060b72018182bb80606073e0181804e806060552018181578060608460181821d812ea01c70a1d0071c0cac01c700750071c2f1401c7035d0071c0d7c01c706070071c0d8401c707b30071c020401c7007f0071c2bac01c706cb0071c0d3401c703490071c07f401c703bb0071c2d7c01c70bd30071c07ac01c7018f0071c064c01c705550071c0e2401c707a30071c039c01c706dd0071c152401c7003d0071c00ec01c7000b0071c15d401c701e70071c2bbc0a7d009b80508026e0766009b82628026e06b6009b82978026e143a009b81958026e0102009b803d8026e00ea009b85e28026e06ba009b81b08026e06be009b80138026e03de009b80fe8026e03f6009b80e18026e0a26009b82bc8026e1142009b83038026e013600e381a38038e068600e3830e8038e068200e38071806060c4a0181810d80606019e018182268060609860181824b8060610ea01818010806060752018184598060613d60181800e8060604fe018185cd806060976018183a88060603b60181824580606026e0181809c80606034a018185e88288a01c7009b0071c0d1c01c70a1d0071c0cac01c700750071c2f1401c7035d0071c0d7c01c701fb0071c15e401c706070071c144c01c703610071c1ecc01c700a10071c0ecc01c704c50071c0d6c01c7007f0071c01f401c700790071c009c01c701770071c2bac01c701830071c038c0303011900c0c04dc0303018100dfc0694037f0af700dfc2924037f01bf0110c0eec044303f10110c1254044309c30110c07a4044304190110c0fe404430a27032f406fe054601bf8153806fe143a01bf80f5806fe032a01bf824b806fe001601bf81f7806fe0e5201bf851f81442023303b3008cc13140233010b008cc0d8402330177008cc0d7c023301fd008cc07ec023301db008cc0ef40233087f008cc0694023306e3008cc0d6402330363008cc2b3c023302b9008cc0aec0d4900e3804d8038e068e00e381a18038e143a00e381958038e00ea00e385e28038e06ba00e381af8038e03f600e382bc8038e0c0e00e384508038e0a2600e380508038e076600e382628038e06b600e382988038e010200e3803e8038e06c200e380138038e03de00e385758038e177a00e381d58038e026e00e380d28038e15ee00e385e88038e0c6200e380718046605460119824a8046613860119858c80466128a0119839480466013e0119832980466092e0119809c8122a01370a1d004dc0cac01370075004dc2f140137035d004dc0d7c013701fb004dc15e401370607004dc228401370513004dc0d84013707b3004dc0284013703b3004dc13140137035b004dc01f40137007b004dc009c01370177004dc2bac013706cb004dc0d2c01370385004dc2ef4013703ab004dc04dc013701a5004dc2b640137009b008cc0464037f034300dfc1894037f0a7d00dfc086c037f044d00dfc130c037f049700dfc0084037f013f00dfc1184037f03a900dfc22cc037f049500dfc07a4037f027f01fc40466178a011981ae8046606c2011983d98046601420119850e8046606560119803a8046606be011982898046603f6011982bc804660c0e011981a580466177a0119809b8046615d60119836580466070a011980138046602ee011981d58046615b20119804d80466034a011983dc804661142011981d980466098a011981ad804660c1601198296804660216011980408046600f6011981a6804660692011980fe80466054e011980e18046601ae011980df80466070e0119858c80466013a0119804f80466084a011982118046603e2011980fa804660aa2011983638046605f2011985288046610ce011981c68046607c20119808f80466080a011983d680466023206a680dfc2874037f032b00dfc01d4037f0bc500dfc0d74037f01fb00dfc0d7c037f057900dfc2284037f008100dfc01fc037f036100dfc2bac037f06cb00dfc0d34037f034900dfc07f4037f03bb00dfc2d7c037f0bd300dfc07ac037f038b00dfc0e24037f00e700dfc1b74037f054900dfc00f4037f003b00dfc2294037f000b00dfc15d4037f0aef029f4035e076600d782628035e06b600d782988035e0a5e00d782968035e15d600d7850e8035e178a00d781ae8035e0d9600d781a68035e03fa00d780fd8035e038600d7830e8035e0c4a00d781a08035e14fa00d782268035e098600d7851b8035e0a9600d7843a8035e004200d780de8035e0c6200d780438035e150a00d781cf8035e071a00d782128035e119a00d7816a8035e05c600d780f88035e071600d780a98051201370bc5004dc0d7401370a1d004dc0cac01370075004dc0d7c01370513004dc07ec01370579004dc181c0137034b004dc0eac01370bbd004dc0284013703b3004dc13140137035b004dc042c01370077004dc01e401370361004dc009c01370aeb004dc1b2c0137034d004dc0d24013702a7004dc070c01370af7004dc035c0137093b004dc026c037f034300dfc1254037f09c300dfc253c037f063100dfc2c64037f05b900dfc0abc037f028b00dfc0274037f009f00dfc0aa4037f042300dfc10ec0975009b85e28026e06ba009b850e8026e0656009b803a8026e06be009b82898026e03f6009b82bc8026e0c0e009b81a58026e177a009b81d58026e01ae009b85758026e0d96009b81c28026e05ea009b84508026e0142009b81d98026e098a009b81ad8026e0216009b81b08026e004e009b81a68026e0692009b81538026e037e009b81c38026e1632009b804e8026e01360221804f808860846022180fa808860d8e0221852880886071a0221816a8088602aa022180a480886122a0221841680886039a022181b580886038202218003811a2037f002700dfc2f14037f035d00dfc0d84037f0af700dfc0714037f0a1d00dfc0cac037f007500dfc07ec037f035f00dfc15e4037f00a100dfc0ecc037f04c500dfc0d6c037f060b00dfc14b4037f0aeb00dfc1b2c037f034d00dfc070c037f01bf0110c04e40443038b0110c039c1481) (ReplayFast.packedGroup 3 0xe3823b8038e079e00e384108038e125600e381cf8038e094200e3834e8038e0d5600e381b18038e071a00e3843082b5201ab01a5006ac2f1401ab0aeb006ac287401ab035d006ac1b2c01ab0839006ac0d0c01ab0347006ac0e1401ab032b006ac01d401ab035f006ac2ecc01ab052f006ac14b401ab007f006ac0d8401ab0177006ac0d3401ab0ad9006ac038c01ab000f006ac004401ab0017006ac0e4c01ab00d501c54038e051600e381518038e107200e383058038e0a6200e382968038e076600e3850e8038e065600e380858038e00fa00e3803a8038e00f200e385e28038e06ba00e381b08038e06be00e380fd8038e054e00e383038038e09a600e38071806060cce0181800180606128a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe381ae8038e0d9600e380508038e013600e3841c8038e068600e381a38038e070a00e381a58038e06c200e383d98038e076600e382628038e06b600e382988038e065600e380858038e004e00e380bb8038e06be00e381a68038e069200e381a28038e03fa00e380fd8038e030600e3808c8038e026e00e380d28038e15ee00e385a18038e01aa) (ReplayFast.packedGroup 0 0x38e178a00e385758038e143a))))
def a5 : List (Nat × Nat) := [(77,0x15501fc0f1072030010004101f00c003a011), (106,0x6b12aa83f41e20e4070835018008404001fc08203e0180074032011), (107,0xd6265d2fc9740aa817e09704781fc0e406a02ec13c080027810407c03000e804401c004), (113,0x3f81e20e4060027c10004101f00c003a011), (140,0x6b10e285041e20e106f035418008003f810407c011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3824a8038e11fe0496804dc1ecc01370bc5004dc0d74013701fb004dc07f4013701ff004dc25ec01370177004dc0d4c013701ad004dc2bac01370a1d004dc1b2c0137034d004dc0d24013702a7004dc070c01370347004dc0d2c013705ab004dc176c01370b4b004dc20740137050b004dc0da4013707b9004dc1fbc01370245004dc0e2c0137000d004dc1f6c0137093b004dc06e401370073004dc23f401370093004dc025401370873004dc13ac0711006f8013801be178a006f81ae801be03fa006f80fd801be054e006f850e801be06be006f81b0801be0136006f857c801be0c46006f8071801be0766006f8262801be06b6006f81ac801be06c6006f8152801be00de019180788064601fe019180858064602220191807580646017a0191807b8064601ea0191840b812ea017b03b3005ec1314017b0359005ec111c017b0ae5005ec02f40975018180258060603a20181857580606143a018181ae806060d96018181a6806060692018180fe80606068e018181c580606071a018181c2806060d72018180a9806060caa012f817082cea022304790088c19cc0223087f05674038e013600e380138038e178a00e381ae8038e06c200e380bb8038e03fa00e385758038e01c60111818480446060e0111832b80446069609f68071c2f1401c7035d0071c0d8401c700270071c026c01c70af90071c188c01c7004f0071c013401c7004b0071c074401c702a70071c2bac01c70a1d0071c075c01c7034f0071c176c01c705e90071c1d2401c703510071c0d5c01c700e30088c0444025f03430097c1b64025f07630097c20cc025f0b7f0097c0d64025f03630097c18c4025f02a50097c0a2c025f006f0097c01e4025f00770097c1bb4025f09bf02854044601360111802580446178a011181ae8044606c20111802680446009e011180eb804460f66011180138044615f2011180e88044606be0111857580446143a0111836580446069a011181a480446054e011180e180446068e011181c5804460142011181c2804460d5e011183e880446066e011180a9804460392011181c680446053e01118088804be00de012f803d804be0106012f826e804be0d62012f81a0804be0302012f8286804be0712012f81c3804be0322012f809781e8a0303061d00c0c189403030a2900c0c21d4089900e385e28038e06ba00e3804d8038e009600e381b08038e009a00e380278038e03ae00e383a48038e06ae00e382f48038e0bb600e382f08038e03a200e381af8038e004e00e381538038e038600e385758038e143a00e3807180606030201bf81a1806fe0db201bf83b1806fe0c4a01bf85bf806fe14fa01bf8318806fe054601bf854b801ba0303009b00c0c012c03030bc500c0c0d740303036100c0c01340303004f00c0c075c030307b300c0c009c03030af900c0c07440303035f00c0c2bac03030a1d00c0c1b2c0303034d00c0c0d24030302a700c0c0d1c0303038b00c0c0e14030306af00c0c1f440303033700c0c054c030301c900c0c0e340303029f00c0c01bc0303007b00c0c04440303013100c0c18940303050d00c0c0e240303038700c0c06440303012f03d1404c6019e01318226804c600420a868088c0a9c02230a1d0088c0a7c0223006f0088c03fc022300f10088c020c022300790088c1e7c0223034f0088c0d4402230bc50088c0d740223035b0088c0cfc02230b3f0088c1314022302c50088c1cdc022307710088c02f4022304350088c23c40223043b0088c138c0223029503994038e178a00e381ae8038e009600e381b08038e009a00e380278038e03ae00e382ed8038e0bc200e382d58038e03a200e385758038e143a00e383658038e069a00e380fe8038e054e00e383598038e014200e381a18038e0db200e383b18038e16fe00e383188038e051600e381518038e00de00e3803b8038e01c6011181c2804460daa011185938044616560111824680446031a0111822080446067a011183c181bba01c702d30071c1acc01c707b30071c146401c707dd0071c1ed401c703c70071c127c01c702f90071c1e8c01c704410071c063401c7033d0071c044401c707830071c04c4087100a181a680286068e00a181c5802860ff60384804dc009c01370bc5004dc0d7401370361004dc05dc0137035f004dc2bac01370a1d004dc1b2c0137034d004dc07f4013701fb004dc0cac01370075004dc02040137010b004dc0284013703b3004dc14c4013704c5004dc0d6c0137009b0071c079401c703310071c0cbc01c701650071c0c2401c703070071c27d401c709190071c0cb401c700d50071c20e401c703430071c0d1c01c7038b0071c0d2c01c700170071c1d7c01c704a10071c109401c705b7021140356178a00d581ae8035603f600d5850e803560a2600d582bc80356114200d583038035604ca00d5824d8035604b600d581b4803560dba00d583298035612be00d581a580356039a00d581a38149a013700a1004dc0ecc013704c5004dc0d6c01370531004dc14bc0137052d004dc28740137032b004dc042c0137007b004dc2f140137035d004dc0d7c01370027004dc2bac013706cb004dc0d3401370349004dc0d140137009b006ac20e401ab06b1006ac0d0c01ab0341006ac0d1c01ab034b006ac038c01ab0619006ac005401ab00cf006ac113401ab04c3006ac008c01ab01bd006ac060401ab0137006ac0354037f082100dfc2a0c037f039f00dfc0ac4084900d580d280356178a00d581ae8035606c200d583dc803560a6200d581d98035602ee00d581af8035615d600d5850e803560d9600d581a680356069200d581a28035603fa00d580fd8035601aa01bf85a1806fe132201bf817c806fe02fa01bf8202806fe0f5a01bf8353806fe094601bf80f8806fe010e01bf81cf819d203030bc500c0c0d740303035f00c0c033c0303053100c0c0ecc03030a1d00c0c0cac0303007b00c0c07f4030301fb00c0c076c0303016300c0c05840303064500c0c2204030302b100c0c0e7c0ce9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x43850e8010e00860191803980646117a01918150806460c620191824a8064602560191837e81fba00870bc50021c0d74008701fb0021c07f4008701ff0021c2594008703430021c189400870bf50021c122c008700130021c05dc008701ad0021c2874008700750021c01ec0087007d0021c01fc008700810021c2284008705fd0021c1a0c00870bf90021c1874008701e10021c0d04008703bd0021c1ac4008707ef0021c0914008704950021c125c008702a10021c0a44008705810021c196c0087003b0021c010c0b0500e381a18038e178a00e381ae8038e03f600e380fe8038e03fe00e384bd8038e035a00e3850e8038e0b5600e382ed8038e103a00e382858038e0fde00e381228038e0c62) (ReplayFast.packedGroup 2 0x4dc2f140137035d004dc01bc013701fb004dc07f4013701ff004dc259401370027004dc2bac0137009b00dfc038c037f034b00dfc123c037f004300dfc0b1c037f02c900dfc11dc037f03cf00dfc24b4032307b904bc4010e0686004385e28010e06ba004380378010e03f6004380fe8010e03fe004384b28010e004e004380d68010e054e))))
def a6 : List (Nat × Nat) := [(33,0xc685f807f03c41c80cf05d821010004101f00c003a011), (55,0x7f03c418008002080f803a011), (77,0x1ac01fc0f1072033c10004101f00c003a011), (80,0x65e2fc839019e0b004f821007402e), (94,0xd6217c07e03e010007a02b011407801d), (106,0x1d58e0655409704401e20ec066032015c07f037019009e04101f00c003a011), (113,0x3581974bf00f1072038419e0c102080c003a011), (136,0x35885f82f008003f81f40f2076027811407c038), (151,0x33c18a0be05b82c015e0a9), (152,0x155023c07f02780f806e02000f8074022004), (192,0x2fc83b819e04101d00d8062011), (200,0x1e20e4070835019e0cc064030413c090045021809c041)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23b8039808ee117a023b80e9808ee053e023b8150808ee0c62023b8246808ee092a023b8095808ee029a023b80a18057a003702f1000dc0d0c003701ad000dc2f140037035d000dc070c00370aeb000dc287400370075000dc08ec00370015000dc006c049700170125c1894049702370125c122c049709ef0125c2dcc049709c3049c408ee00ea023b85e2808ee06ba023b850e808ee0c0e023b811d8092e179e024b85ed8092e046e024b833f8125204770075011dc287404770bc5011dc0d74047701fb011dc228404770607011dc01fc04770077011dc0d0c047701ad011dc07f4047702a7011dc08ec049704950125c0a840497053d0125c2fcc049705090125c05e4049702410125c18940497024b0126c122c049b07bf0126c2354049b09ad0126c125c049b01eb0126c002c0b41024b85e28092e06ba024b80fe8092e03f6024b850e8092e039e024b85fc8092e14b2024b845b8092e010e0a8e80bcc05e40497017b017c4090602520241840d80906035a024185e28090606ba024180fe809060386024181f58090603ba0241811e8090608e2024185bc80be2047b0343011ec2bac047b09c30531408ee00ea023b850e808ee178a023b81ae808ee03f6023b8450808ee0102023b803f808ee00f2023b81a1808ee035a023b80fe808ee054e023b80e5808ee046e023b8308808ee1176023b80ec808ee0016023b8481808ee0f2a023b8574808ee0fe2023b830e808ee11ae023b80f6808ee0682023b8245808ee0866023b83c2808ee0d62023b8577808ee007603a88049c2f14012702210049c123c012702f10049c0d2c012703430049c06b40127035d0049c07f4012701fb0049c0a9c01270a1d0049c25940127097b0049c24040127037f0049c1894012704890049c05840127017b0049c08e401270093011dc01cc047708bd011dc074c0477029f011dc18c40477048d011dc11c40477014d052f4024e178a009381ae8024e12f6009381bf8024e0912009380bd8024e064e009384748024e0126017c811cc06e404730013011cc122c047307bf011cc04f40473014f03ec405f600ea017d8006805f6178a017d81ae805f603f6017d8575805f6143a017d8473805f60832017d80dd805f60366017d84e1805f605d2017d8095805f602fa03e28049c01d401270bc50049c0d740127097b0049c0dfc012704890049c05ec012703270049c23a40127000d0049c07ec012701fd0049c0584012703430049c2594012706250049c2404012701ad0049c2874012701cb0049c050c012708d70049c0634012708bb0049c11ec012703a70049c004c012701eb0049c1c24012700930275408860686022181a980886035a022185e28088606ba022180fe80886054e0221850e80886069e022182d5808860bb6022182f4808860b86022181a88088606fe022182f380886044202398039808e6117a02398152808e6054202398318808e6092a023985c3808e60256023980a1808e603c20239840d808e6142602398312808e605f2023981b4808e6002a023980bc808e60fc602398188808e60fe2023981b1808e6014e023980f68227204430bc50110c0d740443034f0110c0dfc044305e70110c176c044305ab0110c0d0c04430aeb0110c2874044306cb0110c01d404430221011cc0e1404730239011dc1254047709b5011dc005404770017011dc18940477048b011dc206c04770129011dc1efc0477013d0426408e6035a023985e2808e606ba023980fe808e603960239846b808e6117602398245808e6002e07088110c2f140443035d0110c0d3c0443037f0110c01d404430aff0110c01e4044305e70110c0d0c04430a1d0110c08dc044304950110c0884047309b5011cc00540c49023781a1808de039602378308808de117602378312808de002a070880dfc026c037f006f00dfc009c037f0aeb00dfc2874037f0bc500dfc0d74037f06cb00dfc0d34037f034900dfc0a9c037f034700dfc0d2c037f038500dfc0d3c037f05ab00dfc176c037f02f100dfc0dfc037f022d00dfc06fc046f0073011bc22f4046f01d3011bc0a5c046f0299011bc0a7c046f02a1011bc0e34046f014d011bc0b54046f0a5f011bc2e1c046f0631011bc2d24046f014b0462406fe15d601bf850e806fe178a01bf81ae806fe0d9601bf81a6806fe068e01bf81c2806fe069601bf82ed806fe069e01bf81bf806fe045a01bf803a806fe169201be8116c06e4045b00170116c0e2c045b07bf0116c04f4045b014f03ec406fe178a01bf81ae806fe068e01bf81a5806fe069e01bf81bf806fe00ea01bf857f806fe00f201bf82f3806fe15d601bf850e806fe0d9601bf81c2806fe035a01bf81a6806fe069201bf80e1806fe037e022d8110808b612fe022d8312808b60a16022d81b8808b6002a022d832e808b60cfe022d8235808b602f2022d8243808b6036e07c08110c0d3c044303510110c20cc0443037f0110c176c044305ab0110c06b40443081b0110c04a404430b690110c2e1c044309e90110c0d64044306310110c06e4044308cb0110c134c044306ed0333406fe178a01bf81ae806fe068e01bf81a5806fe069e01bf81bf806fe00ea01bf857f806fe06a201bf8419806fe06b601bf853c806fe15da01bf8054806fe010201bf803d806fe0bce01bf82e1806fe0bb601bf82f0806fe0b5601bf8575806fe143a01bf8365806fe070a01bf80d6806fe069a01bf80fe806fe038601bf8308806fe11ae01bf84bf806fe0c4a01bf81c5806fe0a1601bf8463806fe002a01bf8226806fe105601bf81d28108201370027004dc01bc013701ad004dc2f140137035d004dc07f4013701fb004dc0a9c01370a1d004dc05dc013701ff004dc25ec0137009b00dfc0cc4037f032f00dfc0594037f016700dfc0c24037f065700dfc1194037f087700dfc2534037f048900dfc1b4c037f034b00dfc0504037f014300dfc0564037f01ed00dfc0dc4037f048b00dfc0d1c037f049700dfc1254037f0ae300dfc23fc037f034300dfc004c11f5) (ReplayFast.packedGroup 3 0x1b800d8092e0cae024b83b08092e0696024b82478092e068e024b81788092e0686024b811d8092e00ea024b80398092e117a024b80e98092e053e024b81508092e0c62024b82468092e092a024b80958092e029a024b80a18057a04770bc5011dc0d74047701fb011dc07f404770165011dc059c04770657011dc123c0477034b011dc0d1c04770343011dc06fc04770331011dc0cbc047709f9011dc287404770237011dc03cc04770093024a406fe037201bf800a806fe0c4a01bf840d806fe025209e88049c181c0127053d05dc4006e0136001b80138006e00de001b80d68006e178a001b81538006e143a001b80df8006e0686001b81108006e0696001b82478006e05e2001b80498006e0036))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b80a18026e0efe009b84b98026e0776009b83e18026e07ce009b81b18026e03d6009b85ef8026e03d2009b81528026e06b2009b849b81a920037006f000dc009c00370bc5000dc0d7400370aeb000dc006c0137083d004dc2d4c01370347004dc176c0695001b80138006e00de001b80d68006e178a001b81ae8006e054e001b850e8006e0136) (ReplayFast.packedGroup 0 0x9b80788026e0f66009b81d98026e098a009b80fe8026e03f6))))
def a7 : List (Nat × Nat) := [(13,0x35803f81e208002080f803a011), (73,0x155438a110072813c060029010007402200e), (77,0x6b10e285042000f1072034019e0c10548200082030), (188,0x3c41c80e106a034418a084), (190,0x2fc05041c20c906082a009a041018007402200e), (223,0x5d007083501820bb042013c02200f), (272,0xd6065d2fc03c41c80e1067030410004101f00c003a011), (278,0xc6c5f907883901820bb042013c02200f), (283,0x2fc04401e20e106082ec152050027810403a011), (284,0x63407883901820bb042007c02200f), (285,0x1ac02200f1072838418204f02080c003a011), (286,0x17e02300a804e02600b0041), (288,0x5f808c03c41c80e106a03401820a804f821008201d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27383bd809ce05d603628137c009c04df006f0137c006c04df03b30137c131404df035b0137c094c04df00950137c02a404df00750137c0d1c04df034b0137c14c404df0bc50137c0d7404df01fd0137c07ec04df0a1d0137c181c04df026f0139c11dc04e703cf0139c208404e703ab0139c24ac04e7039f0139c02b404e7087f02da409be00ea026f850e809be178a026f81ae809be03f6026f8450809be004e026f8037809be0036026f81d9809be098a026f81ad809be04a6026f804a809be0216026f8078809be0102026f803f809be00f6026f8575809be0d96026f81a3809be070a026f81a5809be035a026f81a6809be0692026f80fe809be054e026f8139809be04f6026f80bc809be04fa026f813780a3e070e028f814680a3e0716028f809e80a3e1086028f84d680a3e0712028f80f580a3e001605a08146c0d1c051b034b0146c1bec0205027d81ae809f603fa027d80bc809f6068e027d81c2809f60696027d81d9809f6098a027d81ad809f6035a027d81a6809f61036027d8094809f6016e027d84cf809f607d6027d844c809f60716027d80ee809f606c6027d8415809f60e16087c813dc0ecc04f704c5013dc07f404f701fb013dc076c04f70163013dc058404f70883013dc21fc04f70881013dc2b3c10f10273803a809ce143a027385e2809ce06ba027380fd809ce114202738013809ce00de0273800d809ce076602738262809ce06b602738129809ce012a02738085809ce01020273803f809ce00f602738575809ce0d96027381a3809ce070a027381a5809ce0c1602738298809ce0a5a027380d6809ce069a027381a4809ce03fa027380e5809ce0efe02738308809ce04620273846b809ce071602738081809ce04de02738462809ce140e0273815d809ce057a05748137c2f1404df0aeb0137c287404df035d0137c1b2c04df03470137c0e1404df034b0137c20e401ad02318173808c6076602318262808c603fa02318441808c60cc20362804ac2f14012b0aeb004ac2874012b035d004ac1b2c012b0347004ac0e14012b034b004ac14bc012b052d004ac0d34012b0349004ac0d14012b0965004ac2b7c012b0757004ac0f3c012b00950118c06e40463029b0118c0e2c0463013d0118c1efc157d009585e28025606ba009581a38025606960095858180256001a009580fd8025603fa009580428025615be009581e780256107e0095849f802560eae009584bd802560a4a009584b28025602160095807f8025600fe0095803e8025600f60095803a8025600f20095857580256143a0095836580256070a009581d980256098a0095829880256035a009581a6802560692009581a280256054e009580e18025611ce0095820b80256053a0095804a808c60e4e023183d0808c606b202318437808c606c602318118809be049e026f81c3809be0712026f80a0809be1086026f80ca809be0716026f834c809be0e0e058a8127c20e4049f06250127c14cc0a95023180d6808c60efe0231846b808c6049e02318530808c204a70bc50129c2bac04a70a1d0129c0d7404a706cb0129c0d1c04a703850129c0d2c04a7001b0129c0ecc04a704c50129c14c404a7052f0129c14b404a700270129c01bc04a701ad0129c0d3404a703490129c0d1404a701fd0129c07ec04a702a70129c05dc04a701ff0129c259404a7026b0129c01cc04a700810129c094c04df01e50137c0cc404df032f0137c059404df03090137c119404df094d0137c21dc04df09df0137c1b4c04df01410137c050c04df01ed0137c0e2c04df029b0137c20a404df04330137c28c404df052b041c4094e054e0253850e8094e178a025381ae8094e004e025380378094e0036025382978094e0766025382628094e04d6025380398094e15d6025383658094e068e025381c28094e0696025382968094e069a025380c88094e17ea02538129809be04d2038a8135c07ec04d701fd0135c07fc04d709650135c2bac04d70a1d0135c1b2c04d7034d0135c0d2404d702a50135c0a8404d7078d0135c0d8c04d7061d0135c25cc070d026980fd809a603fa026980ff809a612f6026984b2809a615d60269850e809a60d96026981a6809a60692026981a2809a603720269814d809a60cd2026985de809a60f72097680c8c07ec032301fd00c8c07fc0323096500c8c2bac032302c700c8c0b240323047700c8c0f3c0323092d00c84094e00ea0253850e8094e178a025381ae8094e03f6025384508094e00de025380138094e035a0253800d8094e02ee0253804d8094e01020253803f8094e0f66025381a38094e0696025381a78094e06a2025385758094e0d96025381c28094e0766025382628094e06b6025383058094e0a5e025381a68094e0692025380fe8094e054e025385fa8094e071602538129809a604aa02698134809ae048a026b81c4809ae0016026b82d0809ae0576026b82d98209204d302a10134c03fc04d3007f0134c01e404d30bc50134c0d7404d3006f0134c07ec04d301fd0134c07fc04d3097b0134c009c04d301770134c006c04d303b30134c131404d301ad0134c2bac04d30a1d0134c1b2c04d3034d0134c0d2404d302a70134c297404d30bbd0134c0efc04d308fd0134c1c9c04d305c90134c0fa404d303590134c065407110255803d80956178a025581ae8095603f6025580fe8095603fe025584b28095603860255850e809560c4a02558126809560496025583d4809560fa602f88129c01d404a70a1d0129c2f1404a7035d0129c07ec04a708a10129c01ec04a701fd0129c07fc04a709650129c06b404a70aeb0129c1b2c04a7034d0129c0d2404a701c30129c0e1c04a706250129c092c04a702450129c121c04a7000b0129c106404a701b30129c093404a702e90129c04ac04a707a90129c1f4c0da1024d85e28093606ba024d84b2809360c4a024d841c8093600f2024d831880936115a08da8125c0ecc049704c50125c0d6c049701fd0125c076c04970a5d0125c14cc0497012b0125c28dc0c61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9430024c24ec0093038b0024c28ec009300490081409ce03a6027380d6809ce15d60273850e809ce0d96027381a6809ce0692027380fe809ce14ba02738330809ce0256093a8137c06b404df0adf0137c20fc04df03cf0137c0c9c13390095812980256178a0095857580256143a009581ae802560d96009581a380256070a009581a5802560036009581d980256098a009581ad802560a5e0095829680256004e0095803780256035a009581a6802560692009581a28025603fa009580fd8025600ea0095808580256012a026f8137809ce002a027382bc809ce002e02738116809ce0d62027381c5809ce08ee027381e7809ce125a02738410809ce06820273809e809ce12560273834f809ce0c32) (ReplayFast.packedGroup 2 0x24c0bc400930aeb0024c2874009306cb0024c0d340093029f0024c0e340093014d0024c074c009302730024c297c009303470024c0d2c009301ad0024c21bc0093026f0024c0d24009301fd0024c08b4009301790024c2674009306f90024c1f5c009309090024c24340093))))
def a8 : List (Nat × Nat) := [(36,0x2fc87141fc0f907883901c20ce06082ec10804101f00e4060011), (74,0x17e42820fe078839010004101f00c003a011), (200,0xe283c41c80e1067830410a041), (280,0x358997438a0f106a83381820a904001fc09e030), (293,0x1ac4cba5d00e284782000fe070835418209c01f008003e00e), (294,0x6b132e97402820c104c013808203e00e804401c004), (295,0x358974023c0d404f01fc0a803e010007401c004), (297,0xbf20fe078833c10004101f00c003a011), (298,0x6b132e974028210007f03901c20cf060821008203e00e804401c004), (308,0x65d0e283c41c80e1067830408202f011004802200f), (309,0xed61c5078838419e0c102080e4060022), (311,0x197438a0fc07c83c41c80e1067030409c041), (313,0x1c507f03e41e20e106a8304082039), (317,0x358997438a17e072035419c0c105d821010007f027810407c030), (326,0x18d8bf21c509703f81a80ce05d81fc09e03e01800bc052011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d0021c22b4008709d70021c1cf400870a33019d4004e0036001381d98004e098a001381ad8004e004e001380378004e035a001385e28004e06ba001380fe8004e054e0013850e8004e0092001381a18004e008600138009801ce00e600d5845e80356054a00d5831880356131203628009c2f140027035d0009c07f4002703090009c0cbc002703310009c0794002703430009c20e4002705310009c0ecc002701ad0009c07ec002701c30009c01d40027007b0009c020400270013006ac2c0401ab0919006ac0354020b01d904d64004e178a001381ae8004e03f6001380fe8004e02ca001381978004e06620013841c8004e143a001384b28004e0c4a001380438004e00260105842980416109e010581e68093a0027034b0009c2f140027035d0009c07f4002703090009c07ec002701650009c06b4002702a70009c05dc002704650009c1b4c002708770009c0504002701430009c05640027048b0009c07b40027001305714021e0c4a008780fd8021e03fa008780b28021e065e008781988021e1072008783af8021e13be008781e68093a008700490021c0d0c0087001b0021c0ecc008704c50021c009c0087006f0021c06b400870bc50021c0d74008701fd0021c0a9c00870a1d0021c010c010f00730043c22f4010f01d30043c0a94010f02a10043c18c4010f03630043c1254010f012b0043c09cc010f017f0043c050c010f018b0043c204c010f0179030b4010e00860087800d8021e0092008781a18021e1072008781d98021e098a008781ad8021e004e008780378021e035a008785e28021e06ba008780fe8021e03f6008781538021e03860087850e8021e00f20087803a8021e00ee0087803d8021e010e010581a580416091e0105817880416020a01098580804260af2010980ec8042611420109808480546020e0151831280546049e0151806780546089a01518098805460552015182618054617f2015180e08054600420151824680546037a01518459805460916015182f68054605be0151846780546116a0151857d8298a020f02f10083c06b4020f01c30083c2bac020f081b0083c04a4020f06110083c0544020f010700dbc101c036f03eb00dbc209c036f01dd00dbc26e4036f0b73011e404260c260ae88082c0d0c020b08390082c0ecc020b04c50082c0d6c020b01ad0082c07f4020b01fb0082c2594020b06250082c025c020b08a10082c04140213024f0084c251c021302ad0084c0aac021300850084c1044021308ef0084c148c021301b70084c002c021307c1024b4041602c6010585748041611d6010580ec80416001a04168043c0204010f007b0043c01d4010f00790043c010c010f001b0043c0124010f03430043c20e4010f03b30043c1314010f035b0043c14c4010f052d0043c009c010f006f0043c06b4010f0aeb0043c2874010f0bc50043c0d74010f06cb0043c07f4010f01fb0043c0a9c010f01c30043c0414010f0b010043c15e4010f05130043c0764010f00ab0043c2284010f03ab0043c2ef4010f01090043c0e14010f02410043c1894010f024f0043c29f4010f044d0043c0ab4010f02ab0043c021c049704c30125c10440497039f0125c002c049708cd0125c125c049705210125c210c09150241803a8090607660241826280906035a024180f18090603de024185e28090606ba024180fe8090610360241809480906160a024182038090607d60241844c8090606b2024180ef8090603ba0241850580d8a02130bc50084c0d740213001b0084c0124021303430084c20e402130a1d0084c01d40213006f0084c0ecc021304c50084c0d6c021300430084c01ec021301050084c144c021301c30084c07ec02130b010084c02ac02130bbd0084c0eac021305790084c2284021301d90084c042c021300810084c01dc021300790084c14c40213052d0084c009c021301ad0084c07f4021302a70084c0bc4021301070084c18940213024f0084c29f40213044d0084c04c4021302ad0084c0aac021300870084c130c02130a370084c0704021304110084c0e7c021306310084c06dc0213000b0084c23340213064b0084c0ba40213012b0084c125c021301f50084c2634021307c10084c225c04ad0107830880902020b08390082c07f4020b01fb0082c2594020b0b030082c1d5c020b083f0082c1894020b00850082c0f34049d004380248010e06860043800d8010e0766004382628010e0a5e004380378010e004e004385e28010e06ba004381538010e143a004381358010e0322004380398010e020a004381a58010e0086048e8082c01ec020b00750082c2f14020b035d0082c07ec020b01fd0082c07fc020b09650082c1894020b01910082c06b4020b01c30082c2874020b01050083c1ee4020f09770083c06e4020f08a1012a404161072010580fe8041603f6010580b18041602c2010581258041613be03cc8024c006c009303b30024c13140093035b0024c009c0093006f0024c06b400930aeb0024c287400930bc50024c0d74009306cb0024c0d34009301fd0024c07ec009302a70024c070c009303470024c0d2c009303850024c0bc4009302530024c0124020b01650082c1d7c020b07590082c0254020b010b0082c01cc020b01d30082c0a7c020b02a50082c0e34020b03630082c0b54020b0989051c4025610fe009580f2802561232009581d980256098a00958350802560d36009581ac8025612d603628024c094c00930bc50024c2bac00930a1d0024c0d74009306cb0024c0d1c009303850024c0d2c0093001b0024c0ecc009304c50024c0d6c009305310024c009c0093006f0024c06b40093034d0024c0a9c009300950024c01cc009302990024c0a7c009302a50024c0a84009303630024c21bc009303590024c09bc009302730024c0124020b04770082c0f3c020b08210082c0e7c020b0a170082c041c020b01050084c042404fb0573013ec040c04fb00b7013ec0eac04fb038b013ec1d7404fb08ab013ec260c04fb07bf013ec1e3c066d) (ReplayFast.packedGroup 3 0x27848181ac200370a1d000dc2f140037035d000dc03740037035f000dc2cd4003704c5000dc2bac003706cb000dc0d3400370349000dc0a9c00370623000dc2acc1681001385758004e143a001385e28004e06ba001383658004e069a001381a48004e03fa001380fd8004e004e001380378004e035a0013800d8004e0766001382968004e098a001381ad8004e0026002d80e8800b6108e002d8033800b6107a002d8422800b61642002d80ff800b6068e002d841c800b60696002d81c2800b605e2002d80a7800b60672002d800a800b6120e002d8308827c2002b0631000ac0a2c002b0bc5000ac0d74002b01fb000ac0a9c002b01c3000ac2874002b00150016c033c005b0a370016c00bc005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b83658006e068e001b81c28006e0696001b80098006e03aa001b81a68006e0692001b81a28006e054e001b80e18006e0b56001b82ed8006e15fe001b859a8006e0a9e001b82628006e06b6001b802b8006e00b6001b802e8006e071a001b81c58006e0d5e001b83e88006e0f8e001b809c8006e0036002785e38009e0c320027831c8009e0682) (ReplayFast.packedGroup 1 0x6e01ba001b803a8006e00f2001b85e28006e06ba001b81b08006e06be001b85758006e143a))))
def a9 : List (Nat × Nat) := [(9,0x3f81e208002080f803a011), (10,0x65d2e8155013007f027810407c03800f8074024011), (13,0x6b02fc85041fc0f1072038018008002080c003a011), (67,0x3589974ba01c508f039413c07f01f008003a011), (74,0x6b10bf04001ca0e106a031418208003f815009e03e), (131,0x5f808c03c41c80e106a034019c0c105d827c08201d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73842f801ce10c204a88037c14bc00df052d0037c2f1400df035d0037c0d8400df035f0037c2bac00df0a1d0037c1b2c00df03850037c0d2c00df034d0037c0d2400df03450037c07ec00df00750037c01fc00df006f0039c189400e706190039c0d0400e706b10039c144c00e705790039c228400e706070039c0eac00e706af0039c1f4400e707c70039c04e400e703870039c0e2400e702a10039c1ca400e7065b0039c000400e701cd0039c0cf400e70133036f401be00fe006f803a801be178a006f81ae801be06c2006f81af801be15d6006f850e801be0d96006f81c2801be0696006f81a6801be0692006f80fe801be03f6006f80c1801be0226006f8596801be164e006f8594801be1276006f8008801be0a26006f82bc801be1142006f8303801be0756006f8033801be070e006f81c4801be0e52006f832d801be0002006f80e6801be067a006f809981f3200cf00750033c287400cf0bc50033c0d7400cf01fb0033c0d7c00cf05790033c228400cf0aeb0033c1b2c00cf034d0033c0d2400cf093b0033c01dc00cf00790033c070c00cf06310033c012400cf04870033c24bc00cf00030033c06f400cf04190033c0fd400cf00070033c048406d5004985e28012606ba004981b080126054e0049850e801260e52004983cb801260a22004980e080126036a07808008c0d14002308390008c2edc1685000f85e28003e06ba000f81b08003e0f66000f800d8003e02ee000f81a38003e0696000f81a78003e06a2000f81d08003e09ee000f85758003e143a000f83658003e070a000f80098003e03aa000f81a68003e0692000f80fe8003e054e000f82ed8003e001e001180368004603a60011814f80046054a0011815080046071a001180168004600b60011802e80046071600118357800460f8e0011859e824ea001f03470007c0d2c001f0bc50007c0d74001f035f0007c179c001f05db0007c1784001f001b0007c0d84001f0aeb0007c2874001f06cb0007c0e14001f00130007c0754001f034d0007c0d24001f02a70007c01e4001f00750007c01fc001f0aff0007c003c002300570008c016c0023005d0008c0e340023038b0008c1abc002307d10008c1f1c002301390008c0044009306250024c1ba4009306390024c1a24009304c70024c196c009309030024c20bc009304cb02734004600fe0011803a8004600f2001185e28004606ba001181a5800460bb6001182d58004615d60011850e800460d96001181c280046069a001181a480046068a0011815380046005e0011849d800460022004985db80126163e03888008c01fc0023007d0008c18c400230a990008c1ac4002303410008c1874002307950008c121c00230003027f4003e178a000f81ae8003e068e000f81a58003e06be000f803a8003e15fe000f803b8003e00f2000f82f38003e0bb6000f82f08003e0b56000f800d8003e06c2000f81a78003e06a2000f85758003e143a000f83658003e070a000f80098003e03aa000f81538003e06b6000f82628003e099a000f84198003e0992000f80218003e038a000f80178003e0c56000f81518003e0516000f80248003e034a000f85df8003e161a000f82858003e001e001180088019e001a006781c8824720093034f0024c0d44009303a10024c13dc0093079f0024c2cfc00930027019f4010e178a004381ae8010e068e004381a58010e06be0043857f8010e069e004381a88010e06b6004382628010e0992004383588010e0682004384198010e099a004382f38010e0bb6004382f08010e06c2004380ea8010e15d60043850e8010e0d96004381a68010e0692004381a28010e0c32004385ae8010e00b2004384da8010e0e12004381c58010e0d5e07f88017c049c0fe9002781628009e01e20027803b8009e00f2002780fd8009e0516002783768009e0e72050a800dc2f140037035d000dc0d7c00370aeb000dc2874003706cb000dc0d1c00370385000dc0d2c00370013000dc0d3400370349000dc07f4003702a7000dc006c004f03310013c0cbc004f03090013c0c2c004f06570013c0ecc004f051f0013c1314004f035b0013c015c004f005b0013c0e34004f038b0013c0f24004f00270017c034c005f00dd0017c0344005f006d0017c0a64005f02a10017c2e74005f03870017c260c0491002781d98009e098a0027828f8009e1186002781a78009e06a2002780fd8009e1672002784ea8009e1612002780ef8102200370bc5000dc2bac00370a1d000dc0d74003706cb000dc0d1c00370385000dc004c003701d5000dc0d34003702a7000dc006c004f006d0013c074c004f029f0013c0a94004f02a10013c0e34004f00270017c0ecc005f04c50017c0d6c005f03630017c016c005f06e30017c188c005f064f0017c2184005f038b0017c10340c5d002785758009e143a002785e28009e06ba002783658009e069a002781c68009e06c2002783d98009e068e002781a58009e069e002781a88009e07420027827b8009e070a002780ea8009e0692002780fe8009e0b56002782ed8009e076200278013800be005a002f802e800be149e002f8312800be0d5e002f83e380e1a005b0b3f0016c1bac005b06e30016c218415a9002785e28009e06ba002781a38009e0696002782ed8009e0b56002785758009e143a002783658009e070a002781a68009e071a0027816a8009e06c2002781a78009e06a2002781d08009e09ee002780ea8009e0386002783d38009e0d66002783ea8009e178e002782018009e023a0027859f8009e0a02002780a38009e00b60027830a8009e0266038a800dc2f140037035d000dc0d7c00370347000dc0d2c003708c3000dc0d3c00370351000dc2bac00370a1d000dc1b2c00370385000dc004c003701d5000dc0d34003701fb000dc03740037001b0013c0ecc004f051f0013c2ce4004f04c50013c167c004f09d50013c14d4004f0b090013c0bd4004f035b0013c077c004f0a9d0013c015c004f005b0013c1a14004f038d0013c1ff40715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6f83af801be13be006f81d9801be098a006f81ad801be00ae006f802d801be1232006f843f801be071a006f81c5801be0792006f80cd801be09c2006f8196801be09ca006f80d2801be06c6006f81ac801be054a006f8354801be00ea006f803f801be0152006f807f801be00de0073841c801ce070e007381c4801ce0d1200738392801ce155e0bb88037c144c00df05170037c126c06d1000f800d8003e178a000f85758003e143a000f81ae8003e0d96000f81a38003e070a000f80098003e03aa000f81a68003e054e000f8007801be0766006f8262801be06b6006f802b801be00b6006f802e801be071a006f81c5801be00de00738036801ce03a600738152801ce06c6007380d4801ce0c46) (ReplayFast.packedGroup 2 0xf85e28003e15d6000f850e8003e06ba000f83658003e068e000f81c28003e0696000f80098003e069a000f81a48003e03fa000f80fd8003e054e000f81af8003e06c2000f800d8003e02ee000f8007801be03ca006f8198801be065e006f80b3801be0612006f8183801be0cae))))
def a10 : List (Nat × Nat) := [(7,0x5f907f03c418008002080c003a011), (8,0x1ac4bf45550e284401e20cf05b82bc13e098018008003a011), (19,0x1ac0cba1c50a082000fa0790100074032011), (22,0x39f83f81e20ee07203401800bb05b81f80f0011), (23,0x70835019e0be05d827c132084), (33,0x6b02fc84401fc0e406002780fc04101f80c003a011), (36,0x2aa04701bc0c005f02dc13e08403f810407002d00e806402200e), (51,0x1740aa814106f030017c0bb05b82b015009f04c023810807f02080c003a011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb00a3c0a44028f065b00a3c240c028f079500a3c133c028f082f00a3c12bc028f01cd00a3c1874028f000100a3c1f34028f034100a3c139c028f013300a3c1ac4028f04cb00a3c2f3c0679010585e28041606ba010581af80416001e010581a18041603f60105850e80416098a010580828051e094e0147823b8051e079e014785e78051e0742014784198051e01e6014781c18051e01a2014782cf8051e13aa014783a98051e017e0147805c8051e17b60147805981202020b04c50082c0354020b034b0082c2f14020b035d0082c0d84020b000f0082c004c020b01d50082c0414028f063b00a3c1abc0289010582628041601aa010581a580416178a010581ae8041606c201058007804160026010580ea804160d66010580a28041609160105802d80412028b0bc500a2c0d74028b036100a2c1ecc028b035f00a2c0d0c028b01fb00a2c0a9c028b0a1d00a2c073c028b07c700a2c137c028b049500a2c29ac028b049700a2c01e4028b007500a2c01fc028b000b00a2c0a44028b065b00a2c240c028b079500a2c133c028b082f00a2c12bc028b061d00a2c0004028b034100a2c139c028b06b100a2c132c028b08a700a2c02bc028b038301d040416098a010585e28041601aa01058247804160696010581ae8041606c2010581af80416001e010581a1804160026010580ea8041603fa010580e18041615d60105850e804160916010582ce80416002e0105833e8041600a601058084804160c0e01058082805160c520145836280516106601458057805160fea01458284805160e1201458201805160cfe0145824b80516035604948084c2f140213035d0084c0d84021306b30084c003c021303430084c004c021301d50084c0a9c02130a1d0084c01d40213006d0084c074c021302970084c0a64021302a10084c0a8c021304950084c18c4021307dd0084c1c44021301150084c125c021306150084c1d9c021301450084c052c021305010084c0c04021302f50084c188c0731010585e28041606ba010581af8041601aa010581a58041609160105800b804160026010582ce80416091e010581b08041603f6010581538041603860105857580416143a01058303804160a26010585f9804160a12010585e3804160742010583118041609ee010581c1804160dd60105857a80416054a0105806e801b201ab0bc5006ac0d7401ab0361006ac0d7c01ab000f006ac0d0c01ab0013006ac075401ab01c3006ac2bac01ab0a1d006ac0d3c01ab05ab006ac176c01ab0657006ac170c01ab05e7006ac0d4401ab07b3006ac01bc01ab035b006ac017401ab051b006ac189401ab07a7006ac2ea401ab06b3006ac100c01ab011d006ac0fd401ab01c1006ac02c401ab0b81006ac0d8c01ab02a5006ac1aa401ab0671006ac037401ab0987006ac2254154100b185e2802c606ba00b181af802c600de00b18153802c6143a00b18311802c6168200b181b1802c6054a006c8037c0d3c00df03510037c0e8400df0bc50037c0d7400df04c50037c20cc00df0afd01c14003e0026000f80ea8003e15d6000f850e8003e178a000f81ae8003e0d96000f81a68003e03fa000f81538003e068e000f81a58003e070a000f81a78003e06a2000f8007801be00c2006f8492801be05e2006f81ad801be098a006f81d9801be0b56006f82f0801be0bb6006f832b801be0036006f80d6801be02f2006f8037802c60bce00b18116802c600e600b18020802c6016200d580e780356027a00d583df8035611ae00d584d680356133e00d581998035603d600d5806a80416106600ce806ac0d2401ab035d006ac07f401ab08d3006ac0e1c01ab000b02d04033e0c4a00cf839a818c2016303470058c0d2c016309250058c0d6c0163006f0058c2bac01630a1d0058c2f140163035d0058c1b2c0163034d0058c0e14016304c50058c0ecc016305db0058c195c0163022d0058c01cc0163001f0058c00a4016305e70058c07f4016305ab0058c05e4016301ad0058c0bc4016300610058c0754016303490058c0d14016301fb0058c0a9c016301c30058c17640163038b0058c0f14016302df0058c0b5401630a5f0058c016401630b870058c1144016300a90058c18d4016306250058c1a1c0163058d0058c02c4019f022f0067c000c019f06950067c1054019f01bd0067c0abc019f08bf0067c1dc4019f04750067c06c40ed500b1816a802c605be00b18178802c615d600b1850e802c6178a00b181ae802c60d9600b181a6802c6069200b180fe802c6039600b180a1802c60fe200b18462802c6029600b1838b802c6038e00b180e0802c6133600b1818c82362015302f10054c0b7c015305ab0054c297c015301ad0054c195c015301fd0054c04a4015306110054c1dec01530bb50054c05040153066304aa401ce098a007381d9801ce069e007381a8801ce178a007381ae801ce15fe007385a4820ca00df01ad0037c0d1c00df034b0037c2f1400df035d0037c249400df035b0037c131400df03b30037c195c00df05db0037c16ac00df034f0037c0d4400df04c90037c133400df00610037c2bac00df0a1d0037c1b2c00df034d0037c07f400df02a70037c259400df097b0037c0dfc00df0b4b0037c2e1400df050b0037c1fbc00df02450037c0e2c00df058d0037c003400df0a4d0037c016400df02690037c22a4045d001b81a38006e0696001b85e28006e06ba001b82628006e0766001b832b8006e0bb6001b81a78006e06a2001b82668006e0742001b85758006e143a001b83658006e070a001b81a68006e0706001b800d801be045a006f859a801be15fa006f8068801be16920832800dc0d1c0037034b000dc2f140037035d000dc0ecc003705e1000dc0d3c00370351000dc132400370aeb000dc2874003706cb000dc0d3400370349000dc0d1400370965000dc25ec00370b4b000dc142c0037038b000dc0034003700bf000dc02c40037029b000dc105c00370855000dc00a4003700d1000dc171400370443000dc0ad40ee1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7900a3c01d4028f007f00a3c0a44028f065b00a3c240c028f079500a3c20bc028f04cb00a3c131c028f0393022a402ce066200b38197802ce13f200b38442802ce0bca00b381d0802ce11f200b380fd802ce098a00b384c5802ce070600b38277802ce01e600b3837a802ce01a200b3842a802ce064a00b3844f802ce06e200b3805c802ce091200b3805981202020b00d50082c0d2c020b0bc50082c0d74020b03610082c0d7c020b000f0082c0d0c020b00130082c0754020b01fd0082c07ec020b02a70082c2874020b010500a3c0d6c028f005700a3c016c028f005d00a3c1234028f048b00a3c1894028f0b2700a3c2ca4028f049500a3c29ac028f049700a3c01e4028f007500a3c01fc028f) (ReplayFast.packedGroup 2 0x6ac2f1401ab035d006ac0d8401ab035f006ac003c01ab0343006ac004c01ab02a7006ac287401ab00d50082c0d2c020b010500a3c0cc4028f032f00a3c2214028f09f900a3c02cc028f035b00a3c015c028f005b00a3c0174028f048d00a3c122c028f062500a3c0f24028f0b2900a3c1254028f0a6b00a3c125c028f))))
def a11 : List (Nat × Nat) := [(7,0x2fc83f81e208002080c003a011), (13,0xed45f9078838018208002080c003a011), (55,0xed465d2e8038010004f02080c003a011), (57,0xed465d088030409e041018007402200e), (84,0x358197438a0f1070830417c0bb05b82b813e094), (88,0x1974ba00fe07e038018008002080c003a011), (89,0x3b51ac038a0fe072838010004f018008003a011), (103,0x1740aa809e04c01400780380180074022004), (106,0xd600fe078838018008002080c003a011), (132,0x8883f81e20e406002ec16e0b204f821010004101b00c003a011), (162,0x3811970bf00f107203801800be057823810808002080c003a011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad81b0802b6016200ad80bb802b60f6600ad8007802b6068600ad8009802b601aa00ad81d9802b6098a00ad81ad802b600ba00ad8312802b600ae00ad841c802b606be00ad80ea802b615d600ad8359802b6021200ad83e3802b6092a00ad8150802b6028e00ad8055802b6015a015982df80566177a0159840080566024e015984e1805660e520159824b80566027207fe8084c003c021303430084c004c021300d50084c0ecc021304c50084c0d6c0213005d0084c189402130bc50084c0d74021303610084c1acc021300b10084c060c0213005b0084c015c021308390084c0d7c021301d50084c2bac02130a1d0084c1b2c0213034d0084c07ec021302a70084c122c0213049f0084c0e14021302d50084c1c140213010900acc049c02b3057900acc18c402b308a100acc0a8c02b3028b00acc01b402b3007900acc054402b3049700acc2b0402b301c100acc048402b304ab01b5402c6001e00b181a1802c6002600b1806a802c6076600b18262802c606b600b1802e802c60c4a00b1802d802c600ae00b1841c802c6178a00b181ae802c606c200b181af802c603fa00b1828f802c6015e00b180a3802c6092a00b180588056606960159824680566164e048a8058c2f140163035d0058c0d7c016300d50058c0ecc016304c50058c0d6c0163051f0058c03240163000f0058c0d0c016308390058c07f4016301fb0058c2874016300b100acc06bc02b3047700acc0f3c02b304ef00acc24ac02b3085500acc0eac02b305a500acc0344130500b18007802c6068600b1806a802c6107200b185e2802c606ba00b181af802c60a3e00b18057802c6028e00b1824a802c6002600b181d9802c6098a00b181ad802c600ba00b18312802c606c200b180ea802c60d6600b183e3802c2028f0bc500a3c0d74028f035f00a3c07ec028f02a700a3c2874028f02a100a3c2c64028f00750036402c6001e00b181a1802c601620147806a8051e0a3e014780098051e0766014782628051e06b60147802e8051e0c4a0147802d8051e00ae0147841c8051e178a014781ae8051e06c2014781af8051e15d60147850e8051e0d96014781a68051e03fa014780fd8051e0386014782458051e093e014781c28051e05aa014785e38051e0212014780b18051e02c2014784c18051e0af2014783818096a01ab0bc5006ac0d7401ab0361006ac0d7c01ab000f006ac0d0c01ab0013006ac075401ab01fd006ac07ec01ab02a7006ac070c01ab0aeb006ac287401ab00d500a3c051c02b3033100acc0cbc02b3016500acc059c02b3030700acc0c3402b3065700acc27e402b3034b00acc123c02b3015900bfc01b402ff007500bfc03cc02ff093300bfc015c02ff005b00bfc017402ff048d00bfc122c02ff062500bfc138402ff03b900bfc00bc02ff09c3049c405660686015980ea80566053e015981508056605460159824680566092a0159831880566079201598017818ea028f00d500a3c2f14028f035d00a3c0d84028f035f00a3c003c028f034300a3c004c028f01d500a3c07f4028f0aeb00a3c2874028f07b300a3c051c02b3035b00acc015c02b3005b00acc017402b3062500acc056402ff034b00bfc123c02ff048d00bfc122c02ff0b2700bfc2cb402ff061f00bfc270c02ff0a6b00bfc125c02ff007500bfc002c095d015985e28056606ba015981b0805660306015983d98056602ee015981a180566054e0159850e80566069e015982d5805660bb601598082805660c6201598151805660d52015983388056600f20159803f805661532015983588056606820159830e805660f2a0159824b8056602b2017f809c81ffa02b30aeb00acc287402b30bc500acc0d7402b306cb00acc0d3402b3049f00acc08fc02b30ac100acc07041501014785e28051e06ba014781b08051e0f660147806a8051e02ee014781af8051e001e014781a18051e0026014780ea8051e03f6014781538051e143a014780a3805660696015982478056602b2017f8312805fe0c76017f831e805fe00b2017f802e805fe02fe01b18253806c608ee01b181e7806c6074201b18419806c601e601b1827b806c600ea01b18016806c6054a006c80bfc2f1402ff035d00bfc0d8402ff07b300bfc0d7c02ff034300bfc07ec02ff01c300bfc287402ff06af00bfc1f1c02ff04df00bfc125402ff0a6b00bfc125c02ff007500bfc01fc02ff000b00bfc196c02ff04cf00bfc2dec02ff04af00bfc073402ff083300bfc000402ff06df00bfc04cc0679015980a38056606960159806a80566178a015981ae8056606be01598007805660686015980fd80566054e0159850e8056602b2017f8253805fe08ee017f81e7805fe1066017f8079805fe00ea017f8036805fe053e017f8150805fe0546017f8246805fe092a017f8318805fe024e083480acc2f1402b3035d00acc0d8402b3018300acc123c02b307b300acc0d7c02b3000f00acc004c02b301d500acc2bac02b30a1d00acc1acc02b3015900bfc073c02ff07c700bfc137c02ff0a6b00bfc125c02ff007500bfc002c02ff04af00bfc270c02ff0127036040566178a015981ae8056606c20159835980566030601598247805660696015981af80566001e015981a1805660026015980ea8056603f60159815380566143a01598245805660b3a0159800b805660cfa01598029805660e0a0159808480566024e01598450805660c0e01598318805660546015981458056609a601598036805660a120159803c805661066015980a880566092e0159856080566038201598090805660956036a80a8c002c02a3079700a8c12bc02a301c100a8c144402a301b503c04051e178a014781ae8051e06c2014783d98051e01aa014780078051e0686014780098051e03aa014781a78051e0e92014781a88051e06ae014784198051e0f3e014783388051e03a6014781528051e0542014781518051e092a014783188051e020a014783128051e00ba014781b38051e0352014783278051e02fe060c8082c049c1751) (ReplayFast.packedGroup 3 0xad8312802b600b600ad802b802b6107200ad85e2802b606ba00ad81b0802b606be00ad80fe802b603f600ad8153802b615d600ad850e802b60f6600ad8058802b602b200ad8036802b600ea00ad82bc802b6015a017f81a5805fe091e017f8246805fe0916017f8596805fe0c3e017f8593805fe1386017f83948125a015b02a70056c2874015b0bc50056c0d74015b01fd0056c003c015b03430056c0d7c015b03610056c0354015b03b30056c1314015b00130056c0d6c015b005d0056c1894015b00b10056c0564015b006d0056c01d4015b08390056c0424015901598152805660546015981b1805660c62015980d482d6a021301af0084c13bc021305130084c181c075500ad85e2802b606ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17f81ae805fe06be017f850e805fe015e017f8064805fe028e017f824a805fe0162017f81a5805fe091a017f81e48122a0163032f0058c0cc4016308390058c07ec0163075f0058c277c016304ef0058c21540163049b0058c0da4016305a50058c0344130500ad8007802b6068600ad8009802b601aa00ad81d9802b6098a00ad81ad802b600ba) (ReplayFast.packedGroup 0 0x5fe0686017f841c805fe178a))))
def a12 : List (Nat × Nat) := [(86,0xfe078839018008002080c003a011), (88,0x6b132e974038a0e504001840bc04f018008003a011), (106,0x6b007f03c418008002080c003a011), (130,0xd6065d0e283c41dc0e106782f813e099), (132,0xcba5540e2844010a04f018008003a011), (163,0x55406002000a004101800a403a011), (168,0x55408e04401bc0cf05f02dc13e08402780f006002d0100074032011), (172,0x1dacba00f1072038419e0c504f813c082039), (191,0xd625f8078839418008003f818408203601800b803a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7630030c1b6400c302d30030c074400c30a1d0030c1b2c00c3034d0030c07f400c306d50030c0e1400c307dd0030c0f1c00c3058f0030c164400c305df0030c1e8c00c3035b0030c062400c304c50030c0ecc00c305db0030c2f5400c3064d0030c1b8c00c3019902004003e06ba000f80318003e06c2000f80258003e03a2000f80ea8003e15d6000f850e8003e0d96000f81a68003e068e000f81c58003e0302000f81c28003e00ae000f83e88003e06b6000f82ed8003e098a03b28002c004c000b0bc50002c0d74000b01c30002c2bac000b0a1d0002c003c000b00670002c2494000b035b0002c1314000b03b30002c001400c306570030c2d4400c3034b0030c18ec00c309650030c01840165000580098001600ce000584928001606b60005826280016076600058007800160686000580ea80016178a000581ae8001603fa00058002802b6015a012580ad804960696012582478049605e20125803080496027a012583df8049612520125846a804960666012585e080496157e0125824b804960c620125831e804960372012580058049605160125816a804960252012580a580496024a015f814881252025303430094c1efc0253013d0094c2f04025306250094c06b402530bc50094c0d74025301fd0094c2bac02530a1d0094c0c44025306070094c12bc02530bf30094c235c1385006185e280186091e006181a580186035a00618030804a60686012980ea804a606ba01298153804a6143a0129831d804a60916012982ce804a60252015f83088057e002e015f833e8057e00a6015f816f8057e0c1e015f824a8057e022a015f80a08057e0c62015f824b8057e001608a880adc2f1402b7035d00adc07ec02b701fd00adc02b402b701ff00adc06b402b7092500adc0d6c02b704c500adc0ecc02b7006100adc0d0c02b702a700adc0d3c02b705ab00adc178402b705db00adc179c02b7035100adc05e402b7083300adc2bfc02b7003900adc010402b700ef00adc03e402b700e300adc033c02b70b8700adc0ba402b7012d00adc04f402b707bf00adc210c02b708d700adc125c02b70a91024a404b603aa012d8575804b6143a012d8365804b6069a012d83c3804b612ce012d81788297a01c7034f0071c0d4401c7035b0071c131401c703b30071c2f1401c7035d0071c17a401c705ab0071c06b401c702a70071c04a401c70b690071c1eec01c70bb50071c101c01c703eb0071c077c01c701dd04ff402b6035a00ad8492802b606b600ad8262802b6076600ad80ea802b6178a00ad81ae802b612ca00ad80568038e069600e382478038e0c7600e3831e8038e05e200e3809e8038e125200e3816f8038e0fa200e383408057a015b034f0056c038c06fd000580098001600ce000584928001606b600058007800160686000585e28001606ba000580fe80016054e0005850e80016015a0005803780016091e00058096800161066000584c280016094e000582fa80016000a015b809e8056e0f7e015b846a8056e157e015b824b8056e0372015b83848056e1366015b80148056e0c3a015b84818056e068206b08002c2f14000b035d0002c2494000b035b0002c0d0c000b012d0002c2614000b08330002c17d4000b034b0002c2874000b048b0002c056c000b00170002c181c000b07090002c178c000b05090002c00141175012d85e2804b6091e012d81a5804b6124a012d81ad804b600c2012d81a1804b603aa012d81ae804b603fa012d806a804b60082012d80ad804b6039e012d809e804b60f7e012d846a804b61252012d855f804b610f6012d824b804b60c4a012d831e804b600aa012d816f804b605aa012d80e2804b6092a012d83aa804b6025a01d380bf8074e059e01d383c880eb2038b000b00e2c070c038b0a1d00e2c0a44038b065b00e2c0734038b08e100e2c249c038b01b5028e405fe0fbe017f8388805fe05a206ac80adc00e402b7001f00adc2f1402b7048f00adc0d2c02b7035d00adc07ec02b701fd00adc07fc02b7006100adc0d0c02b701d500adc070c02b70aeb00adc287402b7063b00adc122c02b7059d00adc005c02b7067d00adc014c02b702df00adc045402b7063100adc049402b7049500adc270c02b7094f00adc06f402b708c100adc24f402b7094b00adc1d9c02b7092300adc072402b707a300adc056c02ff071d00bfc10a402ff049700bfc071c078d012581458049605be012580148049605e2012585e28049606ba0125815380496143a012580e58049602860125845d804960296012583cb80496038e012580e08049613360125846c80496063a0a74808ac0b7c022b0125008ac238c022b015d008ac0454127900d585e28035606ba00d580fd80356038600d585808035616ee05fa8056c004c015b00670056c2494015b035b0056c1314015b03b30056c003c015b03430056c0754015b0bc50056c0d74015b09650056c25ec015b06250056c0164015b00ad006ac0d2c01ab048f006ac122c01ab013d006ac24a401ab07d1006ac08e401ab037f006ac124c01ab0271006ac09b401ab0947006ac15a401ab0327006ac215411d900ad8009802b6001e00ad81a1802b6178a00ad81ae802b612ca00ad8312802b600b200ad84bd802b600ce00ad8492802b606b600ad8262802b6076600ad81a7802b60bc200ad82e1802b6169600ad8285802b606a200ad845c802b60aae00ad812f802b6079a08548033c003c00cf03430033c004c00cf01d50033c2f1400cf035d0033c07f400cf01fb0033c0a9c00cf0a1d0033c0d7c00cf03610033c035400cf03b30033c20e400cf04c50033c0d6c00cf00570033c016c00cf005d0033c189400cf00ad0033c0cc400cf032f0033c059400cf01670033c1e9c00cf06b30033c05fc00cf051f0033c06dc00cf006d0033c01d400cf05130033c15e400cf06070033c098c00cf02650033c096c00cf0b2d0033c2ca400cf03c90033406de054a01b78151806de06c601b78318806de0352098880d8c144c0363060700d8c126c06d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x61832b801860766006182628018606b60061843f8018600260061802e8018600c6006181b08018603fa006180e88018608ca006183718018606c6006180fd8018602ca006181ba80186065e006181988018613be006181848018602ce0061802780186009a006180258018603aa0061857580186143a0061836580186069a006184618018608020061828f80186153a006185e58018601a6006181c2801860a1e0061841c801860c4a00618551801860f4e00618359801860fea0061831880186023a006181fa80186038200618090801860246006181b58018609220061800380186017205c48007c2f14001f035d0007c004c001f00050007c018c001f03610007c013c001f004d0007c012c001f08470007c0744001f0aeb0007c2874001f06cb0007c0d34001f01d70007c1ecc001f034f0007c0d44001f03a10007c13dc001f000f0030c1b6400c307630030c0b4c00c300670030c1b5400c300610055c0e1401570af90055c05dc015707b50055c1f74015703c70055c188c0157058f0055c1e8c015702610055c0d6c0157025d0055c157c015701e70055c0e74015703b70055c0034015700ab0056c030c015b04e30056c07ac015b00910056c278c015b010102134019e03aa006785758019e143a006781ae8019e0d96006780fe8019e0d860067859b8019e168a006781c28019e0766006782468019e098a0067802b80d6a00c30aeb0030c0d7400c300630030c0d8400c307b30030c003c00c3) (ReplayFast.packedGroup 0 0x6185e28018606ba0061800280186108e00618007801860ebe))))
def a13 : List (Nat × Nat) := [(2,0x3f81e208002080c003a011), (7,0x3f81e20e4040010403a011), (48,0x32e83f81e20e0040010403a011), (51,0x32e83f81e20ee06782c015e0ad054810407e03a), (106,0x1da8bf0554088038018204f02080c003a011), (113,0xcba17c0bc03f81e20e1068033818209f03f010407001d), (138,0x38a0c105f02ec16e0b2057027c132036), (148,0x6b02fc04401e20e4070830415e098042013c08203000e804401c00c), (150,0x1c506f83501820b8057027808203f), (191,0x1e20be05b82c815e0a904c823c108036), (216,0x1974aa8110066032009e030010007402200e), (219,0x3b597401e20e50708314082039), (226,0x55409603b81820be05d82c81600af04f010407003001680a403a011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc50066c0d74019b00050066c26c4019b035b0066c1314019b03b30066c21c4019b034f0066c0d44019b03430066c20cc019b0aff0066c01d4019b05e10066c13bc019b01fd0066c16ac019b06570066c176c019b000f0066c05e4019b01ef0066c1d24019b03570066c0d84019b0bc30066c1ecc019b0b550066c0a9c019b0aeb0066c2874019b00710066c2d5c019b02a50066c1254019b06eb0066c04d40d2500ad85e2802b606ba00ad8002802b603fa00ad84d8802b606b600ad8262802b6076600ad82d5802b60cae00ad82ed802b6001e00ad80bc802b603de00ad83a4802b606ae00ad81b0802b6178600ad83d9802b616aa00ad81a7802b606a200ad82f0802b610e200ad80fc802b615d600ad850e802b60d9600ad81a6802b6069200ad81a2802b603f600ad8153802b6038600ad81a3802b6071600ad800b802b600c600ad8227802b607fa00ad80f4802b610c200ad80ce802b60dd600ad8152802b6012200ad80ea802b600b200ad8029802b60bb200ad804c802b6005200ad801c802b6015600ad81c3802b60de600ad8056803360c6a00cd832f80336067a00cd805c803360d0e00cd810f8033609a200cd83b5812b2017302d5005cc0bd4017305ab005cc1ee4017301fd005cc195c017305db005cc05e401730a11005cc2644017302e3005cc045c0173011f005cc170401730767005cc2224017307a3005cc0b74081900ad816a802b6178a00ad81ae802b6000a00ad84d8802b606b600ad8262802b6076600ad82d5802b606c200ad83dc802b60cae00ad83d9802b60e9200ad81ab802b616aa00ad80fe802b60bb600ad80bc802b6069e00ad81a8802b60b8600ad81b9802b603f600ad850e802b60d6600ad8082802b6158200ad834b802b6038200ad830a802b60f4a00ad81bb802b6150200ad80b5802b60c5600ad80b8802b60cbe00ad848b802b60b8a00ad805d80dc201570bc50055c0d74015705ab0055c1ee4015706570055c1ecc015701fd0055c176c015701790055c0d3c015706250055c041401570ac10055c18c4015701c1054040266069e009981a880266098a009981d980266178a009981ae802660bce0099832b8026615fe00998586820ca01230bc50048c0d74012306570048c0a9c01230a1d0048c033400e1006385e28018e06ba006380028018e03fa006384d88018e06b6006382628018e0766006382d58018e0cae006382ed8018e001e006380bc8018e03de006383a48018e06ae006381b08018e1786006383dc8018e0f66006385aa8018e069e006381a88018e0e96006384388018e0bce006382e18018e03f2006385758018e143a006383658018e054e006380e18018e026a006381dd8018e08ba006383498018e03d6006380c78018e06e2006382f88018e0dd6006383d18018e06de006380068018e0122006383038018e10ce006380b48018e1352006381528018e00ea0063804c8018e07c2006380388018e084e006383598018e03aa0063805d8018e08fe0aa88007c0d3c001f03510007c0e84001f0bc50007c0d74001f00050007c26c4001f035b0007c1314001f03b30007c16ac001f05c30007c0dcc001f08710007c179c001f06570007c1d24001f05db0007c1784001f01f90007c2bac001f0a1d0007c1b2c001f01fd0007c2174001f03830007c218c001f03210007c12cc001f09b70007c003c00c700650031c2e6400c702eb0031c0bdc00c709950031c018400c700450031c034400c703230031c077400c7060d0031c114c00c708c90031c182400c708610031c1a3c00c709d10031c0e1400c7047305564018606b600618262801860766006185e28018606ba0061857f8018600e60061800b8155a001f00050007c26c4001f035b0007c1314001f034f0007c0d44001f03a10007c0e0c001f01f90007c2f14001f035d0007c0ecc001f05ab0007c170c001f03730007c195c001f085d0007c218c001f09b70007c21c4001f04b30007c0c84001f05e70007c176c001f05e10007c2bac001f0a1d0007c1b2c001f01fd0007c07ec001f02a70007c070c001f03610007c1fac001f000f0030c04ec00c301390030c00cc00c303850030c094400c303470030c002c00c303430030c20cc00c3091f0030c13bc00c30aff0030c0c8c00c30ba70030c00a400c301dd0030c18c400c304110030c2e3c00c302ef0030c1a3400c301bb0030c0f7c0a71003381d8800ce0f6600338190800ce05ea00338430800ce081a0033839f800ce0f46003380b4800ce135e003383d2800ce0fce003380d0800ce0f7a0033818180cd2001f0bc50007c0d74001f03610007c0014001f09b10007c0d6c001f04c50007c0d3c001f03510007c0e84001f03830007c07e4001f03b30007c16ac001f05c30007c0dcc001f06570007c2174001f08630007c26dc001f08710007c12cc001f03210007c1d2c001f02750007c179c001f07490007c176c001f0aeb0007c2874001f06cb0007c07f4001f000f0019c0e14006702590019c0d1c006700170019c0d0c00670ba70019c20cc006706310019c2bfc006700390019c004c0067068d0019c07a40067018b0019c0614006702670019c12540067037b0019c00cc097d001383d98004e0642001381e08269a001f0bc50007c0d74001f01fd0007c0d84001f03b10007c1ecc001f03210007c2bac001f0a1d0007c2184001f08110007c1034001f044f0007c0fc4001f073f0007c0dc4001f036f0007c07ac001f04630007c0034001f00910007c0774001f04270007c037c1161000585e28001606ba000580fe80016000a000f80258003e009a000f80278003e001e001381848004e0026006181a5801860a0e048e8009c2f140027035d0009c07f40027000f0009c0c1c002703090009c004c00c300050030c018c00c303610030c074400c30aeb0030c287400c306cb0030c0d3400c306570030c0ecc00c304c50030c0d6c00c300610055c05dc015705d30055c27dc0157076d0055c265c0157058f0055c0e14015702f30055c0b840ee9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x35b0055c0d0c015708330055c1314015703b30055c2f140157035d0055c195c015707b30055c07ec015702a70055c070c01570a1d0055c0164015700530055c1bcc015706250055c02ac01a301050068c08a401a3023d0068c0a2c01a3076b02564018e178a006381ae8018e000a006384d88018e06b6006382628018e0766006384388018e069e006381a88018e015a006381a18018e10660063857f8018e0082006382f08018e09de0063832b8018e06c2006383d98018e0e92006381ab8018e16aa006380fe8018e0b56006382ed8018e001e006380bc8018e0e96006380fc8018e17a6006381dd8018e00c600d1824b8034603d600d180c780346091600d180058034607de00d1801e80dba019b) (ReplayFast.packedGroup 2 0x346092a00d181ad80346068600d1841980346098a00d185e28034606ba00d180fd80346054e00d180e18034615d600d1850e80346044e00d184e180346047a00d184a780346051600d182568034607f200d1813f81daa015704950055c07540157034f0055c0d44015700050055c26c40157))))
def a14 : List (Nat × Nat) := [(2,0x1fc0f1040010403a011), (7,0x32e83f81e20e002080c003a011), (9,0x2000fd07c83c41d00e40678314132084), (25,0x4001fa0f907883901a80cf06282ec15e084), (48,0x19742200fe06082b80fc04f02080c003a011), (49,0x19741fc0f106002ec15c0a902080c003a011), (72,0xd6065d2fc83f41e20e106002ec08203e01c00c003a011), (76,0x76a32e84402000fd078830009e041018007402200e), (85,0x1974bf012808e04601fc0f1070833c1760ad05401e40d004101f80bc03a011), (86,0x1974bf20fe07883001760ae02080c003a011), (92,0x1ac0cba1c508003f41e20ec070833c17c0bb05b826410e036), (102,0xcba5f807f03c418004101f00c003a011), (104,0xd5e5f809404702300fe05702a013007e03c81a008203801800b803a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd001ac07fc006b0069001ac0194006b09b1001ac0d6c006b04c5001ac0ecc006b05ab001ac195c006b05db001ac003c006b0179001ac09dc006b034f001ac0d44006b0905001ac1d2c006b04cd001ac170c006b0373001ac179c006b05e1001ac2bac006b0a1d001ac1b2c006b034d001ac0a9c006b01c3001ac0184006b002b001ac0114006b00ef001ac03e4006b00e3001ac2d74006b0025001ac0d0c006b061d001ac20cc006b00cf001ac1894006b0341001ac0ba4006b0a7d001ac107c006b0abb001ac1d04006b0421001ac0704006b0875001ac127c006b01bd001ac233c06ed002580fd8009603fa002580ff80096098a002581a78009606a2002582648009604ee00258482800960766002582f4800960bc2002582d58009615d60025850e800960d96002581a6800960692002581c580096020600258415800960a820025846e800960af60025837080096006a0025801b80096118a002582718009610660025801f80ea2001b0bc50006c0d74001b01fd0006c0014001b09b10006c0d6c001b04c50006c0ecc001b05ab0006c195c001b05db0006c003c001b01790006c1d24001b03570006c0d3c001b03510006c21c4001b01f90006c07bc001b0aeb0006c2874001b06cb0006c0a9c001b03610006c2f0c001b005f0006c04ec001b01390006c0034004b03850012c091c004b02510012c0d1c004b02a10012c002c004b02910012c0d0c004b00cd0012c20cc004b01d50012c2bfc004b00390012c0104004b065b0012c1684004b01cd0012c07ac004b07cf0012c0cb4004b01c90012c07a4085d000d85e28003606ba000d80028003603fa000d84d88003606b6000d8262800360766000d82d5800360cae000d82ed80036001e000d80bc8003603de000d83a48003606ae000d81b0800361786000d802f800360272000d809d8003616aa000d813b80036069e000d81a880036120a000d82f48003610e2000d80fc800360066000d837580036054a000d80068009606860025806680096092a0025824b800961066002580ea8009605220025857f80096007200258020800960cb60025841780096039a0025825e800960f9e00258070800960392042e8006c2f14001b035d0006c0014001b09b10006c0d6c001b04c50006c0ecc001b06570006c1d24001b03570006c07f4001b01f90006c16ac001b05db0006c017c001b0b550006c0d84001b00330006c1bac001b02a50006c003c001b01790006c07bc001b0bc30006c04e4001b06af0006c04ec001b07b90006c1ecc001b034f0006c0d44001b08710006c179c001b05c30006c1784001b0aeb0006c2874001b06cb0006c0d1c001b00910006c0754001b00630006c00a4001b001f0006c00e4001b00410006c0264001b002f0006c2844001b09910006c2d74001b011f0006c0dc4001b05f10006c1014001b000d0012c29bc004b0a6d0012c2aa4004b01df0012c08cc004b022f0012c18d4004b067b0012c11fc004b05c50012c009407510099815280266178a009981ae8026606b600998262802660766009982ed802660d5e009982f3802660bc20099857580266143a009983658026603f60099815380266013200ab8055802b6051600ad8001802b6137e00ad8277802b60a1600ad847f81afa000700030056c0a2c015b034f0056c0d44015b03b30056c1cb4015b06950056c142c015b04ad0056c0034015b00bb0208402ae054a00ab81ad802ae04ee00ab81a7802ae06a200ab8482802ae098a00ab81d9802ae178a00ab81ae802ae0bd200ab82ed802ae0cae00ab8575802ae143a00ab8365802ae069a00ab81a4802ae0c6200ab8112802ae0d1200ab832d802ae105e00ab80e6802ae097a00ab83e7802ae01c200ab80e4810ba0133034f004cc0d440133035b004cc1314013303b3004cc0d74013305c3004cc16ac01330353004cc0d3401330349004cc07f401330223004cc121c0133028b004cc002c013309bf004cc10440133050b004cc0da4013300bb004cc11fc1551006380ea8018e178a006381ae8018e000a006380fe8018e1362006381ad8018e098a006381d98018e0b560063832b8018e0bb6006380078018e02f2006380f78018e0e92006381ab8018e06c2006385e18018e00be0063809c8018e0276006383d98018e15d60063850e8018e0d96006381a68018e0692006381a28018e069e006381a88018e099a0063830d8018e0992006384388018e0bce0063857f8018e00860063835f8018e0aa6006383588018e020a006380058018e0dfe037c802fc2f1400bf035d002fc001400bf01fd002fc26c400bf035b002fc131400bf03b3002fc16ac00bf0657002fc176c00bf000f002fc05e400bf01ef002fc1d2400bf0357002fc0d8400bf0bc3002fc1ee400bf07b3002fc2d5400bf034f002fc0d4400bf074b002fc21c400bf01f9002fc2bac00bf0a1d002fc1b2c00bf034d002fc070c00bf0063002fc0e1400bf0259002fc0d1c00bf0017002fc033400bf0099002fc075400bf005f0055c175c015707870055c014c015700290055c007c015700410055c1acc015701050055c08ac015700ab0056c0ff4015b094f0056c2a04015b01bd0056c070407e900ab81ae802ae03fa00ab85e9802ae077600ab8128802ae03d600ab80c7802ae001600ab81f7802ae007a036e8031c2f1400c7035d0031c001400c701fd0031c26c400c7035b0031c131400c703b30031c16ac00c706570031c176c00c7000f0031c05e400c701ef0031c1d2400c703570031c0d8400c70bc30031c1ee400c707b30031c2d5400c7034f0031c0d4400c705e10031c21c400c701f90031c2bac00c70a1d0031c1b2c00c7034d0031c02b400c703430031c20cc00c70aff0031c00a400c7001f0031c00e400c700cd0031c075400c7005f0031c018c0157044f0055c0ff4015701e90055c2184015706eb0055c02ac01a300d1006fc00bc01bf0a11006fc264401bf0625006fc259c01bf011f006fc0dc401bf0a7f006fc101401bf000d006fc077c0b89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbc50006c0d74001b08710006c2bac001b0a1d0006c1b2c001b01fd0006c07ec001b034f0006c195c001b05ab0006c1784001b05db0006c0d44001b000f0006c05e4001b000d001ac0194006b0069001ac07fc006b0037001ac0184006b0035002fc03bc00bf00f9002fc0e1400bf0259002fc038c00bf0347002fc20ac00bf0235002fc0d0c00bf0a7d002fc20cc12e9003784d8800de06b600378262800de07660037832b800de0e92003781ab800de0bb6003782d5800de03f2003780f7800de03fa0037809e800de0f7e003784d6800de07ce003783c5800de0be200378347800de030e00378432800de031e07a2801ac0034006b02f1001ac2f14006b035d001ac0014006b0871001ac07ec006b) (ReplayFast.packedGroup 2 0x1ac2f14006b035d001ac0014006b0871001ac07e4006b01fd001ac0eec006b000f001ac0e84006b05f9001ac17ec006b0bd3001ac1c24092d000f80028003e1362000f81ad8003e098a000f85e28003e06ba000f84388003e0706000f84318003e015e000f80ca8003e0e1204968006c0014001b09b10006c0d6c001b04c50006c0ecc001b))))
def a15 : List (Nat × Nat) := [(1,0x1c08cba1c508e01e40a003c01c00c005202000e806402200e), (6,0x19741fc0f102080c003a011), (7,0x1bb4bf011007f03c41da0e0020807402200e), (18,0x1da8cba5f90e284b81fc0c105d82b809e04101f00c002200e), (26,0x5f808803f81e20ee0700340152084020807402200e), (27,0x65d0e283f81e20d006082bc102041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x782478001e000a000784d88001e06b6000782628001e0766000784388001e03f2000780fe8001e03f6000781538001e15d60007850e8001e09160007800b8001e001e00078003800d603ca003582f2800d6066200358197800d602ca003580b3800d608ca003584c5800d6074200358547800d601e6003583dc800d609ee00358014800d600ea00358022800d616aa0035817a800d60cda003580ef800d6006a003d824a800f607fa003d8150800f600e2003d82ce800f60c76003d857b800f61582003d8318800f603820562801ac2f14006b048f001ac0bd4006b04c5001ac0ecc006b035d001ac0cc4006b032f001ac2214006b098b001ac1794006b01e5001ac0d2c006b048b001ac0d1c006b01c3001ac04fc006b0497001ac25a4006b059d001ac18ec006b067d001ac0b84006b0af7051c4001e178a000781ae8001e06c2000780078001e02ee000780068001e0696000782458001e068e000781a18001e091e000780028001e1362000781ad8001e10e2000780fc8001e03f6000781538001e0386000785758001e143a000783d98001e006a0007824a8001e089e000781508001e03d200078003800f616aa003d827b800f6175e003d81d0800f60f32003d8448800f6094a003d82f5800f60b5a003d82fc800f6094e003d82fd800f6093a003d858c800f60a6e003d8014800f6003e003d801c800f6008a003d852b800f60de6003d80ea800f600b2003d8029800f60c76003d8017800f60c62003d811e800f6125e003d8145800f60ed6003d815782a92000f0aeb0003c2f14000f035d0003c0d84000f07b30003c05dc000f044f0003c07a4000f03470003c1254000f02a10003c122c000f03430003c07ec000f02a70003c070c000f0a1d0003c001c007b0029001ec01d4007b001f001ec00e4007b0071001ec1bcc007b0059001ec014c007b063b001ec060c007b0af7001ec270c007b0631001ec08f4007b092f001ec13fc007b042b001ec0a2c007b01dd001ec0abc007b0279001ec1014007b04b1001ec077c0879000781a38001e092a000785e28001e06ba000781b08001e02ee000782458001e002e000781a18001e098a000781d98001e03f6000785758001e143a000784508001e0c0e0007829e8001e17b6000785f98001e0a120007856c8001e0f72000784198001e07fa0007801e8001e03aa000782ce8001e0c76000780178001e1582000784e18001e0242000782578001e000e036a801ec2f14007b035d001ec0d84007b0a1d001ec07ec007b0b19001ec027c007b009d001ec005c007b08a1001ec0a84007b02a7001ec01c4007b007b001ec01f4007b0081001ec1bcc007b0785001ec197c007b03a9001ec2034007b0283001ec18c4007b041f001ec2bdc0c4900358007800d6178a003581ae800d6000a00358438800d6001a003581a5800d609160035800b800d6068e00358247800d61362003581ad800d6098a003581d9800d603f20035850e800d6006a003d8303800f6007a005f85aa8017e09ee005f85d78017e0742005f828981422007b0bc5001ec0d74007b0361001ec05dc007b07b3001ec0eec007b018f001ec0654007b07a3001ec00f4092d00358002800d603f2003585e2800d606ba003581b0800d6001e003580bb800d60f66003581dd800d600520035803a800d600820034801ec002c007b0189001ec2f14007b035d001ec0d84007b0177001ec0eec007b0193001ec0654007b01fd001ec070c007b0aeb001ec2874007b0607001ec1c24007b065d001ec12bc007b0bcf001ec27e4007b0bf3001ec06cc007b07ed001ec05a4007b09a9001ec0fb4007b08d1001ec0f84007b09c1001ec1acc007b047d001ec0684007b02d905554003e178a000f80068003e091e000f80028003e03f2000f81ae8003e0386000f80318003e05ea000f85b18003e178a000f80068003e091e000f80028003e00c6000f817a8003e0696000f82458003e06ba000f81b08003e068e000f80fc8003e03fa000f81538003e15d6000f850e8003e0f66000f8007800f600ea003d801e8017e092a005f81508017e00e2005f82ce8017e0c76005f833e8017e00be0091821f80246089e009180ba80246126a009181d08024610ba009181908024605ca009181e88206200c70623022c4017e178a005f81ae8017e06c2005f80fc8017e0386005f85758017e10c2005f842e8017e0742005f82fc8017e094e0bc6801ec003c007b0041001ec01d4007b0029001ec2f14007b035d001ec0d84007b07b3001ec0034007b048f001ec0014007b01f9001ec07f4007b01c3001ec00d4007b03bb001ec05d4007b0173001ec24d4007b03a1001ec2174007b0863001ec0c84007b018b001ec0bb4007b040b001ec1024007b03d1001ec0c1407ed00358006800d6069600358245800d6068e003585e2800d6091e00358002800d606ba00358153800d6143a003580f5800d6006a003d80ea800f60b3a003d83ee800f6092e003d8005800f607de003d801e8017e0aea005f80e68017e053a005f81498017e0826005f824e8017e0382005f82ee8017e14ea005f818b8017e05ea005f85aa80db2006b0347001ac0a9c006b0a1d001ac203c006b05f7001ac15d4006b048d001ac1f74092d000f85e28003e06ba000f81b08003e0f66000f80028003e10e2000f80068003e0696000f82458003e002e000f81a38003e091e000f84d88003e06b6000f82628003e0766000f80fd8003e143a000f83038003e00be000f8007800d6092a00358031800d60a7a003582ce800d60c76003585f9800d60a12003585e6800d610c603a08007c0014001f01f90007c2f14001f035d0007c00d4001f03bb0007c129c001f000f01d04018e001a006381a58018e0916006381a38018e178a006382478018e06ba006380028018e10e2006380fc8018e054e006385758018e143a006382278018e092a006381508018e00e2006385b08018e10ba006384308218a00bf035b002fc131400bf03b3002fc05d400bf0173002fc189c01e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x35d002cc0d8400b30007002cc018c00b301c3002cc07e400b3048f002cc0bd400b30b63002cc003c00b30495002cc0a8400b30a1d002cc0a9c00b30035002cc01d400b30071002cc075400b30041002cc066c00b301cf002cc26c400b3035b002cc09dc00b30871002cc07ec00b303a1002cc241400b3085d002cc0c8400b30861002cc103400b307a3002cc079c00b3003d002cc05bc00b304df002cc125c00b3000b002cc0a4400b305a1002cc20bc00b302bb025e400f6065a003d8230800f603d6003d824b800f605220574801ac0034006b034b001ac0d1c006b0005001ac2f14006b035d001ac0d84006b0007001ac018c006b01c3001ac07e4006b048f001ac0bd4006b0b63001ac003c006b0495001ac0d0c006b09b1001ac0d6c006b0871001ac07f4006b01fb001ac2874006b0035001ec17e4007b04a7001ec17ec007b0033001ec2c64007b0985001ec043c15e5003580e1800d6178a003581ae800d6000a003580fc800d6001a00358247800d605ea003585b1800d60696003581a3800d60686003584d8800d606b600358262800d610e2003580fd800d615d60035850e800d6074200358419800d610ba003581c1800d616320035840882732001f019b0007c07e4001f0bc50007c0d74001f01fd0007c070c001f0aeb0007c04ec001f0b310007c2eac001f0b1b0007c2174001f0bdf0007c0e84001f0175049a4001e178a000781ae8001e06c2000780068001e0696000781a38001e0686) (ReplayFast.packedGroup 0 0x2cc003400b3034b002cc0d1c00b30005002cc2f1400b3))))
def a16 : List (Nat × Nat) := [(3,0x7f03c41800ae02080c003a011), (7,0x3f81fa0f1072038019e0af054820408201d), (26,0x11007f03c41c00c002080c003a011), (30,0x2fc04b02000f107703a01a00af01800a403a011), (44,0x6af07f03c41c00c002080c003a011), (49,0x3f81f80e00600204082011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48f002cc184400b3077f002cc050c00b302e7002cc0d7400b30005002cc07e400b30871002cc07ec00b301fd002cc07fc00b30859002cc122c00b30017002cc01a400b30065002cc0d0c00b309b1002cc0d6c00b304c5002cc0ecc00b302a7002cc016400eb0041003ac011400eb0075004ec2ba4013b0bdf004ec07b4013b0433004ec0724013b066f004ec0be4013b018d004ec173c013b03a7004ec071c013b01eb02ba401d60c22007580a1801d605e2007580fe801d603b2007580bd801d6110a00758067801d6025600758199801d60dfa007580a6801d60ed20178802cc072c00b308bb002cc002c00b30143002cc2f1400b3035d002cc07f400b301fb002cc287400b30237002cc144c00b30607002cc12bc00b300f3002cc076400b30bcf002cc2fcc00b301b3002cc063400b307e1002cc1d3c00b303a7002cc0c4c00b3031503d140146178a005181ae80146000a0051843880146001a005181a58014609160051800b801460002005180348014600ca005181a380146091e005180fd80146143a0051802c80146092a0051803a8014608b2005184318014605d6005181d080146094a005182fc8014601220051824e801460072005180228014600a2009d85b6802761292009d80a68027605aa0a3c803ac003400eb034b003ac0d1c00eb048b003ac016400eb0495003ac2f1400eb035d003ac001400eb0871003ac005c00eb0001003ac01a400eb0065003ac0d0c00eb048f003ac07e400eb01fd003ac07ec00eb02a7003ac287400eb0075004ec16b4013b05f9004ec129c013b0091004ec00a4013b0039004ec0104013b0045004ec0144013b0a9b004ec1874013b0341004ec00c4013b0497004ec2dac013b01ed004ec2524013b02df004ec0534013b02d5051e402660f56009981878026613ce03d48018c0a44006309030018c2b24006306b10018c0ea40063003102c1402460c0e0091829e8142200eb000d003ac0d2c00eb0347003ac122c00eb0059003ac125400eb0005003ac000400eb0069003ac019400eb0bc5003ac123c00eb09b1003ac0d6c00eb035d003ac21c400eb01f9003ac07ec00eb01c3003ac0e8400eb0b77003ac217400eb0039003ac011400eb0051003ac0bac00eb0861003ac0c8400eb045f003ac103400eb07a3003ac067c00eb0597003ac252400eb0599054740166178a005981ae80166000a0059843880166002e005980fd8016603fa005980008016603fe0059803280166001a005981a580166068e005981a180166091e005984d88016606b6005980fc80166054e0059850e8016603960059845d80166000e005980148016600820059802280166014e00598481801660f2a0059830e801660682005983588016600b200758007801d610c6007581d0801d6112200758252801d60bd6007582d6801d60bf6007583d7801d6093a00758568801d60b36007585b6801d6014a00758219801d60e420075814080ea200b30871002cc005c00b309b1002cc287400b3085d002cc281400b303a1002cc02bc00b3010f002cc129400b305eb002cc16b400b306eb002cc127400b3059b002cc14dc00b300a5002cc10cc00b30721002cc0a040751000f80a18003e05ce000f81908003e16fa000f80c58003e081a000f84ee8003e0f46000f84cc82d9a000f0bc50003c0d74000f01fb0003c070c000f0b770003c17ec0e1100018006800060696000181a380006178a0001824780006000a000184d88000606b6000181ae8000610e2000180fc8000603fa000180fd80006054e0001850e8000606c200018003800060336000180078000602ee0001843b800060002005985aa8016609ee005985d7801660742005982fc80166094e005982fd8016616be0059824a8016605420059858c8016600ea0059801c8016600820059803880166007a005980ea8016603d20059802f80166092e00598148801660cb60059821780166039a005980e481f3a00030bc50000c0d74000301fd0000c0d840003019b0000c05dc000308770000c0d1c000302a70000c070c00030aeb0000c2874000300350000c1254000302a10000c000400b30075002cc00e400b30041002cc01c400b3003d002cc075400b301e9002cc218400b3005f002cc125c00b30291002cc196c00b300590048c10bc012301cd0048c129c012301c903e74017e06ba005f80fe8017e027206c2802cc09dc00b30905002cc07a400b302a1002cc2f1400b3035d002cc07ec00b302a7002cc002c00b30291002cc196c00b305a1002cc20bc00b3042f002cc073400b302bb002cc12f400b301c9002cc079c00b307cf002cc0f3c07b5000181a38000615d6000180e180006178a000181ae8000606c2000180bb80006006a0001824a8000603fa000180cd8000610ee000181a180006098a000181d980006143a00018000801660d8a0059841980166094e005982fd8016616f60059856c8016615ee0059809c80166138609388000c0d1c00030aeb0000c070c00030bc50000c0d74000303610000c05dc000300350000c1254000302a10000c07f40003019b0000c21dc000303430000c07ec000302a70000c2874000305790000c2c64000305130000c2284000306070000c027400030bcf0000c2fcc000306af0000c1ee400030ad90000c04e4000304970000c002c000304af0000c270c00030001002cc2bdc00b30991002cc0cf400b30625002cc03cc00b309d9002cc18f400b30a890038400d603fa003580cd800d610ee0035809d800d616620035858d82f7a001f0bc50007c0d74001f03610007c001c001f019b0007c073c001f000d0007c0d2c001f03470007c123c001f00050007c07e4001f01fd0007c0a9c001f01c30007c2874001f00630007c0bd4001f0b630007c003c006b0495001ac0a84006b0035002cc01d400b30039002cc010400b30071002cc075400b30059002fc17e400bf04a7002fc0ec400bf06af002fc00f400bf04df002fc07a400bf0497002fc0a4400bf065b002fc10bc00bf01cd002fc07240f9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b8303800ee01e6003b80ec800ee179e003b85f9800ee1356003b8312800ee00760075824b801d60282007580ca801d616d60075804c827b200770017001dc002c0077080d001dc12bc00770631001dc147400770471001dc00ec00eb0021003ac078400eb0713052a4016600a2005985e28016606ba005980028016610e2005980068016606960059824580166002e005980008016600ca005981a380166068600598247801661362005981ad80166054e0059850e80166039600598308801661176005983128016600160059838a8016600b200758419801d60d62007582fd801d60682007584d98187200b3000d002cc0d2c00b30347002cc000400b301cb002cc22ec00b30051002cc2f1400b3) (ReplayFast.packedGroup 2 0x3b81d0800ee09ee003b8006800ee0696003b81a3800ee0686003b8002800ee1362003b81ad800ee1066003b80fc800ee0002003b85e2800ee091e003b8437800ee06ba003b8438800ee03f6003b80fe800ee03fe003b842c800ee002e003b8178800ee00ca003b8262800ee0766003b80e1800ee143a003b8580800ee0a26))))
def a17 : List (Nat × Nat) := [(0,0x3f81e20c002080c003a011), (3,0x3b517e02200e0060813c082030016807402200e), (7,0x2000fe07e83e41e20e406283041760a9), (24,0xafc12c094047007803801800bc05a0290100074022004), (26,0x38a10007e83c41a00cf05782a4138090), (29,0x6af08803f81fa0f1072038408203001780a403a011), (40,0xfe07883901c00ae02080c003a011), (44,0x1fc0fd078839015c0a902080c003a011), (47,0x3c41dc0be05d82bc15a03a), (72,0xd5c1c5088013c060029010007402200e), (76,0x2000fd07783b01d20e405e02ec1600ad)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0014c17ac005305ad0014c17e4005304a70014c17ec005301bf0014c2f04005301290014c1c5c005309b30014c1894005300cf0014c21d4005300290015c00ac00770289001dc22b400770543001dc22bc00770a7901ca4007e001a001f81a58007e068e001f81a18007e178a001f82478007e0002001f800b8007e029e001f81788007e027a001f80038007e0666001f83188007e0516001f80f18007e06ba001f80fe8007e0f7e001f846a8007e092e001f80058007e000a001f80348007e00ca001f84d88007e06b6001f82628007e0766001f84388007e03f2001f80fd8007e054e001f850e8007e0742001f82668007e1066001f827b8007e1346001f80528007e003e003b8014800ee0056003b8485800ee0f2e003b8208800ee06e6003b80e0800ee0566003b81bb800ee0902003b8310800ee0072003b846f800ee05d60864801cc11f4007301a1001cc0b641145001f85e28007e06ba001f80fd8007e0386001f85808007e179e01288003c0034000f034b0003c0d1c000f00170003c2f14000f035d0003c07f4000f048f0003c0004000f07bf0003c2354000f04970003c053c000f013d0003c0014000f08710003c07ec000f01ff0003c0194000f03430003c26c4000f035b0003c07bc000f02a70003c2874000f0ba50003c17e4000f04a70003c17ec000f068b0003c2afc000f0b990003c21ec000f01b90003c1e64000f06250003c001c003f09b3000fc2994003f002b000fc1874003f096d000fc0d040d61001780028005e0002001780328005e001a001781a58005e068e001784d88005e06b6001782628005e07660017813b8005e178a001781ae8005e10e2001780fc8005e03fa001780fd8005e143a001782458005e002e001f800f800e603ca003982f2800e6066200398197800e611ee003984c5800e6151e00398266800e6120a00398079800e6110a003980a0800e6028600398022800e6092e0039841281252003f0bc5000fc0d74003f0005000fc21c4003f000d000fc0d2c003f048b000fc005c003f01fb000fc07f4003f0001000fc07fc003f0069000fc0194003f0347000fc0d0c003f048f000fc07e4003f02a7000fc2874003f0051000fc00ec003f0059000fc1254003f009d000fc16b4003f05f9000fc129c003f05fb000fc0244003f0179000fc00a4003f001f001cc00ac007300390020c0104014f00450053c041c014f0a9b0053c1894014f061d0053c20dc014f03410053c1ac4014f00310053c033c014f04970053c263c014f01410053c2104014f01970053c0c9c014f07e30053c23cc074d009d8006802760696009d81a38027600b2009d824a80276178a009d81ae80276000a009d843880276002e009d80008027600d2009d8032802760686009d8247802761362009d81ad80276098a009d81d98027603f2009d8153802760742009d8266802760e96009d84198027609ee009d843280276013a00a780228029e0d2200a780528029e014e00ab80d7802ae0b5e00ab8547802ae076a00ab83a2802ae0a8200ab801f80ea2014f002b0053c007c014f0bc50053c0d74014f01fb0053c07f4014f01ff0053c0d0c014f02a70053c070c014f0a1d0053c05e4014f099d0053c041c014f090d0053c1f8c014f09090053c18c4014f09a50053c107c014f090b0053c21d4090100a581ad80296098a00a581d98029603fa00a580fd8029602c600a580b0802960c2600a5837e80296126200a5844280296025600ce804ec0014013b03a1004ec13dc013b0865004ec0034013b034b004ec0d1c013b0343004ec26c4013b035b004ec20cc013b0bc5004ec0d74013b0871004ec07ec013b01fd004ec0004013b01ff004ec01a4013b0065004ec1314013b03b3004ec07e4013b02a7004ec070c013b0a1d004ec2c04013b0513004ec181c013b08a1004ec0764013b0bcf004ec2fcc013b099d004ec1f5c013b090d004ec24241341005985e28016606ba005980028016610e20059800b801660002005980348016600ca00598006801660696005981a3801660686005982478016603f2005980fe80166054e0059850e80166039600598308801661176005983128016600160059838a8016600b2009d82d6802760bf2009d8253802760bf6009d80bc80276046e009d84d9802760fe2009d830e8027603da009d81a0802760d62009d80678027612ea009d80f082dba00b3000d002cc0d2c00b30347002cc0d0c00b30001002cc2f1400b3048f002cc184400b30625002cc050c00b302e7002cc0d7400b30005002cc21c400b301fb002cc07f400b301ff002cc01a400b30065002cc26c400b3035b002cc131400b30355002cc07e400b302a7002cc070c00b30a1d002cc0e8400b30833002cc13dc00b30865002cc20c400b3018b002cc277400b30179002cc267400b30617002cc1f8c00b30909002cc2b7400b3008904d0400ee00a2003b85e2800ee06ba003b8002800ee10e2003b8006800ee0696003b8245800ee002e003b80fd800ee03fa003b8000800ee03fe003b8034800ee068e003b81a1800ee03f2003b8153800ee15d6003b850e800ee10b2003b802c800ee092a003b801d802760b5a009d82fc802760bf6009d84c7802760122009d849a802761386009d831880276003e009d801c802761356009d827f8027609ea009d8067802760c3a009d81a081ac200770005001dc07e400770001001dc2f140077000d001dc123c0077086f001dc0d7400770871001dc07ec007701fd001dc07fc00770859001dc005c007702f1001dc01a400770065001dc0d2c00770347001dc0d0c007709b1001dc0d6c007702a7001dc2874007704cd001dc187400770341001dc00ec013b0029004ec00e4013b0041004ec0114013b009d0052c125c014b01410052c0654014b00750052c0264014b01ed0052c0e9c014b05410052c05ec014b01cd0052c103c0b81009d8148802760062009d8569802760116079c803ac0bc400eb0141003ac065400eb0869003ac170400eb02c7003ac0b340d69) (ReplayFast.packedGroup 3 0x180f78000603fa000180fd80006054e000180068000606960001824780006068e000181a1800060002000780348001e03fe000781788001e002e0007809e8001e029e000780038002e0bca000b81988002e065e000b80b28002e02ce000b84c58002e174a000b84988002e110a000b81998002e0c62000b80678002e10da000b840d8002e0d6e07f68003c2f14000f000d0003c123c000f00010003c005c000f014f0003c04f4000f02f10003c0014000f00690003c0194000f034b0003c0d1c000f03430003c26c4000f035b0003c1314000f03b30003c0d74000f08710003c07f4000f02a70003c070c000f0a1d0003c1efc000f08d50003c125c000f000b0003c001c003f0333000fc18c4003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x585e28001606ba000580fd80016100a000582d5800160766000585c480016098a0005802d80d6a00030bc50000c0d74000301fd0000c0014000301f90000c0004000f01d10003c01ac000f0b650003c012c000f004d0003c013c000f03610003c119403ad00018002800061362000181ad80006098a000181d980006178a000181ae8000610e2) (ReplayFast.packedGroup 0 0x1615d60005831b800160686000581a3800160696))))
def a18 : List (Nat × Nat) := [(0,0xfe078810403a011), (2,0x3f81f00e006a820009e04101800bc03a010), (28,0x1c508003f41c20db05f02f017609a), (58,0x2000fd07883b81c80cc06283041760ad)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x743000bc208c002f0425000bc108c002f0a45000bc1524002f041d000bc0afc002f02c3000bc156c002f0397000bc2d64002f0457000bc1574002f02b705c64002e15d6000b850e8002e178a000b81ae8002e0d96000b81a68002e0692000b81a28002e0002000b831b8002e0686000b81c58002e06be000b81958002e0102000b854d8002e0c36000b80028002e034a000b81b08002e02ee000b83d98002e068e000b81a58002e069e000b81a88002e070a000b82948002e0682000b80fe8002e098a000b84468002e1116000b83a58002e0766000b813a8002e0b56000b82f08002e0bb6000b82f48002e0e92000b83dc8002e1046000b85478002e1486000b84b48002e0ab6000b81c48002e1322000b80d58002e08c2000b82f88002e070e000b80c38002e0d22037a8002c2f14000b035d0002c0d84000b07b30002c0d7c000b0aeb0002c0004000b06370002c0d0c000b03470002c0d2c000b034f0002c0d44000b03a10002c2874000b06cb0002c0e14000b01fd0002c07ec000b001f0002c0014001709b10005c2174001708630005c08440017035b0005c2184001708110005c0c84001704c50005c27240017020f0005c1034001703550005c0ecc001700850005c1e8c001705ab0005c176c001705f10005c1bd4001709af0005c0ec4001700130005c0e0400170ad70005c081400170a4b01e14001615d60005850e80016178a000581ae800160d96000581a68001600020005831b800160686000581c58001606c2000581af80016068e000581a580016069e000581a880016070a000581a480016068a000580fd80016054e000580028002e0076000b82ec8002e0a76000b802d8002e0422000b81ad8002e0432000b80608002e098a000b81d98002e148e000b82d58002e0bb6000b82e38002e0ab6000b83d38002e0d66000b84ea8002e0a02000b80698002e01ba000b80e08002e00da000b814c81c3a000b001f0002c2bac000b0a1d0002c2f14000b035d0002c1b2c000b034d0002c0004000b06370002c0d0c000b038b0002c0d7c000b03470002c0d2c000b01fd0002c002c000b05d90002c016c000b00170002c0bf4000b0ae100024002e178a000b81ae8002e06c2000b81af8002e15d6000b850e8002e0d96000b80008002e0c6e000b81a18002e068e000b81c28002e0696000b81a68002e0692000b81a28002e0656000b80038002e01ba000b80858002e098a000b81ad8002e01ce000b80208002e1012000b828f8002e001600458064801161022004585c1801160846004584e38011612ae055a8020c2f140083035d0020c0d7c00830aeb0020c0004008306370020c0d0c008303470020c0d2c008300070020c13140083035b0020c039c00830a1d0020c1b2c0083034d0020c0d24008303450020c153c0083061b0020c0cac0083010b0020c01e40083034f0020c0d44008302a70020c170c0083051b0020c108c008301f50020c0104008b07430022c0a14008b02890022c2444008b046f0022c077c008b02010022c064c07a50041850e8010606560041808580106178a004181ae8010606be004185758010600020041831b801060686004181a38010606960041800380106098a004181ad8010601ce004181a78010606a2004182e1801060a36004182128010603e2004182f4801060bc200418260801060f6200418040801060d96004181a680106069200418005801060b4600418278801060dae0386800fc2bac003f0a1d000fc2f14003f035d000fc1b2c003f034d000fc0004003f0637000fc0d0c003f038b000fc0d84003f035f000fc0d1c003f0385000fc0d2c003f0349000fc0d14003f02a7000fc07e4003f001f0020c10040083003b0020c1764008300530020c14ec0083005b0020c15ac008302110020c0d6c008304c50020c0ecc00830a470020c16ac008305db0020c156c008307a70020c1e94008306b30020c048c0a01003b85e2800ee06ba003b81af800ee03f6003b8153800ee143a003b8195800ee000e003b806e800ee01fe003b8085800ee098a003b81ad800ee06b2003b8015800ee0a3e003b8060800ee0192003b85cb800ee0bfe0ace8015c0d3c005703510015c07ec005705e90015c170c00570acd0015c171c005700c104ea400a615d60029831b800a60686002981a3800a60696002985e2800a606ba002980fd800a6143a00298402800a6166605aa800fc07e4003f0aeb000fc2874003f0bc5000fc0d74003f06cb000fc0d34003f0001000fc18dc003f0343000fc0e2c003f035f000fc0d1c003f034b000fc0d3c003f0351000fc0d24003f0345000fc07ec003f01a3000fc0014003f0017000fc0cac003f0007000fc0374003f04c5000fc0d6c003f000b000fc0d8c003f0993000fc2024003f05c7000fc0324003f09d5000fc02fc1541000b85e28002e06ba000b81af8002e15d6000b80008002e0c6e000b81a18002e068e000b81a58002e143a000b83658002e069a000b81a48002e068a000b80fd8002e0a0a000b84478002e0c36000b80058007e0b7e001f84118007e171205e0800bc2bac002f0a1d000bc2f14002f035d000bc1b2c002f034d000bc0004002f0637000bc0d0c002f038b000bc0d84002f0347000bc0e14002f034b000bc070c002f05d9000bc14ec002f005b000bc2f1c002f035b000bc176c002f04c501d94002e0002000b85e28002e06ba000b81af8002e000a000b81b08002e15d6000b831b8002e0686000b81a38002e0696000b81a78002e06a2000b850e8002e0d96000b81c28002e0a52000b81a08002e03de000b81a68002e0692000b81a28002e0386000b81958002e01e2000b80038002e098a000b81ad8002e06c6000b80738002e00160017830c8005e001a001781c68005e178e001784de8176a001b03630006c0a94001b035b0006c2f14001b035d0006c0d7c001b01fb0006c0a9c001b0a510006c03b4001b0479028d4002e06c2000b81af8002e069e000b81a88002e14fa0ab48003c2f14000f035d0003c0ecc1715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3610020c05dc008306370020c0d0c008303470020c0e140083034b0020c14a4008303410020c0a9c008305ab0020c1784008305db0020c17a4008307b90020c2b64008300170020c007c008307430020c0a1c008302890020c24440083056d0020c077c008306190020c101400830b590020c07740083056702ad4007e0b46001f83298007e09b2001f81c38007e027e0388800bc2bac002f0637000bc0d0c002f0347000bc0d2c002f0bc5000bc0d74002f05c3000bc17a4002f05e1000bc0d7c002f00e7000bc2874002f032b000bc042c002f04c1000bc1b2c002f034d000bc0d24002f0345000bc0204002f0a9b000bc186c002f0361000bc0d3c002f0351000bc07ec002f04c9000bc12d4002f) (ReplayFast.packedGroup 2 0x11603b60045822d8011610fe004580fa8108a00830a1d0020c0cac0083010b0020c2f140083035d0020c0d7c008304c10020c1ec4008300e70020c2bac008306cb0020c0d34008303490020c0d14008300810020c2a6c0083061b0020c01ec008300770020c01e4008301a50020c07dc0083))))
def a19 : List (Nat × Nat) := [(2,0xfe07883901c00c0057010406001d), (3,0x70232e838018008002080f806001d), (5,0x3b503f81fa0f1072030015c08002080f806001d), (6,0x3b59abc2f00fe07c0380180080037010406e01d), (11,0xe046b0080038418008003f81f008203e01800bc03a010), (15,0x3ab1c0cbf45d12aa04b81e20b1037019009e04101f00c005e004), (20,0x16007e03801aa080027810403a010), (21,0x1ac0cba1c50bf05801fc0e407002000fe07d02780f804001d), (29,0x19741fc0fc072038018008002080f806001d), (32,0xd600fd07883901c20c004001fc08203e01800bc03a010), (34,0x35885f82000fd06a831417608003f81b809e03e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83488002e0752000b801f812f2001300050004c2bac00130a1d0004c2f140013035d0004c1b2c0013034d0004c0004001306370004c0d0c0013038b0004c0d84001307b30004c0d1c001303850004c0d2c001303490004c0d14001302a70004c070c001300090005c002c009701d50025c1764009700530025c14ec0097005b0025c0b54009701830025c0d6c009702190025c13140097088d0025c0ecc009705ab0025c1784009705db0025c0414009702050025c1d6c009702a30025c01b4009700790025c01dc0097007d0025c03c4009700ff0025c0064009702170025c0b940097056b0025c1e94009701230025c26ec00970ac10025c1e04009706a30025c06d4009706cd0025c1edc1459001980fd80066058a0019839c800660a160019806180066097204108005c002400170bc50005c0d74001703610005c0014001701770005c2bac00170a1d0005c1b2c0017034d0005c0004001706370005c0d0c0017038b0005c0d7c001703470005c0d2c001703490005c0d14001701fd0005c07ec0017032b0005c042c0017000b000cc0d6c00330359000cc039c003304f9000cc012c0033004d000cc20240033004f000cc006400a3055b0028c291400a3008b0028c02240d41001985e28006606ba001981b08006615d60019831b800660686001981a3800660696001981af80066143a001981958006602160019807380066009e001983dc8006601fe00198040800660d96001981a6800660692001981a28006603f6001981538006600a20019808f80066024e00198202800660aba001980ef8006614fa0019800c801660c96005982ff801660b6e04248028c0d8400a3035f0028c013c00a307b90028c260400a30a0d050b4013e03fa004f80fd8013e02c6004f80b08285a009b0a1d0026c0cac009b010b0026c2f14009b035d0026c0d7c009b04c10026c1ec4009b00e70026c2bac009b06cb0026c0d34009b03490026c0d14009b00810026c2a6c009b061b0026c01ec009b00770026c01e4009b03610026c05dc009b06370026c0d0c009b03470026c0d2c009b05290026c0d04009b02a70026c16ac009b07b90026c013c009b004d0028c1d0c00a302870028c0a2400a309110028c15b400a301df0028c186400a304050028c2d6400a301dd0028c159c0ab5004f85758013e0c6e004f81a18013e068e004f81a58013e178a004f81ae8013e0b86004f82f08013e06be004f80738013e143a004f83658013e069a004f81a48013e068a004f81958013e0102004f854d8013e0c36004f80858013e00f6004f81b08013e069e004f81a88013e0a52004f81a08013e0992004f825a8013e0ee2004f83a18013e1046004f82128013e0562004f85228013e0842004f82ad8013e16b206188025c2f140097035d0025c0d7c00970a1d0025c0cac0097010b0025c039c009703590025c13e4009700ff0025c03c4009701fd0025c07ec009702a70025c06a4009703630025c0a940097004b0027c0444009f00eb0027c12ec009f00bd0027c03d4102d004b80d48012e06c6004b81528012e143a004b81958012e0216004b85e28012e06ba004b81af8012e0982004b83d88012e01ce004b85758012e0d96004b81a68012e0692004b81a28012e0102004b854d8012e0c36004b80788012e06c2004b831b8012e0686004b81a38012e0696004b81a78012e06a2004b81c28012e0a52004b81a08012e054e004b82d58012e0bb6004b82f48012e0b86004b850a8012e071a004b80258013e009a004f83a18013e1532004f83248013e0ab6004f830c8013e02aa002e8026c2bac009b06370026c0d0c009b03470026c0d2c009b0bc50026c0d74009b05e90026c1784009b0a1d0026c0cac009b00810026c0d84009b035f0026c1b2c009b034d0026c0d24009b03450026c168c009b0a450026c194c009b001f0026c1364009b055b0026c0e1c009b0b7f01c44012e058a004b82608012e0992004b825a8012e0b96054c8005c2bac00170a1d0005c2f140017035d0005c1b2c0017034d0005c0d24001703450005c0d7c0017032b0005c020400170a9b0005c186c001703610005c0004001706370005c0d0c001703470005c0d2c0017034f0005c0d44001703850005c14a4001703410005c07f4001702770005c13140017088d0005c222c001709050005c0ecc001705ab0005c1784001705db0005c17a4001708230005c2a3c0017041d0005c25a400170a450005c0e240017055b0005c06ac001703870005c1d14001706910005c0ea40017003f025e40026178a000981ae8002606c2000980028002602ee0009857580026143a0009836580026069a00098000800260c6e000981a1800260716000983d980026068e000981a580026069e000981c2800260692000981a28002603fa00098153800260386000980d2800260082000980058002603aa000982ec8002600a60009829d8002600b60009816a8002603060009857b8002606b60009810b800260d2e000981de80026040a0009826280026111a00098152800260f4a000981d98002600da0009808d800260bc2000982ed8002600f2000983598002607ea000980e0800260242000984a8800261502000981b5800260012020a8020c06940083085f0020c2184008303210020c113c008302ed01f24002e178a000b81ae8002e03fa000b85758002e143a000b83658002e0002000b831b8002e0686000b81a38002e070a000b81af8002e000a000b80d28002e0656000b80858002e0016004181ad80106069a004181c58010601ce004180208012e008a004b81a48012e068a004b84048012e0102004b854d8012e05ea004b81b08012e0a52004b81a08012e03f6004b81b18012e0096004d830c8013615ee004d82ad80136148a004d8045801360112069c8025c2f140097035d0025c0d7c0097035b0025c039c00970a1d0025c0cac00970aeb0025c1b2c009700010025c18dc009703430025c0d1c009703850025c0d2c009702a70025c29f400970a7b0025c29440785) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xaeb0002c2874000b06cb0002c0004000b06370002c0d0c000b03470002c0e14000b034b0002c14a4000b03410002c2eb4000b01ef0002c0d34000b038b0002c0014001301770004c0024007f01f9001fc26c4007f0bc3001fc0d6c007f04c5001fc0ecc007f05ab001fc176c007f07b9001fc00fc009701d50025c1764009700530025c14ec009702d50025c011c009708650025c0b940097056b0025c1e94009701230025c26ec00970ac10025c1e04009706a30025c0ff4009706cd03db4011e0d660047816a8011e05ea0047834b8011e0f4a0047808d8011e07ea004780908011e0c2a004780b58011e02e20047848b8011e07360047818d8011e063e0148801fc2f14007f035d001fc0d7c007f0aeb001fc0004007f0637001fc0d0c007f0347001fc0d2c007f034f001fc0d44007f0a1d001fc1b2c007f034d001fc0e2c007f035b001fc1314007f03b3001fc17a4007f0a8f001fc0d24007f0345001fc081c007f061b001fc080c007f05e1001fc208c007f0361001fc16ac007f07b9001fc176c007f088d001fc084c007f0177001fc0e14007f01fd001fc0a9c007f000b001fc011c007f0081001fc01c4007f0299001fc0a94007f02a1001fc0a8c007f0217001fc0824007f055b001fc0104007f04b7001fc04fc007f03bb001fc0864007f016d001fc082c007f057101b84002e0686000b81a38002e0696000b81a78002e06a2000b820e8002e12d2000b81c48002e17a6000b81c38002e0e8a) (ReplayFast.packedGroup 0 0xb0bc50002c0d74000b03610002c1ecc000b))))
def a20 : List (Nat × Nat) := [(2,0x7f03c41c80c0057010406001d), (5,0x76a2fd1744aa812e08003c41dc0d40680314108072037019009e03e01800bc01c004), (12,0x1ac0cba1c50be05e023811804001f40f203c0100074032014), (32,0x3f41f20f107703841a00c005d82b8120030), (35,0x1fa0ee07203781a80d006782f81760b704f8210074036), (39,0x1ac4cba1c50bf035410007f03e81b809e03e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c30029c178400a700770029c01e400a703610029c0d7c00a7034f0029c0d4400a703850029c14a400a703410029c07ec00a701c30029c132400a704b50029c1d0c00a70a890029c186400a701570029c041400a7055b0029c1d6c00a70a2f051640146143a005181508014600da005180858014609820051803f80146074200518262801460e960051825a8014609b600518212801460846005184fd8014613fa04bc8026c2bac009b06370026c2874009b0bc50026c0d74009b06cb0026c0d34009b03490026c0e24009b03610026c0d0c009b03470026c0d2c009b05db0026c1abc009b05ab0026c1ee4009b05e10026c01fc009b007d0026c01dc009b00790026c0e1c009b02a10026c0d7c009b03450026c0a9c009b035b0026c2234009b003f0026c2d64009b09910026c1574009b05f10026c29bc1529003f8575800fe06b6003f8446800fe0c6e003f850e800fe178a003f81ae800fe0d96003f81a6800fe0692003f8344800fe0712003f81c3800fe0542003f81a2800fe054e003f80e1800fe040a003f83ad800fe145e0a2c8004c001400130bc50004c0d74001303610004c0d7c00130aeb0004c2874001306cb0004c0004001306370004c0d0c001303470004c0e140013034b0004c14a4001303410004c0d34001303490004c0d14001301fb0004c0a9c001301c30004c00ec00130009001fc0754007f003f0026c013400a303b30028c14bc00a305310028c202400a3051f0028c131400a3035b0028c0d6400a300570028c017400a300c10028c0e3400a306190028c2e5400a300790028c020400a300dd0028c03fc00a302430028c111400a300290028c2e5c00a305ff0028c0d8c00a307a70028c2e4400a30a030028c0b9400a3056b0028c100c00a3011d0028c216c00a309bb03d240136007e004d85e28013615d6004d850e8013606ba004d8365801360002004d831b801360686004d81a380136070a004d80028013606c2004d83d9801360696004d801d801360012004d80ea8013600be004d81af801360a52004d81a080136069a004d81a480136068a004d8153801360386004d82d5801360bb6004d8357801360f8e004d81c3801360542004d80368013600fa004d803f8013601ba004d8515801360096004d802b8013600ba004d81c6801360c32004d816a801361752004d83d3801360806004d808e8013605c6004d828080136103e004d80998185200970aeb0025c18dc009703430025c0d1c0097034b0025c170c0097034f0025c0d4400970a1d0025c08440097035b0025c0864009705c70025c1bd4009704c50398400fe178a003f81ae800fe15d6003f8000800fe0c6e003f81a1800fe068e003f81a5800fe143a003f8365800fe070a003f81b0800fe000a003f801d800fe0012003f81af800fe0a52003f81a0800fe069a003f81a4800fe068a003f80fd800fe054e003f80e1800fe007e004b81d98012e0a5e004b828f8012e098a004b81ad8012e00ae004b802e8012e0192004b81c68012e0c32004b85ca8012e01ba004b85cb8012e0b4a004b85c88012e17260bc6801fc2f14007f0aeb001fc2874007f035d001fc1b2c007f0001001fc18dc007f0343001fc0d1c007f0385001fc0014007f0361001fc1ecc007f034b001fc00ec007f0009001fc0754007f005f001fc14a4007f0341001fc0d34007f0349001fc0d14007f02a7001fc070c007f05ab001fc176c007f06af001fc1f1c007f0387001fc0a84007f006d001fc01f4007f007f001fc28ac007f003f0025c015c0097005d0025c0e3400970bc7030c400fe054e003f850e800fe178a003f81ae800fe15d6003f8000800fe0c6e003f81a1800fe068e003f81a5800fe0d96003f81c2800fe06c2003f8002800fe0076003f81a6800fe0692003f82ed800fe0012003f80ea800fe0d5e003f83e3800fe070e003f8150800fe00da003f806e800fe00fe003f82e1800fe0f66003f802f800fe0712003f81af800fe069e003f81a8800fe03f6003f8108800fe06b6003f82e3800fe0dea003f8262800fe12fa003f8302800fe042e003f84088083a0077034f001dc0d44007703a1001dc07f4007701f9001dc26c40077085d001dc218c0077035b001dc1314007703b3001dc16ac007705db001940026000a000985e28002606ba000981b08002606be0009857580026143a000983658002600020009831b800260686000981a380026070a000981a5800260a52000981a080026069a000981a480026068a000980fe8002603f60009819580026000e0009801d8002601ba000982628002606b600098004800fe1012003f828f800fe0192003f85cb800fe1722003f82d2800fe1726003f801f8012e03460032801fc2874007f0bc5001fc0d74007f035f001fc07ec007f032b001fc0374007f051f001fc2e5c007f00c9001fc0d1c007f034b001fc001c007f04c5001fc153c007f010b001fc01ec007f0361001fc2bac007f06cb001fc0e14007f034d001fc0d24007f0345001fc07f4007f01c3001fc2e24007f0363001fc2a7c007f009f001fc27cc007f087d001fc022c007f038d001fc152c007f0bc7030c40026143a00098195800260216000985e28002606ba000981af8002615d600098000800260c6e000981a180026068e000981a580026000e000982628002606b600098260800260f62000980788002600fe0009801d80026000a000981b080026069e000981a8800260d96000981c28002603fa000982d5800260bb6000982f4800260b86000981cf800260a360009821280026084600098004800fe034600328004c2f140013035d0004c0d7c001304c50004c0d6c001307b10004c0e7c001300050004c0d84001306af0004c1ecc00130aeb0004c0004001306370004c0d0c001303470004c0d2c0013034f0004c0d4400130a1d0004c1b2c001303850004c0d34001303490004c0a9c0013000d0004c0d8c0013038d0004c03a4001301530004c19940013005f0004c1f1c001302c30004c0b04001303890004c1a240859) (ReplayFast.packedGroup 3 0x5c3002cc17a400b305e1002cc0a9c00b30a1d002cc1b2c00b3034d002cc0d2400b30387002cc0a8400b3006d002cc0d8400b3035f002cc0d3c00b30351002cc0d1400b30051002cc0d8c00b30059002dc2d6400b7055d002dc191c00b70743054a4016615d60059850e80166178a005981ae801660d96005981a68016606920059831b80166070e005981a180166068e005981a580166068a005980fd801660386005982ad801660eb60059838c801661586050a8029c2bac00a70a1d0029c2f1400a7035d0029c1b2c00a7034d0029c0d2400a703450029c18dc00a703870029c0a8400a702a70029c01fc00a7007d0029c28ac00a7061b0029c1a2400a703890029c0d0c00a703470029c0d2c00a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d81a380136070a004d81a5801360a52004d81a080136068a004d80fe801360b56004d82ed801360f72004d80198013615b2004d809c801360712004d8344801361456004d830d80136009a0059802c8016e03aa005b802b8016e00ba005b81c68016e008e0618802cc2bac00b30637002cc0d0c00b30347002cc0d2c00b30bc5002cc0d7400b3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4d8000801360c6e004d80e18013606c2004d80048013602ee004d800280136034a004d801a80136070e004d81508013600da004d803f8013600fa004d83d9801360686) (ReplayFast.packedGroup 0 0x4d815380136143a004d857580136178a004d81ae801360d96004d81a6801360692))))))
def a21 : List (Nat × Nat) := [(4,0x7f03c41c80e0060010406001d), (29,0x197438a0fe07883901c00cf05d82bc102041), (31,0x25812808e04601fc0ac05402600fc0410180074020004), (37,0x1ac038a16007f03f01c008003f013c082010), (38,0xd600fe07e83c41c80c0040010406001d), (40,0x1da8d5e0c004001fc0c8054027810407c03c01800b4052024), (41,0x3811ac02820f107703841800af05602a00fe04101f00c003a010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3790010c013c004306a10010c111c004305650010c07040e55001d800480076000a001d85e28007606ba001d81b0800760f66001d857580076143a001d8365800760002001d831b800760686001d81a380076070a001d81a580076069a001d81a480076068a001d80fd80076054e001d80e1800760bb6001d835780076003a00218010800fe03aa003f802b800fe00ba003f802f800fe0f8e003f81c6800fe0aba003f81c4800fe070e003f8596800fe172a003f82ad800fe0eb6003f803b800fe144a003f85618142a0043001d0010c2f140043035d0010c2bac004300010010c18dc004303430010c0d1c0043034b0010c176c004305e10010c16ac0043004d0010c0d84004300090010c05dc004300050010c1ecc0043035f0010c2874004306cb0010c0d34004303490010c0d14004301fd0010c0a9c0043032b0010c01e4004300770010c0084007f0359001fc00fc00a701f30029c06a400a704f30029c0e1c00a702a10029c014c00cb055d0032c191c00cb00550032c04e400cb07f30032c1f1415890055857580156143a005585e28015606ba0055836580156069a005581a4801560c6e005581c38015605420055803f8015600fa005581a180156068e005581a580156068a005581538015607120055851580156152a0055830d81d0a00a70bc50029c0d7400a703610029c2bac00a70a1d0029c1b2c00a706370029c0d0c00a703470029c0e1400a7034b0029c0d3400a703490029c0d1400a701fb0029c070c00a701570029c041400a7005f0029c156c00a7075b0029c0e2400a70a250029c15c40a15003f8026800fe0002003f8002800fe0012003f800e800fe0042003f81ac800fe178a003f81ae800fe06be003f850e800fe0656003f8085800fe0982003f8078800fe0106003f803d800fe06c2003f8575800fe0c6e003f81a1800fe068e003f81a5800fe0bb6003f8357800fe0b86003f82f4800fe0f66003f8365800fe070a003f81a6800fe0692003f81a2800fe054e003f81b1800fe054a003f8162800fe0046003f80a9800fe02ae003f81e1800fe0aba003f8076800fe0cee003f853e800fe084a003f807b800fe01ea003f82e5800fe0146003f8514800fe074604208011c0d74004703430011c0d1c0047034b0011c176c0047005f0011c1f1c15650021850e800860656002180858008615d60021831b800860686002181a3800860696002185e28008606ba002182e1800860bd2002182ed800860b56002181b08008602ee002183d98008606be002181a78008606a2002181d08008603fa0021815380086098a002183a580086096a0021826d800860b260021855880086042a002180d48008609e600218029800860272002183f9800860f8a0ac4800ec0014003b0bc5000ec0d74003b0361000ec2bac003b0001000ec18dc003b0343000ec0d1c003b034b000ec176c003b06af000ec1784003b05ab000ec0134003b0009000ec05dc003b07b3000ec2874003b06cb000ec0e14003b034d000ec0d24003b0345000ec07ec003b02a7000ec0864003b001d0010c07540043005f0010c1f1c004306890010c0e1c004302a10010c01b4004300790010c01dc0043007d0010c01fc0043005b0010c00fc0043055d0010c29bc004300550010c08340043038d0010c1c940043046d0010c0b8c004302170010c072414e5001d857580076143a001d85e28007606ba001d836580076069a001d81a480076068a001d800080076040e001d830d8007606b6001d844680076098a001d831b800760686001d81a3800760696001d82e1800760bc2001d800480076000a001d81b08007606be001d8294800760682001d80fd800760656001d803d8007600b6001d82ae8007614fa001d840580076171a001d8210800760046001d8010800760c5a001d800e80ea200b7007f002dc01f400b70077002dc01e400b70bc5002dc0d7400b70aeb002dc000400b70637002dc0d0c00b70347002dc0d2c00b705db002dc1abc00b705e1002dc1ecc00b70a1d002dc1b2c00b70385002dc055c00b70105002dc017c00b707c7001f40136178a004d81ae8013606c2004d80048013602ee004d8002801360f66004d857580136143a004d8365801360002004d831b801360686004d81a380136070a004d81a5801360a52004d81a080136069a004d81a480136068a004d80fe8013603f6004d8153801360386004d80d280136006a004d81c3801360542004d80368013600ee004d80268016e0766005b82978016e098a005b81ad8016e00b6006580ea8019600ae0065802e8019600be006581c6801960c32006581c480196165a006580c1801960ab6006583ad80196077a00658512801961586006581d58011a00b7004d002dc0ecc00b704c5002dc0d6c00b702a7002dc287400b70aeb002dc2f1400b7035d002dc1b2c00b7034d002dc0d2400b70001002dc18dc00b701c3002dc0d8400b70009002dc05dc00b70005002dc069400b70035002dc0e1c00b702a1002dc01b400b7010b002dc0d7c00b70343002dc0d1c00b70385002dc0d2c00b701fd002dc07ec00b70059002dc1ee400b7005b0032c11dc00cb03cf0032c208400cb092b0032c246400cb04a10032c1a7400cb06ab0032c0d8c00cb038d0032c217c1761005b85e28016e06ba005b85758016e0002005b831b8016e0686005b81a38016e0696005b850e8016e0d96005b81c28016e06be005b80048016e034a005b81538016e069a005b81a48016e0386005b81b08016e02ee005b80028016e006a005b81c38016e0542005b80368016e0216005b80268016e0766005b82628016e06b6005b802c8016e068a005b84048016e0a5e005b803f8016e00fa005b803c8016e0a52005b81a08016e03fa005b80fd8016e15b2005b80198016e0272005b81b18016e0712005b83448016e1526005b85468016e152a005b834e8016e0c32005b81568016e02ae005b80178016e145e005b85458156a00b301fd002cc07ec00b30163002cc058400b30045002cc22041231) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f8195800fe0216003f807f800fe00f2003f85e2800fe06ba003f81b0800fe0f66003f81af800fe15d6003f8365800fe0686003f81a3800fe070a003f81a5800fe069a003f81a4800fe03f6003f8153800fe02ae003f8089800fe00be003f81c4800fe0042003f8410800fe151a003f83e380e1a004305310010c0ecc004301fb0010c24640043) (ReplayFast.packedGroup 0 0xa700ed0088400fe143a))))
def a22 : List (Nat × Nat) := [(14,0x6b007f03c41c80c0040010406001d), (16,0x1ac4cba1c50bf05f02380e405f02ec15e08003f81f40c804f01f00f004001d), (17,0xed66b02fd17442820fc07c03c41dc0e405f02ec15e08e04000f0074030), (31,0x1ac4ba255407883901800af04f82000fe07d02080f806001d), (38,0xfe07e83c41c80c0040010406001d), (41,0x35885f82f008003f81f40f204f02280f8070037), (42,0x14107f02b015004f02080f806001f00e8048020004), (44,0x358997438a17e08003f41aa0bb04001fc09e03e), (45,0x6b00a083f81e20e4070833c15e09f03f010406001d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1536 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1536 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1536 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1536 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1536 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1536 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1536 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1536 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1536 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1536 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1536 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1536 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1536 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1536 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1536 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1536 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1536 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1536 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1536 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1536 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1536 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1536 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1536 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1536 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1536 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1536 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1536 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1536 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1536 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1536 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1536 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1536 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1536 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1536 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1536 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1536 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1536 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1536 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1536 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1536 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1536 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1536 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1536 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1536 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1536 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1536 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1536 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1536 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1536 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1536 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1536 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1536 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1536 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1536 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1536 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1536 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1536 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1536 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1536 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1536 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1536 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1536 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1536 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1536 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1536 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1536 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1536 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1536 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1536 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1536 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1536 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1536 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1536 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1536 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1536 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1536 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1536 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1536 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1536 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1536 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1536 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1536 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1536 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1536 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1536 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1536 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1536 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1536 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1536 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1536 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1536 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1536 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1536 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1536 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1536 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1536 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1536 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1536 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1536 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1536 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1536 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1536 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1536 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1536 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1536 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1536 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1536 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1536 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1536 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1536 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1536 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1536 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1536 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1536 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1536 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1536 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1536 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1536 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1536 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1536 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1536 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1536 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1536 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1536 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1536 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1536 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1536 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1536 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1536 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1536 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1536 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1536 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1536 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1536 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1536 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1536 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1536 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1536 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1536 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1536 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1536 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1536 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1536 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1536 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1536 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1536 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1536 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1536 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1536 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1536 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1536 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1536 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1536 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1536 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1536 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1536 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1536 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1536 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1536 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1536 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1536 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1536 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1536 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1536 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1536 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1536 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1536 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1536 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1536 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1536 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1536 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1536 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1536 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 23, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1536 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11095) : outRef i%2≠0 → outRef i/2<1536 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he87_130 : i<8320
    · by_cases he87_108 : i<6912
      · by_cases he87_97 : i<6208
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
          · by_cases he102_105 : i<6720
            · by_cases he102_103 : i<6592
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
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
      · by_cases he108_119 : i<7616
        · by_cases he108_113 : i<7232
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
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
          · by_cases he113_116 : i<7424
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
          · by_cases he124_127 : i<8128
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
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
    · by_cases he130_152 : i<9728
      · by_cases he130_141 : i<9024
        · by_cases he130_135 : i<8640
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
          · by_cases he135_138 : i<8832
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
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
          · by_cases he146_149 : i<9536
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
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
      · by_cases he152_163 : i<10432
        · by_cases he152_157 : i<10048
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
          · by_cases he157_160 : i<10240
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · by_cases he158_159 : i<10176
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
        · by_cases he163_168 : i<10752
          · by_cases he163_165 : i<10560
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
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
          · by_cases he168_171 : i<10944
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11095 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11095 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11095 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11095 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11095 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11095 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11095 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11095 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11095 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11095 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11095 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11095 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11095 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11095 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11095 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11095 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11095 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11095 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11095 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11095 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11095 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11095 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11095 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11095 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1536) : newAt i<11095 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
