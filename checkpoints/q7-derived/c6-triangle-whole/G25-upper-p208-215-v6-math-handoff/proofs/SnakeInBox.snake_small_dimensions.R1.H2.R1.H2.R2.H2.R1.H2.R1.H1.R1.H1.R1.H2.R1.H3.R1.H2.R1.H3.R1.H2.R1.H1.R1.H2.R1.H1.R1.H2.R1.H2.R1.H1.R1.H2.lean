import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x48066e59b6a6cb9aec2ea42bc20742982044290203428c6f51d586c71c866d99b2a6ba1588a399b266b926fcc6a0d7c35e319435d0d70c63318835b9ae01f807dca3528d02cc15b055e15585550cc042410b0137107c41b10681300ca03220c842db0b582e70b702d704a8129049c1cc else (if page < 2 then 0x5bf26f80bc166f59b021408456945a4c18459ec18159c017f59a4ea83ac93503a94eb94d60ea752c0eb04d3270c9c0a6f79ba66de47a0c744844c6f9c2e6f69ba09fe27fca4c291c855218488545767009bd66e79b726cd9af50ac9bd26e69b6e6cc9af042f48203700dbc36e480836d else 0x9b15850614991e614d91f66294e753993724dbe72f4ae92b74ae11c45bc91c29c426ed9b826d29b0cfad5fbd84b61958773b30ec93b297a8619973a36a573936e0da85cf573c6134c04300d6e85b9cc0f23388d123308d423348d05ccd6de9c3e6ec9b466c2152454f152d7ac59d8376)) else (if page < 5 then (if page < 4 then 0x8d15c4f8b91c4d8b75c4b7b15ef68145f15820e15e84b613084b1d4f84a20af8039c328015c30732ddd67755e46795de4c7921de36d9db656d91b626d85b6074a9d257325b546d4dc0563219a89c526f19b1d87b592564b61f593d9c2586a66ad5c057095d0570672b9c4a6ef9b8a6d4 else 0x840a5cb83fe63c9711f9d7e5a5c17e665ed7e6e5be9799e415de17725dbd7c877b5dec964258c962dd7175c25d775ba5d4974e58a73865819601c5571525a7714a5a05a12216887e21288524d784515df57955dc57a15e491e9fef5431505542df557daa3197dda3ae75a637e75a237b) else (if page < 6 then 0x635d88061ad86200058425fed74a5c2d6f85a8165b50ad3964b3121947650c041a4fcd3b98dbc31f0c1929509d023ec58210e437a0bd018893fa65993c64fd940665a9a6a493990e64292566449a4243d8f425ff8f325fd9a5e3599746365973e68c872a1db97d21d897ca1d799525f1 else 0x294ca5127316792564da44ac8d9b564d2ac2ff51ba2f994ac2fc91b3273d06827109c9418c9c850f543c50ed05d05d105a05cd05805689c205609be055c9bc24c03630d8432407ec17504e012d04a093f04ba77e9dba57d598d9e267659cb66b19aa663198865c993e64cd92b6481915))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x8ba62eb96b268d9a2e68e84fa140995e5d984fe655976265380725ab806e01a98f65a998ee63e6d121ba8eda4cb86a63b0836234d91760ce8d1dfdd8afe4be92e644e9121bb56ed1b876e19fcc74adbb66e21b686d6db5d6d3582366112145c2969f42e990f643506431e8c7731e185b else 0x67db7c9dbc16e7451cfe004092300749ae26a49a726949a6528132949c515062f98065e2cd1863b98195cc1924015d6db66699a7932158f91694a667559c69dd276d9db276b9da67669d967649d8e76000bc4fe977cc3d900e5bc0490f6958d26a78e12388977a5dd8e1a5dc9a62696) else (if page < 10 then 0x80adc760c502a9852e14c7825c5a8b2a6191009cb871ddc5989e242a90ba42c92c59e47991e0568019e56ff22f88e45dae6869a0a996dbcd0229f310a252c440d55117eb1fa018cc090913d5e973a63c430fc50f474df828d7574430ee7717f65b4c2c98a7c8b3de2d7b5cf93074c029 else 0x931a4c36a7e6275f7d40b1c3d59f25f65ea09a42bd0af95fe5c7450e0a7901b40dc3ef0a8029d54c4222089449e12704a8131c507148423e088641f0e2426e26143b808adf7f6e99f0993f243193fdc807205d85878627a9860272799dd8379a5bdb6f61c9d771dd167a11cb0999251a)) else (if page < 13 then (if page < 12 then 0x862022a13a9e6a60292de5b7178c5cc52734549859528932b601d0e90a2c693600180993bc9d43130520979e3de7619bcf45581eb34cc27c260c3b4054d018051c387070109847c904d413104b4144a253151049315831826623c20785f5997d5d427dbdc9f92f61386fbdd0e6fd1b06 else 0x53fc4a60540347410817c08e179e6e79f9e2ce03530da01362e898dd28122d60b12772405095e3e28a3742d90b506d12120ef18bc0b05b9f0b016bd25701a49dd89136ea87da5d182c202303aa983c0c0960c077022d7fc0e59b4874650134204140079a7791a6886d868580183e84e9) else (if page < 14 then 0x6db10714309bba6388b8b0e344a22ca83810b50305112013d090821912b478205a87f21f543d20a04c4475b486340943d90cf423d2648bd81a6c96e25e4c293b50b916d7d1de41e116598423b170e85c697e5017019c4a127e84cc268811b12d02820daca3b0d204bb1a304d8065c47a else 0x68a61112da50b20f00798fd54840c19e0c6d2582a041410f4db4329240e23295125b04db84da19dcb27396cd1a2410fe03f859f020b118c660046c09cc241125c4863b1c49296bd08c09018ff237c9730631bd2021dbd10f598290ff190007c0c1305080eb1400ec876ae4a0599c094)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x1b443593a4da117185c9508e41f317d0fb43f0a26f97cdfa789ce4276ad2623013da4b69558436945a5672fda536961a5267a018d684e63974d9e805e5409567a403194b82311440b3908ec5197cedb4a886190641a89c3262d883710c1cf8dbd831087cb297fc16f55bbe5131210ec3 else 0x1b9403812fc4b51198795111c38e14c444c048915f27481ad457839094bc3f81170c220f44e9989c8d4b363815e841cc48058035840e90294d3da3521946cb25bdd5d76bcb3f3acc1e945921cd7cf1c461af8726668e1d101f00c81311e2e71a451f20d8f9c4da454705d94262315424) else (if page < 18 then 0x90162d16cde23e981a019984d97499f26076fda638991e239988a67b053c1e23f014429df1f5a6e3cd973a807a547bc27061818e148b91e60741b508ce9614653e1d075dc48385f95c92f55a10293983052221ac5968fc17e1458d1428960421a7706ba21a201b058401800f431340da else 0x89ee38f9160423927d06c09d888a9d790f36014b829d741ea032a18901ec08f63e45260244c397d80fb5419cfb2527e6a66859a366bb5eb887b65b85de650f8ea408d8ea89028271b0d9490e5f81e9774692175d899e6a316cdf0797c1f737dc5eec9a921018556691861dfa26cf633f)) else (if page < 21 then (if page < 20 then 0x972a4e307bd9037a384770305a8c13d5f6e025808640e65825788253411a17c62e9b037b78f0f6a980ad031c3948059a1b51f869c59f91bb5edc2cf51d9a5a3b0097e65fd02f41204055df242480b48dc001d38602ac55c3b18216153654a4048c45923838a75258fd5e8a2f031edbc2 else 0x7b60ecd03ee525308daef309222d12f4ece2cd03510124360148a46553f5f0c62e1ed18fa1b786dfdb230201b3682a0085703df134115f570140a0601389cd71a9c492955be2707d65672f15e609111ed3f24fcb0a554ef062922f362074369ac3b32cd827f0bed7f13a38a760bd5ff4) else (if page < 22 then 0x79987368fa60981a78f7d6aa90cb43d10ec074837c0cb8b7927603097d58f8e0efa2fb0ec1bfe12620a0827da96693cf1894edbb2132dc7a763979314057c37c2d9cd8bd9b297b684db0449f4469f9b7a7a925b280a5570878ce014db1ecc0155df07db40de3b44e7565f5f2000b8a75 else 0x7c065f890bc1450d2414845a5c252da236283d5faa214617593ee04f584674692107df8ce544d02cd0eb11f402423fddb60c0cf893e601511dd06c68759ada50288f71135da781483a502d075c1e8e4cc13046a823f00cd503211f1d8846e1d200685ac9b13012a12324006ae6c58b24))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x95888c1c9cb6214bc4511ca17d10835b187d4a48688717cf59555d96a506b51ace41d13d08577195fa325a85110d085158faa223080a099540e46d1a25b900abcc9e83ddf2f91ad1c689821862e546a13ac472d970088f1af073090a0b788d6dc427dc26268884b3e9041b804d21c40 else 0xc9a2d0e6c7ca46112941cd62078865b850589abc6e85ad969b0478923e4ed85e61161164a9c869213b030e3356fde3ef7a2e50a23d9b3b03c1b3a12000f903d80d9685549011b4071017c11028f548f884c518053052706a9bd52179b120d300482cb9b0111e430c69d18a16c99b04) else (if page < 26 then 0x1cd07e322ac714093886a21a440e648478622a80a043ba3411dd42fd219c12302bc14a0b3846111be3726c007c129d1b256c388a1508008412ade3e8571f0288ad7821b0888b67cdf381e202f71f501a544303411f487db20ba3ee16b8569068c38306acd3f3481f1a0b642552129e51 else 0x1880de9439d30d37e522a33411052b4cff602b0f3c90cd3254d9539439a00c90338b327c893683ed88308341e8937f53957a3de7e1c91e7d83e557b809839137f8dfb37e8e0037fde6801a477037f1e8269be31e88a051d4bf89b27dac9d37d15ed9130a3ab37e059b178c1699388872)) else (if page < 29 then (if page < 28 then 0x562958b38a0b0d371d116336523b4b6d24244794584b9d00f40158916274a793248a99376493c33892f1629d9b662b1993628926e4975250453197c4c6ce4a5b5d6d35b1975b5d697595ca12f738ad5624c88e544c78e4d51c5320394588e668112e170c63c18b85e0193c670183c5aa else 0x1f087bd1e7479b1e4079e02dd9c11bc023606406c41d3071c0171a701169abf69c9a7120247a12029ae36a6dac720acfbe696c4f01fec8d311fdab8206e54c017459517b8f8619c9006271987e64c8d1419cd9c54c9cd153964b2215dcb20562532645398b56712603953a54d953d78e) else (if page < 30 then 0x4ba24684d9d3667e21a3d2cc64717ca136177e45027cb0f0441adeb387900d84650fca7c15a6879cc8fa1a7c8c869a48ca79fc0b623240b21d28e1866948f320304691ba074d1ffc66e1d2c3c41a9c89a6eb0ca6508622c14aa222123c4ce111085476c9aca09459c21e7e0fb0e70ec2 else 0x277f43d40746d098d320a5a9840f80e86785a8f6a499df6781b4302f00c639844dd02b9362507c0e7591902786043931515a1d5971e197445c56677564c2d71a3e63519de676d3a6693027a03f0efd6dc89076cf80e9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x9c7a71e399671e3d9cd1f34b271e40ba71e69bc8c71e2c545792862426c06959c7a71e03b05cf2cbcf666e08eb6691271e12445ea028c39834dc51d5d5d9421ec017c9c78e5c1ca882a9c78f867cc450b34600c839e08043d9477423c1f119c780eb223cf123e480009398b741dea4e7 else (if page < 2 then 0x9c78fb99c791629c7926b9c7a71e9c79e9802e07b8230e71e46e555e9c79a8123ce71e9c786aa9c7a71e0394d196b604e09c781663d2671e39914ac9c780d79c78785147a71e9c7a71e1d287271cd471f9c7a71e1cec0c41c5df27036405958ac71d031cefb02b1bb3349671e697daa0 else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e20bd9c69c7a71e9c7a71e1df671e036a71e01885232cb1be09c7a71e7b1671e9c7a71e9c7a71e5c807763491f229c7a71e14300a912a271e5b2a71e11e671e3a61edb098671e9c7a71e201e71e5c9a71e9c7a71e9c780d026c4fcc3f0671e)) else (if page < 5 then (if page < 4 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7847306da71e9c7845e9c7a71e9c7a71e9c79b6f9c7a71e9c7a71e9c7a71e9c788629c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c78efa9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e) else (if page < 6 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e121271e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e) else (if page < 10 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e)) else (if page < 13 then (if page < 12 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e) else (if page < 14 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e) else (if page < 18 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e)) else (if page < 21 then (if page < 20 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e) else (if page < 22 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e) else (if page < 26 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e)) else (if page < 29 then (if page < 28 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e) else (if page < 30 then 0x9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e else 0x271e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e9c7a71e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x7602f01680ae5211f948476521199484471014809c0139c06e02f013ee02f013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013e101080640238404201d008c201f00c8046100f80740231f08ec7c2331f088fc036017007c201f00d805e3a1198e8446100e806c02b6c07601f00ddb00f806c017d807c03600bb603b00e806ed807403600bec03a01b005db00f8074037d807c03a01bf807403600b8c8446b807c02e007dc03e017003d700f806402fb807c032017a20110068026780bc03e00f9e02f008803e7807c02200fbc03e011007de011007802e8813402200d9a02d00e8036680b401a0059a02d00880366807402200db403a011006da0110068016680b401a00b9a011006802ed0088034017880a402200984032011004c9014806401324052011004d2019008802648064012005a4032009002d20110048016480a4012007,0xa730a460a300a1a0a0409ee09c1099309660938090b08dd08b008830855082707fa07cd07b707a1078b075f0732071c070606d906ab067d0650062205f405c70599056c0540052a04fc04cf04a104740446041803ea03bc038f03620334030602d802aa027c024f022201f401c60199016c013f011100e300b60088005b002e0000) else (if page < 2 then (0x2d813c09a04ba484a6c812408a009d2059024811748144092045ce04f023801e7812408e007ce04f024811eb813c092047c502a811400b8a06502a8116a813408a005c5032812408b34092045002e5026812408bfc07e02f00fff01f80dc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff01d80bc03ffc07e03b01bfe03b01b807ff01d80dc05f3b097cec25b3b094cec23f3b08ece817407a01f00f00760320155d81ec07601bbb03d80ec0577603b015806e6e12f9b84a66e11f9b01d807c03801b80c804c0169b02d807c03801b80c804c016b703b80dc02f6e037013805f101680a4023880bc052011c405e02d008e202f01680a65e12d9784a65e11f9784765e119978447780c405e0279684a65a11f9684765a119968447101680ac01bac07602f015f602f015802f580b405600bec05a02b005eb01780b4057780b405600b,0xa3e0a1009fa09cc099e09700942091408e608b80889085a082c07fd07cf07a107730745071706ea06bc068e06610633060605d905c305ad05970581056b050704d804a9047a0464044e043803d403700341031202e502b8028b025e02480232021c020601f001da01ac01960180016a0154013e011100e300b60088005b002d0000) else (0xbc8446040f206902cc081e40ea0598103c81d40d30207903b8166040f2077034c081fc0f2077fe07702b80dfc81dc0ae037fe06f02780bf7819c09e02fb6852fe81b409a02dda06502680b7681ac09a02df206902480a7c81a40ca049d206702480a6c212fb0847ec211db08466c21118103081640430206102f8146040c205f02cc081840be05d8103f81840bffc0be04f00fdf02b813c03f7c0b604f00fff02f816c09f0207d0308177e81740aa04dc205d0268077081740aa04dfa05d02d8076e816c09a01dfa05d02d8137081740b604d8103c81840b3e40b204900ce102c8124033e40b2055024e102c8154093e40b205700ce10288124023840a204d008d10268124023840a204f008d102781240234409e04d008e1028813c09b4409e04d024d3c25f4f08fd3c2334f088d380dc05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc0be04fda05d02681167813409600b,0xb280b120ae30ab40a850a560a2709f809ca099c096e0940092a08fc08ce08a0087208440816080007ea07d407be07a80779074a071b06ec06bd068f06610633060505d605a8057a054c051e04f004c2049404650437040903db03ad037f0351032302f502c70299026b023d020f01f901e301cd01b7015300ef008b005c002e0000))) else (if page < 5 then (if page < 4 then (0x7883a41620a9e705b829c10fce0b7057829edc15e0a7043f382dc1520a7b7054829c10fc20a104c82478414209d048f0828413a099e1050827c123c20a104f82678414209f04edf828413e09bdb05d827c137b60bb04e826eec13a09b045dd827c13a09be106c8284133ae0b704f825edc13e097043eb82dc132097b704c825c10f620a1048822744142091046d8828412208da104f824411f9e0af04f823f3c15e091047e7827c12208fdd066827411b9a0ad04682173413a08d042d6827411a085cd048823410b5a09104682167412208d042e682b411a08bcd0488234117520990488226a4122089042cc8244112085a9048822410f0207d03c8186040fe07d03cdfc25f7f08fdfc2230207f037817e040fe07701fc081fc0f603f8103f81ec0bf0207f03d81befa12d8103e81ec0bb0207f03e81efd81ac0b603bfe07b02d80eff81ec0d603bfa07b02d80eef2149bc84bef211fbc8476f2119,0xadb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b705880559052a04fb04cc049d046e043f041003e103b203830354032502f602c702b1029b02850256022701f801c9019a01840155012600f800ca009c006e00580042002c00160000) else (0x3e41c20d904cfc83841b20c9e106c835c133f20e106c835f841b20d7064f883841a2091f10688324123e20e10688327c41a20cd048f883841a20cdf1068833c123e20d10678327c41a20cf066f703781a00cf065031811ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e02767832c11e04fed066831411bba0cd0628237b41ba0cd062f683341960c5dd066832c18bd60cf065822f6c19e0cb045f5836c19e0cbcf066832c117d60cf066832f6c19e0cd065f483641920c5c90638314113d20c90638317641920c7062f3833c18e087d7067831c10fce0d7067831f3c1920c7043eb833c1920c7cd062821408bfe0bf057827ffc17e0b704fdf82dc15e09fbf05d82bc13ffe0fb05f82efe817c0bc05d82c815409afb05d826c077f60bb05580eeec15609b01dfd82fc17603bbf05d82ac077fe0f705f82dfd817c0b805b82c814c096f705b829c06f6e0a704b80defc16e0a701bf882c4152091f105882b4123e20b105682a7c41620af048f883b41620adeb05782ac117d60bb05782aeec15e0ab045f582ec15a0ab,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a4709f1099b094508ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03a403750346031702e802b9028a0234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0xe1030ef817f740bbb605bd902ceb815f440a39a04dcb025e481271c08f7e03fb1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130a005ff07d83ac177fe0fb075836ff41f60db05dfe83ec1d60bbff07e83ec177fe0fd07d836ffc1fa0fb075ff83dc1ce0b7ff07b839c1aff20f7073835ffc1f20f705bff83e41ee0d7ff07c83dc1cfe20ed07482c7f41e20ed056fe83c41da0cdf107683ac15be20ed0758337f41e20ed075f883a41920a9f907883a4193e20e907382a7c41d20e7064fc83c41d20e7fd06e833413bfa0e106e8277f41c20dd066fe83741b609dfd06e836c19bc20dd06d8277f41c20dd06df083741b60cd,0x880086b08560841082c0817080207ed07d807c307ae07990784076f075a07450730071b070606f106dc06c706b2069d06880673065e06490634061f060a05f505e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1dc0ae017b205700bdd02a8056c815408bcc027f407a01dfa03d016fa02d00efd01e80efd01d80b7c80e4033e4072029e4052019f203901bf203700cf2037014f500af5012ca015f402be8097900afa033e4067d80dc0679405a025b404a005ca029012d2025002da029012d500a8016a807402bd00a8016a806402b900a8017a01900aec0272c03600bac03600bd80340171c02e0078a025002c500680162802400b500480163009d8017b51d5f611abf8a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067,0x6c106a0067f065e063d0629060805e705c705a60586056505440524050304e304c304af049b048804750462044f043c0429040903e803c803a70387036703460325030602e502c602a70295027402540235021401f301d201b10192017f016e0156013e0128011200fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1ce0c7053f4839c14fd20e7063fb83a41cfde0e9073f5839f6c19609bdf06d826fec1be0dbdf06d832f741b609bfb06e836f741b60cbdf06e836fdc1ae097f706b831f7c1ae097d906b825fdc1b20d7d906b831f7c1b20d7db06bf203501980c80628213f417a09dfd05e82b7f417a0bbbd05d8276f41760adf905c8267e41720a9f905c82dee416e099b905b82a7d412bea0a5f505cde82e7d4167760b7059d6829410b520a5042ce825410b32095042ce826412b9608d045e2829410b8a095042e2823410b8a089042c582161c10be40ea055fa07903aeb02580afd81ac097dc0ce047d2067013f7034819f781a40cf9408a025f605b00ddb025806ee816c037ec0ba05b,0x825080307e107bf079d077b076607440722070006de06bc069a067806560634061205f005ce05ac058a05680553050a04e804c604a404820460043e041c03fa03d803b603a1038c03770362034d032b030902e702c502a30281025f023d021b01f901d701c201ad018c016b014a0129010800e700c600a500840063004200210000) else (0x155010a00a0036803141600a00488217761abef207401e00e006402900e8017a81b40cc065822b6817409e04d822b901680ac05401100480140060026040e405a02b01500258101100480140060025e40e803c01c00c80480149681d007803801900900291f03a00f007003201200523207401e00e006402400a4740e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028e046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0073961c0c1c8064db46b106a0153581a1c19804ceac72d07501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1c405d710075c405b71006ddac1fc07eed60fc03e70236deb0344eae343e8832fe8632ee362fde342fcdfa2e9df82e8da62bfd54043021000c0049701b807c02f011803a000fc07083781b40d806a03401993a03d00f807803b015006a000f107603a01a00afe283341937008803c012005b001840bc05c02c01400417e03f81e80ec06e02f00fbf41f20f5eb06582afec1d60abfb075832fbc1d60cbed07582afb41d60cbfb07683afbc1da0eb,0xcd50ca30c5a0c420bde0ba20b660af70aad0a630a0c09b5095e090708b0087e084c081a07e807b6076a0738070606d406a20670063e05ff05cd058e05690553053d0527051104ec04c704af0497047f0467044f0437041f040703ef03d70398034e02dd0286023c021901e001890132011000ee00cc00aa00880066004400220000)) else (if page < 10 then (0xf806c83581a80c804c5c028013209604a02229406a02d013009600a9401a00600290130023801ba0da06a0330139f80dd06d035019809cde05f027c1340960476802c012208e0460223b817c0b005782a814d0007883b81d80e80684b00d803001680a8019d00d8068032418c088d805c026412c09404468028012208e0460222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8c804c024011208604260028413c09c04c0242f814009f04d025811d900a804c0240112084c8054024011208604263029812c08e044021fe01d20e60720320151f80ed07503901980acec05e02b41540a40466602b013809004682133015809004682281090007e83e81d80dce2832410b55003e0110078012000f107083701b00a0048c600c205701b8080032008eac70303e81b40cc02d96013407803001680a8049c505b80df5c18e0b80500264129b00b8050026412c094b604800d802155005e01f0078013880b3e282ec077c506e03241780ac04e826812008d0454001fa0f4078837015b3a05d01e807c03b015006a5c03e01b80c005e02a014803bab1c0c1c807903501a40530007883b81d00e10578246000f107703b01a00a9e2819409b3a05d00f8076039015006b811ac7901980c80628257c41c80d4068833c18a084b4c09800c5a804e0260038018ee074039c1ae0cf05b829bb817c0af055029811d000708378192099048f003781800be04f827013409804b00825c03e01b80c005e02a007001eaa002800c004,0x11e4119b1152110810be1075102c0fe30f9a0f510f070ebd0e740e2b0de20d980d4e0d040cba0c700c270bde0b950b4c0b030aba0a710a2809df0996094d091008ed08ae0857080007b4075d073a06f106a80679063a062406010583053904e2047e042503ce03840361030a02f202b60260023b01fc01a6015d0113009600320000) else (0x3f81f80fb06d02ebf01f60ea06d02eb5013809804a8213f01f00f50720353880cf027c001e20ee07403401800ae05402400611e03f813c07c02000f80680237e03f81d80dc05b02780f807718034812408a03801000640290007e83c41dc0e806783363005801c006402c0140045200d00580280124088008a401a00b005002481180117c03e81e80e806c02e00f2d807c03801b40d40640264b80dc03e01800bc04c00e9401a007002901300900112803400e006002901300925806c01e00c005a02a0124b00d803c01680a804800c9401a007003001480900112801c00c00520260120022f007903b01d00d005801c4400a0020008803801800888014006001100700300111e02f00f803e01a00b003a3c05e010007c0340160074780bc03e010007c02c00e8f017807c02000f806801d2e03700f805e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300110007e83c41dc0cf06682c220050018008002200e0064600b003801000640280088e017007802000e80680291c02e00f004001d00a003220050018008002200c0044001e20ec06782bc123b80c505e02741340858003841bc0cd04e8246000fd07a03c41d60bb8003dc1e20ec07382c2000fd07d03d01d80bbb705002741320960445c028013a09904b02237017809d04d0250119800bf05d02d815c09e8003841bc0dc0680282000e106f03701b00d08c016004001900b0023801800a104e0260121780a004e826812808ce0060028413c0980486702b813c08f045021ab813c090047822810dd00b805802a4148088ec06803341940c40466502a813408e046022f001620ae05602a0121b00d006483181880888003fc1f40f6077037a000fd07d03d01d80bc,0x141a13de13a21366132a13071289122511c1115d110610af105810010faa0f530efc0ea50e4e0df70da00d490cf20c9b0c440bed0b960b3f0ae80a910a3a09e3098c093508de0887083007d90782072b06e10698064e060405ba0570052704de0495044c040203b8036e032502dc0293024a020101b8016f012600dd0094004a0000))) else (if page < 13 then (if page < 12 then (0x1fe0f1070837819a0a004ec4009e03001000440180088f01840b603e01d808003e00e8003841bc0d8068030013c0980486b106b81680a98d816c0ae01b00bb2f8320091a2419c04ed120cc0265f805600b2fc02a0051b6c1b405ac680b601b63405700bb5883581a805602a5fa05602a0058028e046af08c01840b403701000640111802c00a403e01900b0047811abc0b405602a702357835c0b40548003f41e80e106d82ee3005801b808003a01900b71427407a01f00f007603700d4b80fe06b01f00c005e02a0074001fa0e106f036019e0cd8003c41d80d006782c015fc20bc04e826812808ce2833410b2c02680f005e02d01500a65006803380c0052011003c700fa05501d808003e01d8c016006e02000f80640111c02680f004001d00d00523805c01e007c03a0140064b007803001680a802200594012407003001480980491c01e008003a01a008801620049018008002200e0064bc08c02600b00380100079481d80dc068033811804d2d03d01b80d806b02500aa7607403601a00ca0440124dc0e806c03401940880249681d00d806803281100497d03a01b00d006502200923207602f01600ae04600b4440f405e02e016c09401a8f81d00d806803281100491f03d01780b805b025006a3e04a015006801c00c005c700fa05b01d808003a0148003c41dc0e806802b63005800f80640220078003c41dc0c90548247f41e20ee074038419b760b0056829012208b8003c41dc0cd05682479c1920b705482901110007e83e81d80b9fc07d83a817409bb605702a014e086ea05d02b815608ae605b02b814e086e405602a014a084,0x12a1124b11f41190111f10ed10ae10891064103f101a0ff50fd00fab0f860f470f080e950e3e0dff0dc00d760d1f0cbb0c570c000ba90b600b3d0ae60a8f0a3809e1098a093308dc0885082e07d70780072906d2067b062405cd0576051f04c80471041a03c3036c032202d8028e024501fc01b20169012c00f000b40078003c0000) else (0xe805b82c01520a004c822006f1e02f00ec04001f00b003a5003801800a404c011002cb0076030016809002200b9601f40d603b01800b40492c036011407803001680177014007c030017809804001100700235881840be054027fa02f01700b2056826410bc407c8246aa071006002f016807c03a0198e00ec05a02000e80640172c01d80c005a02400e802e5003801800a404c00d002f10250118030812406002901000675881a80cc064e201fc0f4076037017807c038013005b1c15c0a8053d540148064014009eae6b1d62023d62013e201fc0fa020ba01c4057827412202200c805f1a02b8150037013e362e882b8150037013d5408e00ec05a02b0100074034006c680ae05600ec057d007803801900c005a02a0120050019ac41c0060aa802900880280139a0c9056826410b550032011005002758197438a04c024554009d54026804401a006e7c6edf007203001680b205602a0120025760ad050027c13a085aa8110028013405e0290100047ab1c0c0fa06d0330136aa012402200a004d54027804401e004aa8110028013c08a0300100044019f20f107703b01d00e1067d54088013c09a04501800a40400110027101c80d4066032018bd58e0655409701b80c803e01800bc05a00e002554017804401e004d5e0e003001680ac054b004f01800a404001900a0044019c407203501900c50425d828013a094046022fb51abc0472e02780f807603001780b404d1002800c004001100700162005002780c0052020008801fb51c0e3c05e02780f804001f00b00465006702480dc060029008f603841a00cd06502b413bac40b405602a4001f20e106f03701a00998f016c09e03e01d808003e00e,0x1364130112aa125311fc11a5114e10d21093103d101a0fb40f5d0f060eaf0e3e0e0c0d8e0d5f0d200d080cf00cd80ca80c420c030bb70b440b050a890a640a2509e909aa096b0953091408fc088d084407de07920753071406a1064b05cb058104e704a8045c03ed03a3035a033502d1027a021601fe019a014300ed00bb00640000)) else (if page < 14 then (0x68031416009104702165006502280e006002901363405b02b8150027c505c02d81600ae0548217ab1c0c1cc0e40330193811abcaa81c403080c005e02900f8066f017007c03c010007c03a01a00700337017807c030017809804001f00b003a3a07601b80c806202f010007c0340199203c01800b4054024010004401c00caa805002780ec06001d00c804401355025003801800a404c024008802af016007c037014807c03201100770030014809804001d008803800b780b003e010007c0320160070022800ec06002d012004401c00b0045c01f00f006e01f00e806803200e88013c092030014808003e011e204b0238030016808003a005aa8110027812406002d0100046aa04400a004f01680a40400119780c005a02a010007403400c97816006002901300800320089d01fc0d603e01d80b4035fa0ee075833c1760ad045ca00d004901b80bc0520119401a006e03001780a40491c02e00ec04001f00e80323803b0100074028011005c400a002d010004401c0088e01f409a02d010007402928033812406002901200663c06102780f803e016008c600b0037010007c0320148c01600ae03701000640291e03f813c05e02000f806b811abc0c205f02a007e3006102a80dc03e019bb050027c13a08c042cb00fa06501800b40552803c81940600290134a00d003701780b4053fe0f107603a01c20cfff075833c19a0bb056db82a414009d04c821ee9027012001c0087e83e81e20e1066f03011eb12aa04781a805e02a00f804001f00e8038009c403b00e006002f013008003e0160077603400f806e03201800a404c02400b7a01f00f007603001780a804c01a0077403601a00ca04401e00e006402400a7402200f00700320120050018008002db01780b003e01b809804001f00c803a5011805b81a006e03001480800320089d04b00f403e01d80c005a024005df816e07f03d01b806e01f00d805e5c03e01d80c005e026008802e3c05702780f804001f00c803a3805b026808003a01a00a00463c05e01f00ec04001f00e803b901a80cc02d012804801400688013c092030014808002200e,0x182f17e6178f175016fa16ae162e15b2153614b8143c13c9135612e71279120a119b112c10c810640ffe0f980f340ed00e790e230dcc0d750d1e0cc70c700c190bc20b6b0b140abd0a660a1a09d00987093d08f308a90860081707ce078f0753073b06a1062305a7052b04af043303b6033802c7025601f2018e012a00c600640000) else (0xaa804500e804401a006ff07d03e41ec0ee070833e3c05e01b80bc04001f00c803a000fd07a03ac1960bc9601ac09a03c01800b4048011eac7032aa04b80dc06401f00dc06002f0070013880bf057fb02f816e0a604b00daaa044407c03c01b80bc05a02a008802b880de04f826812c08ee203901a80cc06282132f87140abd58e06554097019009e03e01780b4052004ed46af2aa04b80e406402780f80760300178013b51abc0de06402780be740ba01f00f0076032006802ff81f20f50600047880bf04ff101fe0bfcbe1c50660323ab1c0c0de06402780bf5884780ac05402780f804001f00e803ae80240021740130018ba009e00f5d004e0073f81f80f90600046e8169c045748b52022bb04f826c10c084ba009c04c00840232e03f81ac07603701800bc053ac40e710027813406002000e804401d1803c818404001900b0022f00f807002000f806402c0140070022f017007c03b010007c03a0140074400c204d01800b4040011007702357817c0a804f00fc7807c02000f804c01dac0cba1c506603226c0b603b00f807603801b809a2004f02680c005a011007002358197438a065d6065d0e2814409e0118c01600920290100064029ac0cba1c5002e5f0e2821758955029c0ce03701780a8050027813401c004d6065d0e282163805c010007403400cd6065d0e28157700f807803701780b405402900665f0e281963005801c0080032014003eb103c81680b2019f007003001680a804001900b004400b55038811e01780ac04001f0026801f00dc06002f01500a404800ed6205f02a013c03f760b005682a814808c8003e41e80e706382e32f8314098048022d5402780bc01e004,0x134012f4129e123a11f0118c10f210cf108610060fbc0f720f4d0ec00e260dda0d760d3a0d170cf40cc20c760bf60bd10bac0b870b620b260b010adc0aa00a6109fd09e50981092a08ae083f07db078f0745070606a2063e060c05c00569053705120478044603fc03ca035b033602df02a0022501bf0150011100c8007e003f0000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x1e40bc04f02480f806e01f00c8046740ba01f00ec06402d00d002e5c06e02780f805e02a013007fa01b00d0067832415208a04278833c15e0910460223c41700a905302901114007c03701780a8052020008803801118030812404001900b001ee90278130090030808402174013c0900308086e80278130090010ff83f41c20de06803341410007e83ac1b60cdd806482a414009904a65f0e283f41e20e106782832f87142000f9078833c161b80bb05b82a414009d04c8213ec1be0d606a5d004c00dc0440170050013880ee05802bc11c084af04f823c109b6c1b40579f048823c1099e09f04782132415208a044e7824411e084cf057823c1095e09104782122810c084cbe1c5002f703781ae0d0067832815409a0470230109dac2000ff07d03e01dc0e606f035af014009d04a023c1170007c83d81e80e106f03601a00c004f02432f87140c2051027eb12e8027810804f0078013381940ae05502781340900460218109ac425004901c00d806002e014809001e00a0040012000ff07b03b81ac0d405f5802800e006002000c805002200e0044b80dc03e01780a805200ebc04901d80dc03e01d00cc400a002f014808002200e0044b80ce04f01f00c005e0290077c83c41c80d406603141520a4048fc83c41d20d40660314109dc0e1068033c1940c6057827f2f87140d4066bf45d105602a004b74813c09c04c007802b1c02680ec04001f00e80535783800d406603201837817c0a004f826810f4006e02d014804401c00c003fe83b81d80eb06502ec15597c38a05a02b6801c00c0052024010004401c00c00447009a03b0100074034019e283d81700b7059029812dac40f206a03481275883581a807902c8126000ff07e83d01d80db05e4400a004d01800b404001100771007e01f,0x14711402139e133a12d7128e124511c91172111910da109b104510080fbf0f660f0d0eaa0e7b0e220dd80da90d840d550d260cf70cc80c990c6a0c480c230b990b260add0a520a1309ba093d0896083f07c3076c071706b3064f05df0589052604f404b50469041203c6037d031b02c50293021701c00169012a00de008700230000) else (0x55408802100a004f02280c005a02000c8046aa01b80d003e01c00bc05a0290070020009b80c205e01b80c005e02900f806401db80bc03701800bc05202000f806401db80a003e01d80bc05a02000e804401dc409704780ee030017808003e011d005001800a404801f00c804401d780b803e01d808003e01d0070033c819c09e04901f00dc06002f0076802800c0052024010006402200ee805c02c0154088024006002000bfc0d004f01d80dc05e02d014cf02680f807601f00e806402d55038812e09400bc0520110036e026811407603701780b4053b807c03b01780b405200e0064001fe0f907703901bc0d405f7f035813c09a03b0168090019a00c204901800a40320110077f02780c005e02a010007c0351f01800b405402000e8068019c409b01e40ae038013007f2f87141f20f1070833c141c509d01ac07603700f80765806c02680c005a02900ec6006e029010007c0320058003f41d80dc05002741353a03f81ac07803b017806a3006102480dc03e019002c780bc03b017807c03200b9601f40d603001780b40492803c819c06002f01480938a13a03e81ac076037017ef02ec16e0a004f82381092e03f813c06e02f01480478807601780a403e019008c600c204901b807c032014e203e81780af04f822ff419a0ad05502901191c02e00ec03e01d00cff030015c03f01b807e5006801780a402200794012406e02f01680a6000fd07a03c419a09dfd07882b41540a4048f101ec0b8054827c10f1c03e813403a019008f1005e02d00f8074023cfc1fc0f803f01e2000e106f03601a009deac7032aa04b80dc06401f00ec06002f0070013ab1c0caa812e037019007c02f01480440091e02f00dc04001f00d003bc417c0af055029811d800b704f027013209604a02401112e03f813c07c03001780a801d2803c81240600290120047b587101fc0fc01071007e02fc681c409703c415c06e01f00c001d7e0aa81c4048809400b8d015c0a804800c71a02b8150031008df805602a0120031,0x16fb166e15e1156514e9146d13fc138d131e12af124011d1116f110d10a710450fe30f7f0f1d0ebb0e590df50d9e0d450cee0c970c400be90b920b3b0ae40a8d0a3609df0989093208db0884083a07f107a7075e071406ca0680063705ed05a30559051a04d0043603a9035203090299023501de019f017c010900bd007e003f0000)) else (if page < 18 then (0x3c41de0e4057f5639683d81dc0ea074039018c0a6e406f034019e0ca06302bc109c20df06a027f841be0d4067ef83741a8097f1077839019fd5c0e5fe0f10778393fc1be0d4067f141cc0cd05782ac10dfa0e106e835be41c20da06cef835019e09fda06b0353a81cc0e49400dc060029013004400bc403b00e004c02000f8068022007e00600278130090010f10067da0e7f0007c83c41dc0d00548246f016e0a50500274132085e204e80fe05b01500767407d02d80f807602a00fc780b604f01f00ec04001f008f1027405d02d80f80552801b80c005e02900a80235887100f607002deb10e201ec0e00660326362e887101e202e0165fa2e884b01580a802680f006002a8800c0040017008803000fe20cd0580280122088042f101e20af054f1007bac43880e004081f00e10007e03dc1c20dd06a034013b800bc04f027413409804a024011910027813406002d010004401dac0cd05d82b414009de0607d03d81980c803bba01c40308084033bc0cf05f02dc13e09a0450212e8027813003700bf0232e87140b4056e705f02e016e0b204b00da000fd076039819a0bb04ef101fc0c004f00ff2f030013c0980480086000f1077039c1920b0048dd204e02601200150085b01d80dc03e01c00dc064030017809801d780b003e01c008003e01a00c80580292e067814409e03e01800bc04dda8e826afd406782ec16e0a004f8213f41a00cd06502b413b55023c05e01d80dc04001f0070012d415541200120087f03901b80c804901b80bc05a0290090038009ac4aa811e042015009e03e01b808003e0049d03b81d80eb06502e807c03c01d80dc03555022206e02f00f806002f010007c032004,0x134e131f12ac1249121a11eb11bc118d11751146111710cd109e106f1040101e0ffc0fa50f340eeb0ed50ebd0e660e100dc60d6f0d0b0cc10c6a0c2b0bdf0b930b200ac90a730a430a2d09e1097d090d08a90860081407d50772073306f4069e0647060a05be0567051b0491041503b1038c033602ed027a023b01a50118008d0000) else (0x7e83e41c20de0680282000ff07e03e01dc0ed07203781b60cc0567c03dc1d20d905b5d008003f41e20cd05000b402200d8003e41e80d706382e34013407803801800b40540290135d005b027013003e01c00dc06402601000580117403880e104c80bc05a011d625d02aadfa2e887101e202c0146b1070836419205602a6b10e204600aa02000f8067b51abcba05559401a006e030014804400f74025c072037019009e03e01b80c005e02d0090012000f1070837819a0a004ef40376955025c06e03200f807603001780380096a012004f017804801e004cba1c50428196d80dc06702b80f807003701900c005e00eaa804f00f803c009c509d00f807803b01900a8035e20e707202f816e0af0550246e80710120061010df80e203c40ca025ba409e04e02400c20218003e41e20ea07202f816e0af01b7101fe0fd078f203781a00cf065032415e0aa04d0230109bc0d405f02ec14009f04702135019e0be05d828013e084e2030013e099048ff837c1ba0d904f4001f80e106f03681a80d00660327b81c80de06a034019e0cd047013a000fd07a037c1ac0d405e4001e20ec072034015e0adba055406a033c17c0bb050021002200f0027101e20af056f101f20f10600047880e104f82679016e0af055829c109fe0f907203841a80cf05f5d007f837c1a801ee2038413a099ee07203781a80d0067832411c04eee07202f81760b00578238109dc0e406f035019e0c9048821009d0007083601a80cf0648283880fd07c83c6e8071003c01c0084001c20cd05d8274123c20dd06b0336000f907883b81a00ad048fc83c41c20cf05682478809f04e8247880ff07c83c7e41b40d904cf1019a0af050027c13bf20f107503a6000e106f03501a00c905002777c1a80b8050026c1320948003c41d00d406783141600848003c41dc0e406803341600a9,0x151b14d21447140b1398134e12df124511ec11c7117b112f10d610a4104d0fa60f4f0eb50e5c0e2a0da00d610cfd0c9a0c5b0c1c0bd00b5f0b2f0aa50a4209ec09af097309020892083b07e40757072706ea06ba0671061b05dc05ac053c04d90469041203e203a30359032a02d3028a025a022a01fb01b10182011e00c800640000))) else (if page < 21 then (if page < 20 then (0xe106d03641930007e83b01c20de06e03401920bbe201d80b00380178080032014003e5d0e2833019006a0334001e20ee07603401800ae05602434013c09203801800a4048020008803aaa044009e04d01800b40400110027142000fd07c03b81d20e407083501a00cf06682c41500910425d008f027813005702780f80440200074001fa0f1067831415a091c6c554057027809e00f0026342aa04b815c0ac05401fc09e03e0070013ab1cb42580fd07883b407803001780b40490007c83d01ce0e0067831c18b0007e83c41cc0bb05782ac07755023811002680f006002f010007403401100471025810007e83c41920af04880c005a0248003f41c20de068027c13babcba05550700182000f907203841a80cf06282801090007e83841bc0d004c8246e8044013c09c048013c09a03001072035019e0ca06483181800af05082781380980425540880140092030014808003e01100276a357974025c06f033019007c03701780a4022004ba411c04e026012003c010006802000ce6064031c12f980cb04e024011a084be05c02dc1640ae054025811e036ba011804e026007002900b00472e83301900c502a81178a0f80660320130039014eb103f81bc0c804fa701b80bc04f025012408a00e004f2035019e0cd06582f816e08401b6c032016e0a8050026412809004265e06002d80fe03f00fc600ae04701c0080032014eac6af039ca00f206701b80c00520248c81740aa03c01c00925806c01d80c005e02d0067703781ba0d906a034019e08e0274001fe0f107703a019a0b0f807b83641a80c804c65d0e283800a204f008d4026012008a02c00e004801a00a00300135887141f206f03200bee8071025c11e01800bc04c02000f804400955038812e09400bc052011007eaf07f017c0a804f00fdd02aa801fb51abc29c0ce03701900bc054028013c09200eba01c407c8384181550047c409d01fc0d602d00d7e83dc1ea0ea06d02defc07102200af028008002200e0066e03341780bb04e825011797438a0cc06401975881fc0be054027c001f00f107703ac1c80c805802b415174013c09c02d806f141780ba05802b815a085,0x1890186117f0177f173316c2164615d315071487143013d7134a12bd125911f5115b10d01079103a0fc90f720eff0e5b0ddb0d340cb40c850c3c0bcc0b660b1a0ac30a840a1309a3093308e70890086b081407ca0773070306ac06630617058e054204b5044f040303de0344030502ed02a3025a01e7019101520113009500560000) else (0x100070835019e0cd04c82476183f81c005f027807fab1c0caa812e037019007c03001780b403e004ff07e83901c20d406782fa3c05e02780f805e02000f806bfc1a80cf05d828013e0848f018409e03e017808003e01a8003fc1c80d406782ec13f974ba01c508f02700bc03e010007c03200ecba1c5070017c09e01f8f013c07c03b01b80bc04001f00e8067b01800b404802000e80640177e8ba255409404601580a801c00c004001900a00280092c01e00c005a02400d802f2e955038a12e03700f806e03001780b401d0007f83901a80cf05d82dfc416e0a9050026412208501bf101fa0f1070827412397438a0f1068833c0c1e20e106782b4132091ff07c83c41c80d406782dc15f880a904e824410be20c905b82a41220858003fc1e20e406a033c18a0af0568213ab1c0cbf455409702b015006402780f806002f0070013901bc0dd067833418c0c5057821358197438a100070837819e0a004cf5638198d0aa812e05b02b80dc06401f00c001c004e203f81ac0be054825812208e043f101a80cf050027c1232c03d81ac0780300168093c41ce0c905b82a41237403880c0048808802e00a00276b0e204d81fc0f801f009802d5f806e01f00b80280097403880e102a8057001700ae05602a414c0a40480223880e706b82f81700a6043dd00e203d817c0a604f005fb01760b0056824410d6e0a004c8250122087e2030015c09e01fcc82441140898003f41d80dc05d82c015a03bdc06801f00c005e02901300380112f03e81b80d604f02680ec055c5056824404374013c09c04c00871a02d815c0a8037013c07c038018009003e008ba011804f027013005801be5d0e28330190005c681c407880b80599783880c0030808403b55038812e08e01b809e030017808003a011cf064830017c0bb05b82bc1580a604c8240109c408e008003e01d00a00338807f03c80bc05201f00e80678812902a80e004802000c8022e8155023009c04c00e0040016008802be4198090030814788061010807ee8071012201c00c5f80540260120009fd07b03d41d40e905f02dc164096,0x17e5178e174216a8165215ee1598153414dd14501404138613251271121a118d113610d31089103d0ff40f910f550f0c0e8e0dda0d6a0cf70c500bdf0b950b3e0af50a8f0a2909dd099e092e08d7087e083507ec07af0780071c06ad0649061905da054004e704a80469041d039002f902a2023e01da015a011e00ee00af00700000)) else (if page < 22 then (0x1c507e83c419a0c005b82bc13e09c04c0242aa04400a004f02280c005202000e8046000ff07203781a80b7057fe83c41c20cf04f8266fd1744aaa1c409602bc13007001e00c003a018008eb10e203e40c0020e2035019e09f04d02641098d83880f101700b00517e03880f101600a2fd07101e20af01600a220030013808002200c003dd02aa802e3e04f02680a803a01a007002eaa047c1760a004e824410804f0268124076037016808003e019e046af2fc155038811e050027412208402c013c09a04901f00b404001f00c805aaa02ec14009d04882100320150054001e20e106482dc152091ba01c408e03841a00cc0580278132091044021004174038811c04f02440b802000c0033e01d60e906402a2e8071023809e04880800300140067c03a41c80c8054025811c088043dd00e2047813c09101f00800300160074001fe0e1068033418a0a004cc001fe0e1068032418a0a004cf102000f106a032018a0b00488213880ee06f03501a00cf066823810974023c09e04e02600bc03e01d80dc0410007f83e81ec0f107202fbf41b60c505d827410b74023c09e04c00f806e02000d003be01c00d406402dc14009904a02238810007e83c41a80cd04e82501199741980c8030814409fa00ce04f01f00e006002f014809001df20f107203841a80cf0648314122084027fc83c41c20d4067827412397438a0f907883501a00cf066032010807ef807483901900c70547883b41a80c806282b4109f20f1070835019e099048eb132e955038a11e06a033019005e01f008003e01d0076b12fd04b81580a804f019009e03e01800bc0090007e83c41dc0e406802b01520918003901c20d4067831413a09104270834019e0c504f824410bc508003e01e20e1067827c138098048c001fe0f807883ac1c80e1068033c19a0c88003e01c20de06b03501a00cd0640262000fd07d03b81c20d606a034019e0c906282ec1640ae05602380750007b03b81bc0c005f82d815c09ed5e1c507f02780de04f017807b5783f80de06402780bfc41c20cf06282a4132091aa811e02f013c07c037010007c014004ff078838419e0c504e026412208efd078838419e0c50568246aa071417c0bb05b82b410801f00e806c00997438a0fe02f813c03f974ba01c508f027010a04f01f008003f740aaa073e2038419e09f048e362aa04b815c09e037013c07c03b01800bc00c004ba40e10508244038018,0x1b8d1b021a821a2b19e2193b18fc18a51859181a17ce1777175216ee1620151e14ab145413ad133a12fe128b121b119b113710d310620ff10f710f1a0ed10e5e0dee0d7d0d310cb50c2b0bd50b480aff0aa90a53099f09050894082307cd074f06c40646056d04fc0496044a03f40374030402ae022101d50155013000f3004c0000) else (0x7101e20e10568274123c507e83e41e20e1066fe83e41e20ee06802c23003700f80640220059600ec05a029008802e3803b00f8074022005e201b80d002f01680a6dc1600a9052024410f1c030813405a01d00cc001f20f407883601530007c83d01e20c904ceb832416e0a004c8252aa071005e02d0148047e41c20c004f8277f41f20f107482ef341920a004e8267f01800ac04e00f78b1ac0cba1c58003fc1f40ee06a033c16f974aa81c5088021409e0300148080023fa0f107203841a00af054f141c80de06a034019e0be05d82dc15e09d04200e806d5f823c05e02780f8076037010007c022004bf40f105882bc058028aa81100280134060029010004401d97438a06402a01300900220050018009f20f106783141600a9008fe83c41600ad05202332e955038a110045013c098030016808002200aed61c407881e0041dac3880f107703841bc0d806b03501a00be0104a019e0c906002f81760b705782b013209001c00c0052011002f6a357974038812c09404781dc0e0057815007003001680a404001f008f6a357974038811e08c038004001f00c8047fc1fa0f9070836413bfe0f107203841a80cf062828013a0848003c41dc0d006483141800ae04c8240112030f907883b81a80d0066031415a084008c4009a03001780a4040019008803a000fd078833414009d0467101e80a404e82662004d02480c00520200088032aa04780bc03b01b808003e0110025f809604001e20ee072035019e0c5054821006002400e80463c05702780f806e02000f8047fc1e20e4070833c18a0be05df02357847823807d02780f804001f00e806801d550220050027811406002000e8064023fc0f906002ec16e0a404a0046aa047009204501e00e006e03001680a404802000e8064028004fd07c83c41dc0e106803001760ae04800c38a10007e83841b60be05e02ec1357e025810007883b81d00d005780c005201d008e5d2aa04401980c802780c004001d008803b2e955038a110042813c06002000e804758974023c0d404f01fc0a803e010007401c004cba1c504281300910007883b81a80d006282b4152084bf45d12aa04741580a801c00c004001900a0028009fe0eb070836c19e0cd04d7c83c41c20cf05782b4023ac0d0e11c07e83841ba03b01000740320118003c41a80d0067831415e0a90426b12e91554130018,0x1ae71a9d1a531a0a19c01976192c18e21899184f180517bb1772172616ea16ae16721636160415ad152d14d714251398134c12d91259120311ba112010e110470f7b0e930e060dbd0d400ca80c2b0bba0b630b260ac20a4f098e092a08c7082d07ad074a067c05f2058104e7045a03da03400301029001e90193013d00b0003f0000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x34014007002d014808003a011004740376955038812e09600bc05a011b805002680ec06002f00f8074023c08d5e5540e204bc0c202900e80678a07d03701ac07603701800bc01da00b005001800a4040019008803af013c09a03e01d80c003e01d008c001f20e1067831413e099027cd80ec05701f00dc064029003ff83c41c20cf06282c01520848003c419a0c905b82c0152091fd07c83c41dc0e8072034016f0007f83e41dc0e406a02bc13f00078838419e0c504e826409f8d8bf20fe06002e815c09e01fc001fa0f107302ec15a09101dfc83c41c80e106a02bc122084aa81c409780c005201d00c80478812801800b405201d00c80478a10007e83c41a80cf06482c3811abc38811e030815003e00eaa811104280ec06e02d01480472f83f41f20f1070833c118088ff07c83c41920a004f0264129550388057016807c03a01900a6501d80dc06002f01680a401db80a003e01780b4040011005d701a007603701780b405200eff07883901c20d405b82be000ff07703901a80b704fca00d004901b80a4048007d6065d080038419e09f04cf8838416e0a904c824406f0007f83c41c80de05d82de300790248080032014008f101700a9050027413208594019406e03001780a4011c4070030013c09c0108072000fd070837819e0cd04cfe83c41c20cd05d82801230007f83b81c80de05d82df1a07102580ae0560134053fa0f107083781920c50504001c20d4067832414009db001f40c204f024807c0331c01e00b403a01a00c80466c0b603c815c07603700fc700b804d01d807c03a0118003fc1fa0f9070833c1932c035813407603001680463805c02680ec03a019008c780fe04f01d807c03a011cbe1c508003f41e20cf0587100fe05b015008003e019fd07883b81c20cd054fc83c419e0c904c821f88100078833415a091e203fc1e20e40708353fc1fa0f106782dc13f1c02680ec03e01d00cfe83c41c20cd05d82c3c41d40b7054824410b8d03880f104800c405f9e0c905b82bc132087,0x17021693162015b1153e14cd145e13ef138b132712c4126011fd1199113510cf106b10080fa20f3e0eda0e740e0e0da80d450cdf0c7d0c1b0bb80b620b0b0ab40a5b0a0509ae0957090008a9085207fb07a5074e06f5069f064805f1059a054304ec0495043e03e70390033702e00297024e020401ba0171012700de009500490000) else (0x35797e01d80e005e02b411e08c042013c07c03701800bc05402901000440140080027101bc0d4064827c13208e0426af2e807101c004f01f00c005e02901000740360110066af07f013c09203e01c00c005e029013008002397838811e067830015e09e04e024011e03e01680a75807101f00f107203801a80d0067830015e09e04e024011c03e01800b6e8071023e0f105780c005a0290100074023c407e83e01e20e407003501a00cf064831015209fe203f41f60f1072033c15e09fe203d01780a904a02163005802280e0040019002f101f40f605f02e015e09d04c8213681a80c905b826410bc407e835019e09f04e8213880f6070037819e0c0057827c1380900425002680f006002d01500900400110074001fe0fd07c83b81c20de05bc001fe0fd07c83b81c20cf05dc001fa0e1067831413e09dfd07582f81760b2055026b581974aa81c5088013c06002000c804401d74038809d00f0063880fd06682b413b0007e83d01b60bc04df6a357974023c09e04c015009e03e01000440090007c83c419e0c505782a7ab1cb42000ff07e83e41e20e4070035c1a80cf064031415c0868003fc1c80d406782ec15fc508003fc1f20f107203801a80d0067830016e0b105702b01210007e83d01b60cb05e7f83e41e20ee07583501a00cf06282ec15a084008fc83c41dc0e106a033c18a0b004255408f017809e03b01b808003e004fd07883901c20d40678314160084eac7032aa04b822006e032011407c02f016808002200eaa807f03e81e40e406e03201780a802f01680a403e004d5e12e03901b80c804f01f00bc05a029011007c009740aa806801d80dc06002d014809804001d00c8013fc1dc0ea073834019e0ca05f82b013e09a0460213ec1f20f607883841bc0d406802dc15c09901b5d00e284401980c8060013c06002000e804401dabc25c072037019007c02f01680a404400e0027203701a00c803e01b80bc05a0290090038009d58e06554097019009e03e01d80c005e004e0465d2aa071429c06e028013c03e01b00bc001f20f606f03681a80b705702a01320368003fc1c80e106a034019e0ba057827f58955038a12e03700f805e02d014803ae8071013c09801680a40440200088016d80f206e03380f806e03201800bc01d55023805b02280f004001d00c804400d0007f83e41d00d805b027813208804355409704a00ca03b01b80c005e029008c001e20e406a033c18a0ad05482125811c01800b404802000e8050017550230029010007c0320140050012aa046007e038014807c03a01b00cff83b81bc0d0065031817e09f0426c028013407802d014808002200eaa81c409404600600290100064015c20cc06482c014009c04c8244109fc0fd07c83c41c20c904801e00c10007f83c41a80cf06282c015a084f907883901c20de06a0314140084,0x203e1f2f1ecb1e171d7d1cd61bee1b611abc1a581a0e19b7194618fd18a6181b179f173b16d71680162a159d155e152114d7143d13e6131812c111f511ab1107109710240fb40f000e4c0da50cfe0c5a0bc30b290a8f09f9096c08df085407d6075606d6065905d9055b04db046a03f90386031302a3023401c1015100e100700000)) else (if page < 26 then (0x1ac4aa81c409483e00f807001800b405202000e80472f07101e20c005782701300900148080023740aa81c4097838413a03e01c00c00235503880c004f027013209001780a805202000f8074023c08d5e5540e2015805e02a014808003a0190088023ab1c0caa81c40bc83900f202f0148047ab1c0caa81c409b83900f202f0148047ab1c0c38810007e83c41c807f03c81d409e04d0168033ab1c0c2000fd078839017607903a81ab58071019c0c0054827813005e01f00e006002f016808003e011ba05540e204b41c209d01f00e0060011bf01c406002a407c03001780b404e02000f8064022004bf410007e83c41c80e106782c00580288003f41e20e4070833c1600a9aa81c407882bc0c204f01800b405202000f8046e815503880f105f02bc07003001680a404001f00e8044015d58e065540e204b82500e403c80f805e029008f100e80300148098040011007002000b7e0aa81c4097030015209904200c005e02d010007c022004aa81c403a00e006002f016808003e011002d540e2014006002f014809804001d00880380135500a003e01b80c005e02a014809804001d008803b1a07101e20ae054814006002000e804401df40f107703ac19e0cd0557141fa0ee07203501a00bb05b827c1097e0ba00a804c02400c204f01f00dc06001f008dd008003f41f20f1062828013e09000e00638a10007e83c41c80af05682138a0f807683a41c80de068033415e0a80425fa2e887142000f106a034010803101780471a07142000f106a034015c09004200c7ab1c0cbf45d12aa04b81e20b1037019007c02f0070013b587101fc0f807702c015e09b02f00f803e01600777039017c0bb05b82c015e08ee203f419e0a004f8277880fd07882b413a091fd06b035019e0cd05d827eaa833818004ee806ed2aa07100bc02f016808003e019008e5e0e2030013c09c01780b4023c407e83ac13e0860427883a81c80b7054829012355038805002680f806002f016808003e011aa81c402800f806002f0168080032011006002aaa071023e0f105780c005a0290100046aa013405a00d0036340e203c405c028a003b01800bc05a024010004401755038811907882bc07003001680a4040011aa8110030813405e02901000472f071018009c0108047f41dc0eb06783341760afba01c4060027c030010aa803b01800bc05a02000f807401f55003a011006801a000f1077030012003e01d80c005e02d013008002200e00663409780ec06002f016808003a0110035540e203b81600af048817809e04d01f00a404e01f00eeaf2e807101dc0b0057824409e03e01800b4052027010007c03bc4078839015e09f048dd00e204b006002d0148074022009ba01c402780c005a0290100074022008cbc1c407f03f41f00f107203801a80c906002a413e09c02780f806002d0138047880fd07203501920c0055027c13208f,0x20c1201a1f8d1f0d1e591db21d321cb21bfe1b7e1ab01a30197c18fc189817fe173d16a31625156414d7143d1396130912b31235119b110e10aa101f0f920f120e5e0db70d540d0a0cc00c6a0c380bab0b450afb0aa50a18097e08fe08bf088008110784071e06d2067c063005bd057e04bf043f038b02bd027302000180007e0000) else (0xc00560240058010c0056027805801ec005602a0058028e006002b80c002ec0057027805c01ec005702b005c02cc0057027005c01cc005702a005c028c0057026005c018c005700b804797caa8110062813c08a030014808003e0110026b132f07141c00c005d02d81580a804f024007c020d6065d0e284001fa0f107702c35807142000f107203501800a90177141f80f1072038418009103e00fc05fac4ba21c507f83f41e20e40708300122079017eb132f974038a0fd07883901c20d4060024407c02f010007f2e974038a12e04e013c07c03001780b405202000f8064024004bf45d12aa04b01580a8026811407002f01680a404001d00c805000955025a04d01f80f0070029010007c03a019e283f41f00f1070837813e091e283fc1fa0f1072030007e02fba010007e83dc1a80bb04f02440c2021d6065d2e807141fe0f107203840420118003f41ec0e106f035c1a00c605b82672f87141fe0fd07c03c41c80e106002b8150090cbc1c507f83f41e20ee070830015009001f00bc03dc507f83f41f00f107203841800a904800bffc1fa0f807883901c20cf06283001760ae0487f83f41f00f1072038419e0c506002b815209e0486362aa01fc0d004f01f00ec06002f014807c03a011d601c507e83c41c80e106002f81760b705702a413c0908003f41c20de06c83401330007e83b81d60da06782ec15a09e04e00ebf41f00f107203841b20d406783141760b70548263f81b009e03e01800bc05a02a00700338a0fe07e83c41c80e106002e815209001f80bc03d97838a0fe07e83c41dc0e106002e815009003c80f805e01ecbc0fd078838419e0c506002e8158090036013c07c030017807b2f07141fc0fd07c03c41c80e106002ec12003f017807b8a0fe07e83c41c80e106002ec15209001f80bc03dc508003f41c20de06803241800be05d828413c09804875638184b81e20c005882780dc06401f00bc03c00e0026b131a07141fa0f107203841800bb05402400dc03e0178078023ac038a0fe07e83c41c80e106002ec15009001f00bc03dc507e83b81d40e406a03401800bb05b82b81580a904f82438a0ff07e83c41c80d406002e816e0ae04e82401090007e83dc1e20e405d82b4153fe0fd078839019e0c505d827fe81b80d604f02680f807602f014803b5807101e20e4060024409c02ee804f01f00f007603801900bc05a0290130053f41e20e407082ec15a091d6068707e83c41c80e105d82a412203e01d807c03a01900b7e83c41dc0e407082b01520918003f41c20d006782641237807c03b01800bc05a026010007c03400e8003f41e20e406802ec1600adc681c4078839012202e00f5d00e2030003c01800870232f15503880c003080bc05a029010007c0211c01d80b404001f00e8017f41e20ee07083341920bbc681c407880c4052011,0x202c1ff01fb41f781f3c1f001ec41e881e4c1e101de11d471ca01c3a1bc71b491aaf19ee1920184517b8175416f0167015f0157214d8143113a6130f126b11c4111010b9102e0f8a0f0e0e690da80cda0c260b810acf0a1b094d089907da073506d1066e05f2058c04f604a003df037c0325029c023801df019300f900a2004c0000))) else (if page < 29 then (if page < 28 then (0x63506002e80759781800ba01d70837418009e03e013003df20d906483000c0018c004f008c03d800b605400d8051800b604e00d8039800b605600d8059800b605700d805d800ba05600e8059800ba05400e8051800ba05b00e806d800ba05700e805dfc0c003f008f80180060011e0010207e03e01c00c1c00c003981830013809800e00630013c09c00f00730013c09800f00630015009e014007b0013c01e009e002e813803a00e64030015c0480177e038018007c0307f03f018007e03e7f038018007e0307e03e018007c03c7c03801800780307f030015807e01670030015806001666030015804c0167f030015007e0147f03000fc073c005701cc05d8009e039807bf81900c003f0123e01900c003c0123801900c00300123f819c0c003f013bf019c0c003e013be019c0c003c013be01980c003c0133301800ae02600bb3018009e026007bf81800ba03f00ebf81800ae03f00bbf818009e03f007be01800ae03c00bbe018009e03c007bf01800b603e00dbf01800ae03e00bbf018009e03e007b0008103f01e00e0060fe07c03000fc078cc06002a0098028c004e0240038010c005d0240074010c0057024005c010c004f024003c010cc0600240098010fc06002400f8010c00540240050010c004c0240030010,0xec70e950e630e0d0dc40d950d590d1d0ce10ca50c690c2d0bf10bb50b860b570b0d0ade0aa20a660a2a09ee09bf09830947090b08cf08930857081b07df07a30767072b06fc06cd069e0662062605ea05ae0572053604fa04be04820446040a03ce03920356031a02de02a20258021c01e001a40168012c00f000b40078003c0000) else (0x38a0f107083001740b605602a013c09804801f00f205e01f00c003e011e283fc1e20e407083001740b604f026012008403e01e406002e00f80478a0e106c83001740b605602a013c09804801e407c030010007c02397cbf01c5054027813003e01d80c004001f008f141fe0f807883901c20c005d02d813c09904802100f8030017008003e011e283fc1e20e407083001740b6057827813209004201f007c030010007c023ac4bf00d405602a0138054028013c07c02000f804400997c38a0f107082800f997caa81c508800c0040019008c4009e04d010007402200e004554088013c09a0200088038010006cbe5540e2844006002000f806402397caa81c508800c004001d008f142380fe06002f81760b704201f80fa04d018008003e01d008e5f2aa05382200c504201b80bc04f02280c004001100700138a0ff07e03e01e20e4070830016e09e0480212fc07142000f107203501a00ad04201600a0030010006402200ee283fc1f80f807883901c20c005f02d813c0990427141fe0fc07c03dc1e20e407083601800bb05b0240109c507f83f01f00f107203841ba0c005702b0120084c681c505b02b015009e04c02400b003e01000475884780a804f01d80dc04001f008e5e0e283001740ac054027813809002e00f8040011e283fc1f80f807883901c20c005b028013c084fc07c03d01c80c005d02d81580a804e0260128084e284001c80e106f03501400990427141fe0f1072038418009e048008402374838a0ff07883901c209e0480210043f00e006b03501900b8054028013209404802135897e423c0c005d02d80a804f010007c01d974ba01c50b0838013c03e01800bc040011ba011c06f02f814209f04c82380c204d008eb006002b00fa05002680a40400110076a032416e0ad0500274132084bf055408802b01500500278080023da8aaa0c0d6265e0e284b81fa0f906603201800a404a019007c030017804401c004cbc1c40600070030010fe07e03001200850100043880fe07e03e01800780105550600240021c406002040c2023c0057027013002e00af0033818009e03f817f5803301800ac03e81b72f071018009c00e65e06002400215541f80c003e55506002b805d55418009c00e555060027803d55418009800c60027812004f017803f8a0c004c0214031980c806002e8075c506603201800ae0177141980c806002a0051c507003301900c00307141f80cc06403000f9c506763706065e31a83032e03038a04e,0x1c461b601a7a19a1190718141721166d162115bb155714e41471140b133f127e11e6111810730fc10f1c0e820e0f0d680cd00c2c0bbb0b3d0abd0a260999090c087f07ff079c07290704061c05d0057a052304f104b4046b042203d6039703650333030102cf029d026b022201e501a9015f011500cb0081006b0053002e00160000)) else (if page < 30 then (0x1c507c83c41c20d406002b815009101f00bbf41f20f107703901a00bb05bff030016c09e01f80bf2f07141c20c004881fc07e02fcbe1c507c83c41c80de06402f816e0b2048f141dc0e406f03501a00c805f02e016e0b205702a011c084e5a0fd06002dc15c07f02680fc07003001700b405202000f8074033fe0f107203841a80cf05f02dfc41c80d406783141520a0048eb12e887141800ac05402780fa07901f00bffc1e20e4070835019e0c5050027012208ef206702780f807003001780a404800ef1072035019e0c50568280123ac4aaa11e060027813805602a013c07c02f01075638181f40f206c02780f806e03001780b40540290137141e20d406002bc13c099048c001fe0f607703781800b6057027b2e9740aa81c504e01b80bc03e01e00bc05202000f8074032004bf45d10e283fc1e20e4070821006202f014f0030013c09c04c0087c41c20d4067831415e09d048f142000f907883901bc0d0066832015e0a004e8264120084cbe1c508003fc1f20f1072030016e0990486b10e283fc1f20f107203841800bf05b0278120011cbe1c5060028413c06001d80dc06002d014809004001e00c004758974438a0ff07c83c41c80e1060027813009001f00dc023c508003fc1f20f107703841800bf05b02b813c099048021358974038a0ff07c83c41c80e106002d813c09804800f8023c508003fc1f80f907883841900c00548278121978aa81c507f83e41e20e406a030015e08402f014006e02000f804400997838a0ff07c83c41c80e106002bc13c09c048017007c011aa81c50b081840bc05001f00dc06002000f8044009ac0cba5d02aa071422009e04e024006002000e80478a10007f83f41f20f107703841800ba057024007c01ee283f81fa0f907883901c20d404802100f1ac438a0ff07c83c41c80e106002d813e09c04c02400fa011d621c508003e41e20ee07083501800ba05b02b813809804801f407c020008eb132e98d038a0b605702140dc03e018008003a0110076b132f87141800b605702700fa03b01800b8040019008eb00e283fc1e20e4070830013e09804801f406e02000e80475807142000f107703401800ae05402601200370180080023c507f83c41c80e106002d813e09c04c02400fa07900865f2fd07142200f105b82bc13e098018008003a011d6211107082f813e08e03c80f007602000e806401997caa81c503c81b80bc037018008003a019008f141e20e407083501800b604f827012008403f01f00f202e008f142000ff07e03e01dc0ed070834017409f04e8217c41c80c005d82dc13802c0140072fc07141fe0f10720384120084018ff83c41c80e106a033c17609fcbe1c505b01f40f203e01d80dc06002f0077f83c41dc0e407083781a80b704fdf82aa07141c20bb05b827c1380980480210078038018004401d7407a03700f807603001780a803400ed6065d0e281f40f203001000740320110077141e20e1060027813208503e00c005a029008fe83c415e0ad05202338a10007e83901c20d406802dc15e0990425540e284402000e1068030013c098048017809003e01800b404001f00c804401197c38a0f107082c00f98d038a0fe07883901c20c005b02c415e0ac054027813207c03c80fc06002000f8046000fd07083781b80d004ce5d2e807141fa0e106e817807c03c01b80c005202000f807402200ccbc0c005d02d807e01f,0x268525fa2597254e24e8245b239c22c1225e21fb216e20e4206820051f6b1eb71e531de21d141c871c3e1bdb1b1c1a8f19e8191a1859179a16d916411559149813f1134a1298120d114c10570fa30eef0e2e0d6d0cbb0c140b6d0ad30a07096208f2087f081c078f071f065105d4054704af046603db02d9028d017e0127004c0000) else (0x4001f40f907883a01b60d006783241760aa05482100b203ad6265f0e283e41800b6057027812007603801a80c205a028012007c03001680a358974013c09003701900c205002680f806002f0168038009c507c03c41c80e006a0300109740aaa0fc07c0300102061ba01c507f83c41c80d4056827c10806101080478a0f107203801a80c00488212e80fa06b01f00ec0640300168092aa04bc2000f107703400fa07a030817809e04501f00c005e02d014808003e004d620fe07e03801030007883b81a80d006282a4122084e284001fe0f106a02b4122084fe07e03e01c00c0040eb107e03e01c0081e283f41e20e40700350180084aa805002780ec06e03001680a404001100255409604a007603701800b40520110026b12fc955038a0c005d02d80f203e01800b4052024010007f5897e438a0c005d02d80f203e01800b4052024010007c01d974ba01c503601980c805e02d013407c03701800bc05a02000f8044009c507f83f41e20e4070030015009f04801e407c02fe284001fa0f106a03401800ae048021006374016c07602f013c08a03e01b80c005e02d014809804001f0026b132f07141fe0fd07883b81a00c005d02b81580a803c80fb8b9abc38a12808003f41f00f1072035017c0bb05b82b015008e04201f80c803001780a40490007e836c1760a004ee5e07883901a00cf06002f815e0a804f02601200840280038019ac02000fd07883b81a00c005702b012007f02780f80760300077141fa0f807883901a80c005f02ec16e0b1057024011c084e283c41c80e006a030007f0007e83e41e20e706882f81760af04c823a000fd07a03a81980cb05e022a000fd07c83b01d60de06a030017c0ba05b827c1320940470228111fc0fc07c8380180090040e5e0e283f41e20e406a030015c08403f80ff0812406e02f01680a403a019e284001fa0f807883901a80cd05f02ec16e0a80470213b583f81f0081030eb107c03901c00d406782f8103e20e406002031a058416c0ae05401b808a03e0187e83e41e20e406f03501a00cf06282ec11c084cba5d00e282700bc03e01780b405202000f8064011ac4ba011e04f026010805402780f80760200026b12fc07141e20e106002dc1580a804f027013003e01800bc041f20c505b027813a09904882172e974038a09c02f00f807002f01680a404001f00c804b8a0ff07c83c41c80d40580213ab1c0caa807d032017809e04501f00e005e02d014808003e004,0x1bff1b401a3e197d191918c0182617c217521650161115a0153c14f314b4145013c31343128211c110d910340fa90edb0e1a0cf10ca70bd90b0b0a4c09f5096a0906082d07d7074a06e8063605f70591056204ef045803b10317024901e6013200ce0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1969 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10111 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x10602010008018200080006000000001000000000020000000400000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10112 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10112 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10112 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10112 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10112 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10112 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10112 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10112 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10112 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10112 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10112 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10112 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10112 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10112 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10112 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10112 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10112 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10112 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10112 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10112 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10112 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10112 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10112 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10112 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10112 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10112 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10112 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10112 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10112 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10112 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 49, refAt (1920+i.val)<10112 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1969) : refAt i<10112 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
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
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10112, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1969) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10112, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1969
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe787008039e005a00e7832a8039e063a00e7818d8039e057a00e78073803ae071200eb807580cc60dfa0331838580cc600ee0331804480cc60c520331857e80cc60c1e09a2815ec3804057b002d015ec1964057b0495015ec0c6c057b09a1015ec30a4057b0a27015ec026c057b00cd015ec190c057b0629015ec0cc4110502ab870380aae085a02ab821480aae0cae02ab83a380aae0caa02ab870480aae11e602ab818e80aae092202ab878980aae063202ab82cc80aae121202ab83d280aae049202ab818280aae052e02ab818180aae1e0602ab810480aae161a02ab817380aae1c0202ab818d80aae0e2a02ab83b480aae0f8a02ab82f980aae0f4202ab84d080aae0ce202ab84ae80aae055602bd821380af608ba02bd821580af608c602bd81b080af600ce02bd83d480af61bfe02bd81a780af612b202bd851380af6019a02bd808980af606de02bd83c880af6137a02bd81c28220a05570e070155c10b4055704290155c195c055707470155c3804055706550155c1f140557095d0155c1da4055706710155c1c54055706590155c1254055707530155c25bc05570f570155c0a9c055707750155c206c1bd102a783e280a9e1c0202a7818e80a9e063602a7804d80a9e02260e62812dc3d6c04b70e09012dc23cc04b7031d012dc124404b70f13012dc0c6404b70f45012dc3d5404b70f1f012dc018404b7015b012dc090c04b70599012dc0a4404b70297012dc2c3404b708ed012dc217c04b7051f012dc3c0c04b702e7012dc380404b70e07012dc179404b70d8b012dc118404b70e1f012dc36ec04b70d79012dc37bc04b70e05012dc109c04b708f1012dc10c404b70715012dc1f1404b70435012dc18ac04b70495012dc3d5c04b70d71012dc374404b706f7012dc1a0404b7007703044090e1c12024384798090e11da024387898090e06320243842f8090e0a3e0243818e8090e0922024384fb8090e0486025b84708096e0996025b81538096e04aa025b812d80aae0a0602ab82c4830ca04870f030121c141c048703c50121c3c4c048703190121c3824048708f30121c0c74048704910121c27dc048708ed0121c217c048703f50121c10140487029d0121c3034048703d30121c08dc048702430155c08fc055705830155c2db4055703bb051b4056e00c2015b87ad8056e1e26015b87aa8056e1e8a015b878f8056e1e06015b81738056e1c12015b84798056e11da015b818c8056e10be015b818e8056e0922015b87938056e1c02015b87018056e085e015b82198056e096a015b86238056e0556015b85ad8056e045e015b82cc8056e161a015b81818056e052e015b84848056e0f4a015b81828056e057a015b81788056e11c6015b86128056e05ea015b846d8056e0452015b870b8056e02b60347821a80d1e0e320347831e80d1e08620347870280d1e1c46034786fe80d1e08560347821380d1e0bd6034783a780d1e0ea20347834080d1e10b60347802c80d1e0c02061c80adc380402b70e1700adc236c02b7031b00adc380c02b7049500adc191402b7060d00adc10e402b7013f00adc056c068f0e0501a3c388c068f0dfd01a3c10ac068f09a501a3c109c068f05eb01a3c280c068f074f01a3c1d44068f07ab01a3c21cc068f0bf501a3c0164068f0347024cc0de41e15015b83228056e1c02015b870b8056e11b6015b818d8056e1c0e015b82168056e1c06015b838a8056e0ed2015b83dd8056e0f42015b82f98056e1342015b83388056e0932015b822e8056e0f52015b80358056e02b604a98513812a601f60414824cc380409330753024cc1d3c09330751024cc390c174d02298703808a60bca022986c5808a608c2022986bb808a61bce0229873c8381200c30f5b0030c3c4c00c30f550030c3d1400c30f1f0030c3c0c00c302e70030c382400c308f30030c23b400c303190030c217c00c3031d0030c124400c30f270030c380400c30e030030c10bc00c30c490030c298400c30a710030c2a6c00c302a90030c0a9c00c308e30030c238400c302f90030c1aa400c309f70030c141c00c303070030c0a7400c302a50030c0f4c00c302290030c359400c3044f0030c10d400c307230030c1ca400c30e170030c10c400c30e050030c388c00c3042b0030c179c00c309a50030c109c00c305ed0030c1d3c00c30a6d0030c126400c307ed0030c236c00c300610254c37e409530b910254c2cdc183104998700812661e76049983c18126602d60499803981266013605608114c3c4c04530f550114c3d1404530f5b0114c3c7c045303190114c382404530c490114c23cc04530a710114c23b40453085f0114c298404530a9b0114c0a9c045308e10114c0c74045304910114c1aa4045309f70114c0a74045303050114c0aa4045308e30114c0be404530f030114c0b9c04530f270114c380404530e070114c10b404530e030114c1254045306450114c1834045304390114c04fc04530229024cc12a409330d7f024cc17b40933045f024cc35f4093309a5024cc10ac09330a6d024cc370409330e05024cc12640de307910378c1e840de309a1037841aa60b3206a9835481e920de30e010378c385c0de30e090378c0c740de30e030378c1d4c0de3074f0378c1fb40de30c430378c390c0de304150378c37c40de3037d0378c01cc0de104a986c5812a618860d748114c191404530f130114c3d14045304950114c1834045304390114c04fc04530f550114c3d6c04530f1f0114c0c6404530e090114c3124045308f30114c29c4045308ed0114c217c04530a610114c2a6c045302a70114c2384045303050114c0aa4045308e30114c0be40453030f0114c08a4095304a90504c3c0c141302e70504c0c74141304910504c3c9c14130e010504c0c2c14130e030504c0b8c141309f70504c141c141304070504c0a74141302a50504c0b7c141303d30504c28241ebf02ed07afc3d7c1ec30e0507b0c388c1ec3042b07b0c17941ec3042707b0c1d3c1ec307ed07b0c29b41ec30e4307b0c3d840829) (ReplayFast.packedGroup 3 0xeb8513803ae00ee00eb807e803ae02d600eb8340803ae0ace00eb80a881e6201cf0f5b0073c382401cf08f30073c0c7401cf04910073c3c4c01cf03190073c3d1401cf0f550073c3c7c01cf00610073c056c01cf02430073c166401cf09090073c1e9401cf02490073c0bc401cf025b0073c0c0c01cf0f030073c082401cf0b0d0073c0b8c01cf08ed0073c217c01cf051f0073c0b9c01cf0f270073c380401cf031b0073c380c01cf04950073c191401cf060d0073c10e401cf02ab0073c381401cf0e230073c37f401cf042b0073c179c01cf06fb0073c269401cf002d0073c0dbc01cf04270073c17ac01cf096f0073c3d5c01cf03610073c039c01d7032b0075c0ca401d7032d03c74039e06c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb87018002e085e000b82198002e02b6000b828f8002e0486000b82cc8002e161a000b81818002e1212000b81828002e04b6000b83d28002e05e2000b81248002e181a000b81758002e01ce000b821a8002e0e52000b831e8002e0862000b87028002e1c46000b82158002e0bce000b837d8002e134a000b80168002e0bd6000b8005803ae0d9a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb87ad8002e1e26000b87aa8002e1e8a000b878f8002e1e06000b81738002e1c12000b84798002e11da000b818c8002e10be000b818e8002e0922000b87938002e1c02) (ReplayFast.packedGroup 0 0x2e00c2))))))
def a0 : List (Nat × Nat) := [(5,0xe283c41c80e006a030015c084), (48,0xe283c41c80e006a0300176084), (276,0xe283001740ae054027813009001f00c005c020), (289,0x38a0ff07e03e41e20e406a03001740b605702b0120084), (339,0x197caa81c509782100dc05e018008002200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcb05a3403e61e2600f98701803e60e3a00f987a7803e6082200f9824a803e60c1a00f9821d803e61c0200f98160803e60e4200f98702803e6085600f98213803e612de00f9818e803e6063600f98119803e6098200f98708803e60e0200f984ad803e60cb200f983ab803e608a600f98706803e6138600f98338803e60e7e00f9832a803e6073600f98704803e611e600f9818c803e604d600f984f6803e6155200f985bd803e60bda00f98707803e613d200f98173803e6068a00f98051803e6014a00f98066803e6022600f98073803e60bce00f982c3803e60df600f981b0803e6185600f98181803e609da00f9814d803e613ce00f98470803e606a600f984f2803e6112e00f98187823f201cf07210073c381401cf042b0073c17b401cf03450073c382401cf08f30073c2dec01cf02e70073c0c5401cf0e010073c0b0401cf0e030073c1c7401cf04270073c25bc01cf031d0073c0c6c01cf02330073c130401cf0e110073c1c0401cf095b0073c196401cf04950073c1d5c01cf030b0073c3bf401cf0be90073c384c01cf03030073c0a4401cf09090073c192401cf036d0073c218401cf06f70073c0c1401cf055b0073c12dc01cf006b0073c2aec01cf05630073c2c3c01cf04f90073c0d4401cf04970073c05a401cf09bd0073c1d8401cf0385027d400e6063a0039818d800e6001600398119800e6098200398708800e61c060039838e800e60e4200398702800e6085600398213800e612de003984ad800e6092a00398229800e60c1a00398700800e61c1a003984e1800e60ce200398228800e60cb20039855e800e6074a003981d0800e6058200398793800e61c1200398479800e61e26003987a3800e61e2a00398222800e61e2e00398097800e611da0039801c8039e1c4600e780308039e01ce00f9868f803e61e7200f98709803e601f200fb810682d2201f305e7007cc0d3c01f30e01007cc0b0401f3071d007cc10ac01f30427007cc25bc01f30701007cc256c01f30659007cc125401f30757007cc1cfc01f30655007cc0c7401f3031b007cc08cc01f304c1007cc270c01f305ed007cc192401f300a9007cc0db401f30963007cc307401f300a5007cc033401f30113007cc198401f30b9d007cc030c01f30b0f007cc064401f30393007cc181401f300ef00854039e0bce00e783ab8039e085600e782138039e1e2600e7818c8039e0a3e00e7876f8039e0e9e00e783f68039e056e00e780458039e0bda00e786908039e054600e784018039e1e2200e782618039e05f604148045c1d5c011700a90045c29ec01170bcb0045c0284152500618479801861e260061818c8018614c2006185c58018616b600618709801860e9e006183f68018606260061815980186056a00618226801860bd20061804580186119a0061802680186018e04a2801cc3824007308ed001cc384400730e05001cc10ac00730427001cc380400730e03001cc0c740073031b001cc270c00730671001cc23cc00730f13001cc0c640073026b001cc27b400730aa9001cc3ccc007305ed001cc383c00730d1f001cc2984007300a7001cc3b7c0073074f001cc354c007305e7001cc1bec0073030f079a4002e1c12000b84798002e1c02000b818e8002e1e26000b818c8002e1c06000b82178002e0866000b82488002e1e8a000b87aa8002e1eb6000b878f8002e11da000b8005800e614ae003985f3800e600720061821a801860e4600618218801861c0a00618711801860856006182f380186134a00618213801860e9e006185368018600c200e784ed8039e1d8a00e7816c8039e11b600e7802f8039e0e9a00e781d48039e17a200e7876a80f4a00c30e010030c3d5400c300390030c10d400c304310030c388c00c30f5b0030c382400c308f30030c3c4c00c30f450030c3c7c00c303190030c002c00c30be70030c381400c3042b0030c109c00c3074f0030c00ac00c30e030030c29b400c30a570030c179c00c3031d0030c313400c305eb0030c0d8400c30a510030c17b400c303450030c269400c307230030c3c0c00c302e70030c0c6c00c300fb0030c3b1400c30e210030c04fc00c30e3f0030c18f400c309f50030c1a0400c300f90030c054c082900398789800e60632003987aa800e61e8a003987ad800e61e3e00398704800e6063a00398005800e614a200398479800e617ce0039852b800e6189a00398030800e61e0600398173800e61e4e00398700800e61c0e00398216800e6092a00398322800e60c1a0039821c800e6027e0039807d800e61ad2003983b4800e60f8a003983dd800e6007200e782138039e08be00e7822e8039e0f3e00e782158039e08c600e786ff8039e069e00e787a98039e0f4200e780378039e01d600e6807dc3d6c01f70e09007dc23cc01f70f13007dc3d5401f70f45007dc3c7c01f70319007dc002c01f70be7007dc23b401f7031d007dc124401f70e07007dc10b401f70429007dc0b6401f708db007dc253401f703a9007dc2f4401f70ed501e9403ae1caa00eb870d83d0a01cf0e090073c23cc01cf0f130073c0c6401cf0be70073c295c01cf08ed0073c0c7401cf04910073c380401cf0e070073c10b401cf04290073c38bc01cf0d890073c255c01cf0e450073c0b6401cf07ef0073c253401cf03a90073c2f4401cf0ed501e9401be00de00e781b08039e00fa00e7805b8039e0aba00e781c681cb200730e01001cc1da400730671001cc1eec007307c5001cc1d4c0073074f001cc25bc007307b9001cc1fb4007300390073c37a401cf0ded0073c37ac01cf08850073c01640dad00398700800e60f76003983e2800e605ce0039818e800e6063600398703800e6085a0039801c8039e111600e787608039e00b200e7820a8039e1ad600e7829d8039e0a8200e785a88039e003e00e7807d81c0a00730e01001cc1eec007307c5001cc381c00730463001cc37c400730df5001cc38ec00730345001cc01640073008f001cc19e4007305fb001cc1afc00730481001cc00e40f21) (ReplayFast.packedGroup 4 0xf9801c803e6063a00f9818d803e6001600f98119803e6098200f98708803e60e4200f98702803e6085600f98213803e61c0600f984ad803e60e3a00f9824a803e608a600f98306803e60cb200f98706803e6074600f981d2803e6074200f98160803e6073a00f981cd803e61e4e00f98704803e611e600f98789803e6063200f987a7803e6087600f98208803e601f2015187118054602a2015b85b18056e163e015b82958056e0bce015b84708056e13ca015b80ad805a60bda01698151805a6169201698252805a60a4e01698106805a607d2016982c3805a611c601698156823f202b70e0100adc0b0402b7071d00adc25bc02b7070100adc256c02b7065900adc125402b7075700adc1cfc02b7065500adc0c7402b7031b00adc08cc02b704c100adc2af402b703a100adc0e7402b700a900adc258c02b7009b00adc03ec02b700fd00adc0b6402b7006300adc1acc0e9901518208805461c2201518701805461c020151855e805461c26015180a88056e0546015b81e78056e0992015b82808056e081a058480a8c380402a3042b00a8c109c02a3096f00a8c1c0402a3065900a8c125402a3075700a8c0c7402a305ed00a8c192402a300a900a8c204402a3009b00a8c03ec02a300fd00a8c0b6402a3006300a8c0194199500fd8054803f61c0200fd85e5803f60e6a0b46807dc02a401f70e01007dc25bc01f70701007dc196401f70495007dc1d5c01f707ed007dc3d7401f7))
def a1 : List (Nat × Nat) := [(5,0x7141e20e40700350180084), (28,0xe283e01e20e407003501800ae), (48,0x3ab1cb4db65d007f83f41e20e406a033c1980c806002dc12006102780f805e011), (55,0x11f05b019c07c03b01b80c0052024), (69,0x1d58e0655403201780a004f01f00dc05e02d010007c022004), (115,0x38a14e09d04b02500fd07c83c41c80d006002dc15c0ac042817807c029), (117,0x1ac423c0c004f01500a004f01d80dc06002d0148080022004), (124,0xe283f81e20e407003501800ae), (125,0x3589974ba01c5088027812008a03201840a003e01780b4022004), (126,0xcba5540e2844011406e030814007c02f016808002200e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6183f68018606da0061872a80186016e006180638018602b2006185d180186082a00618302801860706006181c08174a00ab000b002ac1c8400ab031d002ac0e8400ab039f002ac382400ab0039002ac1fdc00ab0e23002ac380c00ab071d002ac381400ab042b002ac109c00ab096f002ac125400ab060d002ac0c6c00ab0233002ac130400ab0e0d002ac380400ab0abd002ac270c00ab03a3002ac0e9400ab02c1002ac3c9c00ab0f13002ac0c6400ab0f4f002ac3c5c00ab043b002ac3a3c00ab0c4d002ac17b400ab0e0f002ac200400ab0061002ac179c00ab00c3002ac384c00ab0f43002ac015400c702d90031c018c00cb006506654030e063a00c3818d8030e001600c381198030e098200c387048030e007200c387898030e063200c387018030e0e3a00c3824a8030e0c1a00c387068030e1e2e00c386268030e1c1e00c383908030e1c0a00c387938030e1e9e00c380308030e0bce00c381b08030e085600c381d28030e074200c387478030e0bda00c381a28030e073e00c383fb8030e100200c387118030e0ebe00c382138030e12de00c384ad8030e08a600c3832c8030e1c0200c3855e8030e138600c381ce8030e11e600c381e68030e16c600c382958030e11c200c387918030e13ca00c380348030e11ca00c380e58030e045600c381328030e1e4a00c3870a8030e140600c380328030e1c7600c3801d8030e00ee00c3825d8030e0aaa00c382f18030e05ba00c38156823f200d308010034c109c00d302c10034c1d3c00d307ed0034c333400d30e730034c0f1c00d30ac50034c243409b500618390801861c0a0061821580186063a006181d280186074200618747801860bda0061818d80186046600618260801861c120061878980186063200618701801860e3a0061824a801860c1a0061878b80186189a0061870780186068a006181cf801860fee00618400801860876006182138018612de00618160801861c0200618711801860c560061832c80186157a006184e18018612b6006181d180186073a0061825a80186163e006187098018600aa0061847280186039600618116801861296006181fa8018605360061837b801861e420061870a801861406006181b38018600ca00618436801860dc20061871d80186071e0061803b81ba200ab0427002ac25bc00ab0451002ac1d3c00ab07ed002ac39cc00ab0e3b002ac0f4400ab0059002ac15cc00ab08cd002ac0b4c00ab05e9002ac0a240a4100398701800e600160039838e800e60e4200398702800e6085600398213800e612de003984ad800e6092a00398229800e61c020039818e800e6063600398119800e6098200398706800e6138600398338800e60cb20039855e800e6074a003981cf800e60582003981ce800e6073600398793800e61c1200398479800e61e260039818c800e61c22003983ab800e60e020039801c8015601f2005584768015600aa006187118018600d2006180738018600c200c382f38030e149200c380508030e014600c380898030e018600f58538803d61c2600f581a7803d601ea00fd8705803f617ee00fd8330803f6060200fd8039803f60b0600fd807d803f61c1e00fd81b0803f60c1200fd844b803f612b200fd8587803f6072200fd8302803f601fe010a807dc0f140fe900f58208803d6189600f58151803d6079e00f583c28238a01870edf0061c1d3c018707ed0061c0aa401870b2702f140186063a0061870480186001600618390801861c0a0061801c801861e4e0061818d80186046600618260801861c1a0061807c8018600aa006187118018601ce006184798018611da006187898018606320061842f801861c220061821580186084e006187018018612b60061838e80186092a0061822980186138600618228801860cb20061870080186157a006181608018614c2006181178018600c200c387098030e0fda00c387058030e027e00c28073c0b9c01cf0b4b04024030e0e9e00c384b78030e1c0200c383388030e0cb200c3824a8030e185200c387218030e014200c3820a8030e0d7e00c384668030e06fa06048034c380400d3042b0034c109c00d3096f0034c384400d307010034c196400d304950034c1d5c00d30e030034c2af400d30e090034c23cc00d3031d0034c3c4c00d303190034c17b400d300a90034c188400d3009b0034c028c00d300a50034c033400d300fb0034c03f400d30bc50034c29c400d302d90034c018c00d300650034c179c00d30e130034c1d4400d30ccb0034c0d3c00d306490034c0db400d30f410034c0f1c00d30e0b0034c030c00d305eb0034c22b400d307f50034c0c040b050055870080156058200558701801560e3a00558390801561c0a0055821580156084e005584b780156063a0055818d80156046600558260801561c22005583808015612b60055832c80156092a005583ab80156138600558338801560e7e0055832a80156074a005587048015611e60055878980156063200558135801560f4e0055848a801561c1e005582f680156014e005583b3801560146005580528015600aa006982f3801a6185600698415801a6060600698587801a609da00698431801a6060e006986fe801a6109e00698538801a60e9a006983a7801a61e0e0069843d8385200ab0e01002ac380c00ab095b002ac0c7400ab031b002ac08cc00ab04c1002ac384400ab071d002ac196400ab02c1002ac125400ab0721002ac381400ab042b002ac109c00ab096f002ac3c4c00ab0319002ac382400ab026b002ac23cc00ab0915002ac17b400ab03a5002ac1e9c00ab0e0f002ac1d9c00ab0113002ac033400ab00a5002ac028c00ab00a7002ac0d1400ab08ed002ac217c00ab0701002ac1d5c00ab09c3002ac19c400ab0a61002ac2d6c00ab022f002ac039c00ab0e13002ac0c4c00ab074f002ac382c00ab0649002ac0db400ab0e95002ac1a3c00ab0677002ac3d4400ab05c7002ac015400d3047f0034c198400d30b0f0034c01a401eb0001007ac03d40b65) (ReplayFast.packedGroup 3 0x3a5001cc13040073071d001cc1c84007309c3001cc383400730abd001cc195c00730e05001cc10ac00730427001cc25bc00730749001cc109400730039002ac1fdc00ab0e23002ac18ac00ab00550030c23b400c30c490030c2bec00c30e130030c179c00c3034f0030c018400c70c4d0031c2f9c00c70e0f0031c1d3c00c707ed0031c0d8400c70e550031c35a400c700590031c02dc00c700c70031c3a3c00c70b590031c382c00c700110031c0dbc00c705510031c1d8400c7047f0031c28ec00c7006d0059401860632006187048018611da0061857d80186084e0061824a801860c1a00618700801860ce2006187a3801861e2a00618222801861d1e0061811880186025e006182f6801860e9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61821580186084e0061822080186087a006182f5801860c9e00618053801860c260061802a80186140e0d06802ac380c00ab042f002ac10cc00ab091b002ac2fe41a110039810882faa00170f130005c0c6400170e030005c0c6c0017031d0005c380400170e090005c23cc00170f270005c002c007302c1001cc0e840073039f001cc08cc0073) (ReplayFast.packedGroup 0 0x1861c0a006182f2801861016))))
def a2 : List (Nat × Nat) := [(5,0x38a0f107203801a80c0), (28,0x4001e20cd06482dc152091), (42,0xe045d02aa071025e0c003080a403c010), (48,0x1c08cbc5540e2030015c0a8030813c05a010), (52,0xd625f808003f41f20f4074035018a0bb05602a013c09004281840a805002780f806e011), (115,0x63407c83c419e0c50570240062011), (125,0x1f20f10548298148088)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13f8702804fe0856013f807c804fe0bd6013f808a804fe087a013f81b2804fe02e6013f8213804fe0596013f846c804fe1172013f818c804fe027e0155816b805560fa60155864b805561236015580968055600460155819c8055619e2015584fd8055602a2015582118055601ca0155840380556000e069480a8c1d7402a3043f00a8c0efc02a301f500a8c06b402a301d900a8c209402a304cf00a8c0f84148d013f80b6804fe0aee013f821e804fe06ca013f8185804fe1e26013f818a804fe116e013f821a804fe0862013f8702804fe0856013f8213804fe11b2013f845c804fe0882013f818c804fe0e9e013f8714804fe005e013f802b804fe0042013f8403804fe19e2013f8064804fe00ba013f8234804fe1a0a013f819d828120193080b0064c11040193043d0064c1a140193077b05024015e005e005782bb8015e1016005782208015e087a005784458015e0142005780888015e0ff6005780848015e00e2005780808120200730f13001cc018c00730dcb001cc002c0073066d001cc371c00730173001cc0c2c00730f49001cc0c54007308b7001cc10d400730431001cc3814007305e5001cc202c0073042b001cc109c007308d9001cc22e400730441001cc10f400730319001cc380c0073042f001cc09bc00730b8f001cc17b400730649001cc00e400af0457002bc23cc00af07cd002bc15b400af053d002bc2b2c00af0aa9002bc0c0c00af02e7002bc239400af05eb002bc193c00af074f002bc0d1400af0b73002bc2f2400af06ad002bc1a6c00af0199002bc015c019300c9020e400e6001600398220800e6061600398789800e60cda003987a4800e6062a0039845b800e6086a00398218800e61c0a0039818c800e6171e00398324800e60856003982f6800e600c6003986ef800e611e200398701800e6085e00398219800e608f60039822d800e60c1a0039821e800e61b8e003981b2800e61b96003986f1800e60bca00398405800e6084e0039845c800e6087e003980b6800e6027e0039801c805460bd60151832780546068a015180538054610d20151838b805460c260151824f80546014601518052805460176015180668054613220151833280546147a01518532828fa027f030b009fc3c4c027f000b009fc0c54027f08b7009fc10d4027f0431009fc3814027f042b009fc0c64027f0b8f009fc17b4027f02a1009fc09bc027f066d009fc371c027f0443009fc10fc027f0db3009fc1864027f00f9009fc17ac027f0211009fc2aa4027f04e1009fc0fdc027f08e1009fc1024027f052b009fc142c027f03bb009fc2dc4027f01b503e3403e6088200f9821e803e602c208688031c0c2c00c70f130031c002c00c7066d0031c3d2400c703150031c22dc00c704350031c10c400c70e050031c10ac00c704270031c179400c702cb0031c110c00c703190031c380c00c7042f0031c3c5c00c7060d0031c38e400c700fd0031c018c01f30457007cc23cc01f3026b007cc1f3401f300f9009fc113c027f0139009fc17b4027f0aa9009fc04ac027f05eb009fc1124027f0d07009fc2484027f08e503a7404e6041e0d0c8095c17940257042b0095c10f4025705ed0095c2aa4025705eb0095c20ac0257009705d6403e604d600f98479803e601fa00f98702803e6085600f98213803e6059600f98789803e6063200f9849d803e6171e00f98472803e60bda00f98554803e60e9e00f98683817aa00c70f130031c002c00c7066d0031c3c5c00c70e390031c183400c7030b0031c3d2400c703150031c22dc00c704350031c10c400c70e050031c10ac00c704270031c38b400c707490031c179400c7080b0031c0b2c00c7043f0031c0c6400c70e030031c10bc00c70063007cc113c01f30127007cc17b401f300f90095c0184025704490095c0844025702730095c2904025702990095c1654025708e10095c100409c1012781858049e1e26012780058049e062a0127845b8049e1c06012782178049e089e0127821a8049e0862012787028049e0856012782138049e0886012781e68049e08820127821f8049e06320127865c8049e041e012781518049e17c2012787128049e1a1a012785188049e1452012782948049e03fa0127827b8049e0576012781f28049e07d6012782808049e0776012781de8049e104e012785a48049e043a012780e88049e0f2e012785178049e0e9e012785198049e10ce048e807cc03f401f30e39007cc183401f30e05007cc179401f3042b007cc0b2c01f30441007cc17b401f30649007cc03e400c100fd8702803f6085600fd8213803f6115600fd850b8281201f3043f007cc0efc01f30e39007cc109c01f302cb007cc10f401f300f5007cc0b5c01f3075d007cc1f4c01f30c97007cc246c01f30363007cc04ac01f30339007cc2dbc01f30053007cc175401f30539007cc1c4c01f302cf007cc0b0c01f30007007cc108c01f30825007cc291c01f301f5007cc0f84099d00f5808b803d61c7200f58306803d6084e00f5845c803d61c0600f58217803d6086600f5818f803d60e9e00f5853e803d6005e00f5807a803e6004200f98403803e601fa00f985eb803e601f20127804a8049e02ca0558807ec1d3c01fb043d007ec030c01fb0343007ec055c01fb0155007ec20dc15ad00f98017803e60aee00f98306803e617ae00f980888019201eb002f007ac045c01eb0577007ac38e401eb0427007ac22e401eb0441007ac10f401eb0e03007ac10bc01eb0433007ac222c01eb005b007ac025401eb0111007ac056401eb00b3007ac030c01eb0065007ac059401eb094f02ac4030e027200c3809381052016700170059c3294016700230059c28fc016707f1050240196152e09968031c381400c7042b0031c0b2c00c704430031c10fc00c70f130031c0c6400c7026f0031c2e3c00c702a10031c17b400c700610031c084400c70aa90031c00e400c704e10031c2b3400c703f70031c238400c704090031c14ac00c7050b0031c0eec00c701b50031c2dc40f8d) (ReplayFast.packedGroup 3 0x782bb8001e087a000781b28001e1e26000780b98001e06160007818a8001e116e0007821a8001e0862000787028001e0856000782138001e11b20007845c8001e0632000783a78001e1c52000784538001e0212000780108001e100e0007819d8001e000e015b86788056e08ce056a8084c00bc0213016d0084c15dc0213080b0084c10f4021301570084c0284021301110084c1fec0213010900adc01c402b7010102404055e1016015782218055e08820157821e8055e108a015782a68055e0902015780608055e00e2065e80aac084402ab01b300aac19fc02ab0ac100aac0a5402ab03bd00aac14ac11c1013f8185804fe1e26013f8336804fe1e92013f818a804fe116e013f821a804fe0862))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe030003c10bc000f04330003c276c000f047b0003c116c000f0dc70003c110c000f03cd0003c10fc000f043d0003c0c64000f0db30003c03e4000f05eb0003c04fc000f02d90003c0554000f048f0003c001c02b7075d00adc1f4c02b7094500adc054402b70caf00adc1d1402b70cad00adc135402b703bb00adc076c1271000780968001e022a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf130003c002c000f066d0003c3d24000f03150003c22dc000f04350003c10c4000f0e050003c10ac000f04270003c378c000f07490003c377c000f08f10003c372c000f) (ReplayFast.packedGroup 0 0x3c0c2c000f))))))
def a3 : List (Nat × Nat) := [(3,0x3f81e20e407003501900c004882100c004f02680bc05a02a), (28,0x1fc0f107203801a80cd06002b8122084), (43,0x2aa07100dc05e028013c09a02f015008003e004), (49,0x1fc0f107203801a80c00570244108061), (50,0x76a35785381fc0ce03201780a8050027812405e00e), (89,0xba05540e20460180091030813409202d011008001a004), (97,0xb001840bc0550280134092020), (100,0x5d00e2047812205e017808003e00e), (122,0xed45f80e203f81e20e00600278122061027813409202f01680a8044020), (124,0xe201fc0f204f02480bc05a029), (126,0xcbc1c406002440c2021), (132,0x155038807f03b01780a004f02680e005e02a00f806402c004), (147,0x2d303f41e20e407003501980c0056824409e03e), (149,0x6340e204001fa0f107703901a00ae056024409a049), (156,0x8003f41e20e406802ec15a091), (168,0x7101fc0a904f824411c087), (171,0xaa81c408f01fc0ec06e02f00e005e01f00c805801c004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b38432806ce12be01b384e7806ce0716082c80aac23cc02ab0e0500aac10ac02ab042700aac3c4c02ab031900aac099c02ab056d00aac314c02ab030300aac389402ab015500d9c06b4036702c900d9c00a40367093b00d9c23940e9d01ad821e806b600ce01ad81b0806b6101601ad8220806b60dca01ad8225806b6011201ad8345806b60e1601ad804f806b606b606c680aac099c02ab02a300aac23cc02ab044300aac1b3c02ab024b00aac06dc02ab08e100aac142c02ab0293030c4009e086a002782188009e1c0a002782158009e084e002784a88009e0bca002784058009e1706002787118009e1172002782218009e0882002787018009e085e002782198009e08f6002781718009e00fe002780318009e089e002780908009e024e0027800f8009e1956002781648009e004e0155830f805560e9e01558654805560b76015583ae8055611ca015584a1805560ea2015580498390200c702a10031c099c13ed00158789800560016001580038005606160015801c80056086a00158218800561c4600158498800561e9200158702800560bca00158405800560856001582138005617060015821f80056087a0015870180056085e001582198005608f6001580168005602aa001586e38005608b6001586f18005613b6001586e5800560c1a001580b68005610120015804d800560146001580528005601760015803180056089e0015808c80056001e00158577800561b860015816f8005600ce001585a78005611be0015851e8005605b20015864d800560322001586d9800561c7a00158501800560fb60015800a8153a0323016103664003e1c0a000f82f28003e005a000f82158003e084e000f845c8003e0882000f821f8003e087a000f81718003e00fe000f84588003e096e000f83958003e027e000f816c8003e1936000f816d8003e0586000f800780646077e019183fa806460ea20191810a8149200c7000b0031c0c2c00c70f130031c00e400c704350031c10c400c70e050031c179400c700070031c2e0c00c7080b0031c388c00c7002d0031c24c400c70f490031c055400c70dcb0031c05b400c708090031c02ec00c700a30031c069c00c700a10031c027c00c70ddf0031c23c400c70e030031c10bc00c704330031c11ec00c7045b0031c183400c70dc70031c05cc00c7042b0031c109c00c709db0031c15dc00c704430031c0f3400c704410031c10f400c703190031c0a8400c7016b0031c018c0323016900c8c046c03230aef00c8c370c03230db300c8c019c032308df00c8c314c03230a3d00c8c056c03230e2500c8c0b3c03230bdd00c8c1d440323018d00c8c104c032302fd00c8c010c03230c7d00c8c0b841901004383ae8010e087a004380338010e005a004384058010e084e0043845c8010e08820043834c8010e05a6004380218064618f601918279806460c8601918163831fa031b044300c6c1104031b043d00c6c0c4c031b018d00c8c0304032304c300c8c127c032302fb00c8c259403230c93038d405ae0886016b8220805ae05b2016b864d805ae051e016b8261805ae044a084a80b4c029402d3000b00b4c22e402d3044100b4c01fc02d305bb00b4c0c2c02d30f1300b4c00e402d3043500b4c10c402d30e0500b4c10ac02d30e0300b4c10bc02d3043300b4c109c02d309db00b4c2d9c02d305eb00b4c24c402d30f4900b4c0a8402d3009b00b4c028402d3047b00b4c116c02d3060d00b4c372c02d3057700b4c110c02d303cd00b4c10fc02d3043d00b4c0c6402d306d900b4c36cc02d3015b00b4c05a402d7082900b5c0a3c02d708a100b5c0eec02d703bd00b5c163402d7098b03e7405a601760169804d805a61e2601698005805a61262016987a4805a6101601698185805a600720169821a805a6086201698702805a6088201698712805a619060169800d805a6191e0169845f828f202b7074f00adc38a416550155821a80556086201558702805560bca0155871180556005a0155840580556085601558213805561262015585c18055608820155821e8055606320155870180556085e015582198055608f60155878b80556023a015584a880556064201558448805561c72015584d98055600c60155822780556024e015585778055600ce015585a78055600ee0155804d8055611be0155860b81d92024f07350093c023c024f009b05fe4018e1c0a006382f28018e005a006384058018e08560063821e8018e1c06006382178018e0866006380318049e0bd6012783278049e16ce012782f68049e18a6012787128049e19ae012783398049e0a820127854b8049e00ee0bb68031c0a8400c704430031c0f3400c7042b0031c109c00c704410031c10fc00c703bf0031c334c00c7074d0031c20a400c7028f0031c228400c703bd0031c262c00c704c30031c07dc00c707c70031c0aec00c7021f0031c28d411c50039845b800e6062a0f4e8003c002c000f08b90003c110c000f04410003c10f4000f0f130003c0c64000f030b0003c380c000f042f0003c10cc000f047b0003c19b4000f0f490003c0c54000f08b70003c10d4000f04310003c3814000f042b0003c1794000f00630003c371c000f045b0003c377c000f0dcb0003c0d94000f08f10003c00e4000f044f0003c001c024f04570093c23cc024f026b0093c04e4024f05ed0093c1924024f0aa90093c17ac024f064f0093c029c024f0bad0093c25d4024f00a50093c1d04093d000781858001e1e26000780058001e0cda000787a48001e062a0007845b8001e1c06000782178001e0072000782278001e086a000782188001e1c0a000782158001e084e000780318001e1bc6000783a48001e0bca000784058001e08820007821f8001e0632000780938001e0bda000783248001e000e0155813980556027e01558108805560b2a015585208055605320155847080556080204e0809fc10ac027f05ed009fc1794027f080b009fc1104027f043d009fc17ac027f064f009fc029c027f0bad009fc02940c25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe0300d0c10bc0343043300d0c109c034309db00d0c2d9c034305eb00d0c11040343007f00d0c202c0343093100d0c22e403430f1300d0c150c034305d100d0c06840367079900d9c05940367094f00d9c26b4036706ed00d9c31840367009500d9c36cc036702f300d9c19f403670c7103a74009e1c06002782178009e08ae002784798009e086a002782188009e1c0a002782f28009e1016002782158009e084e002787118009e1262002785c18009e08820027821e8009e1e260027818c8009e08660027823d8009e1e2e002784a88009e11220027871c8009e004e01b38577806ce0bda01b381b0806ce00ce01b380aa806ce089e01b3864e806ce00ee01b3804d806ce0cf601b3860b806ce133a) (ReplayFast.packedGroup 2 0x686003e01a1800580686088201a1803f8068611e601a1840580686117201a1821f80686087a01a1878980686063201a1870180686085e01a1821980686192201a1803980686015e01a180d0806ce014a01b385ce806ce096e01b381a681e620343001f00d0c002c0343))))
def a4 : List (Nat × Nat) := [(3,0xfe07883901c00d406002b8122084), (7,0x32f0710258110078830015c04f02680c005a011), (10,0xfe07883901c00d406002b810804f), (19,0x6b00e203f81fa0f107203501800ae04802100c204e), (28,0xd621c407f0380102070), (33,0xd5e5f82aa07101d80e006f02f015a09f04b02100f404f01800bc0540290100074022004), (49,0x2000fd07883b819e0cd06002b8158090), (147,0x3a01bb4aa81c4030813406002f016808002200e), (159,0x18d03880ae05602a009e04d), (170,0xcbc5540e203f41e20e406a033c19a0c0056821009c03001780a4040011), (173,0x5d02aa04781c00ce06002780fe03b01b8080022004), (180,0x4bc1fc0f107203801a80cd060018009e03001780b4040011), (181,0x65e0e204001fa0ec0668300042011), (198,0xeac7032aa071025011c08003f41d80e403f81ec0f2030014808003a011), (200,0x4a00f204901b80bc052011), (208,0x17e01fa0f107203801a80cf062030012007f030013406002f016808002200e), (214,0x2aa071011408403400c005e029010007402200e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43f0027c2984009f04570027c2ef4009f042b0027c109c009f09290027c00bc009f02fd0027c23bc009f0bc50027c28b4009f075b0027c22e4009f04410027c10cc009f047b0027c013c020f0aef0083c17b4020f02df0083c2e3c020f020f0083c113c020f00990083c1124020f09850083c2384020f03010083c0ac4020f07b30083c2b1c020f02f50083c0c4c020f01070099c371c0267045b0099c377c02670dcf0099c0584026708f10099c0e5c0267062f0099c044c026705650099c038c026707570099c34740f3100e381a48038e01c605a68089c04cc0227013d030e4041e005e010787028041e0856010782138041e0882010787018041e085e010782198041e01fa0107808b8041e0192010780148041e02b2010783068041e0186010782ec8041e009a010780988041e01fe059e804cc083c01330273004cc226c013304df004cc0a7c11c1004f87898013e1e8e004f821a8013e0862004f87028013e0bca004f87018013e085e004f822b8013e005e004f82158013e084e004f85168013e0882004f821e8013e0632004f82198013e08f6004f81718013e00fe004f80138013e1b8e004f822d8013e1bbe004f84ed8013e1b9e004f81b28013e11e2004f81cb8013e0166004f81088013e0b2a004f800a8013e1b66004f82278013e1c4e004f808a8013e0132004f80278041e02be010783ab8041e0ff6010785128041e0226010783cc8041e01e2010680afc0e5c02bf043d00afc0d9402bf042700afc236402bf08b900afc110402bf094f00afc038c02bf015f00dbc16ac036f05ad00dbc1a5c036f05a900dbc2154036f08cf00dbc1564036f061d00dbc008c036f033d05024013e05b2004f82208013e00fe004f846c8013e1172004f82218013e087e004f821e8013e00e2004f80578013e194a004f80d98013e0ab2004f804a8013e08d6004f82a68013e009e01b78024806de140a01b7857082ed2036702db00d9c0d2c03670b710211406ae072e01ab8215806ae084e01ab84ed806ae08f601ab822d806ae088201ab82f2806ae00fe01ab821e806ae10de01ab80d5806ce014a01b38358806ce0eae01b3851281e620357044100d5c17940357007f00d5c10ac0357043d00d5c120c0357080900d5c32940357075700d5c26b40357094f00d5c038c0357015f02d440266022a009982208026600fe0099801780266084e00998064802660142009980aa80266013201ab83fd806ae0eae01ab84a7806ae01c601ab80af8168201330427004cc00bc013300c9004cc025401330441004cc01fc013308b9004cc10f40133009900d5c01c40357005700d5c32940357080702ac4055601420155804a8055608820155803f80556087a0155824180556194a09ac8059c0d94016705e50059c10ac016705eb0059c193c016703450059c029c01670ee30059c3ba40971002782208009e00fe002780178009e086a002782188009e1c0a002782158009e084e0027845c8009e087a002787898009e0632002787018009e085e002782198009e1c5a002787ac8009e01fa002780648009e00ba0027802d8009e012a002780508009e004a002782f58009e0b2a0027800a8009e157a002782248009e089e00278013802ce01660155802b805560052015583b18055602ca015584a78156200530b450014c06ac0871002782208009e087a002786828009e108e0a048012c029c09410015813780056042209008003c002c000f04430003c10fc000f043d0003c3c4c000f030b0003c380c000f042f0003c10cc000f047b0003c001c002b0039000ac10d4002b0431000ac3814002b0e23000ac10ac002b05e5000ac2e0c002b0931000ac109c002b080b000ac3d24002b00150012c115c004b00270012c371c004b045b0012c377c004b09db0012c372c004b01730012c1834004b08f10012c06cc004b0aef0012c370c004b00670012c33cc004b02a30012c28f4004b02cf0012c0554004b044f0012c1dac004b00250014c0b6400530c9b0014c223c0053074f0014c236c0053002900dbc00dc036f03c100dbc38f4036f052300dbc18e4036f0db300dbc0b0c036f011f00dbc0644036f007702a740096059e0025800580096087a00258033800961c060025821780096086600258702800960856002582138009613b60025845c80096004a01b78164806de005201b7830f806de082e01b783a7806de11be01b78632806de11ca01b783b6806de00f601b7803b806de1c4a01b7816982782004b043d0012c019c004b09310012c371c004b0ddf0012c23c4004b0e030012c10bc004b04330012c11ec004b045b0012c33d4004b03650012c23cc004b0f130012c0c64004b01b50012c026c004b00a30012c18c4004b067b0012c0644004b02f30012c0094036f0db300dbc13b4036f08bf00dbc14fc036f030300dbc108c036f02c300dbc1b2c036f023700dbc0d74036f050500dbc0bdc0aa501b5821e806d600ce01b58405806d6088201b5866f806d60d1601b5803b806d60c8601b58318806d6004a053e80aac0a8c02ab0f1300aac0c6402ab016b00aa406ce001601b38003806ce061601b38789806ce007201b3821a806ce086201b38711806ce126201b387a4806ce002a01b38013806ce1b9601b38701806ce085e01b38219806ce1c0a01b38215806ce084e01b384ed806ce08ae01b38479806ce088601b381e6806ce0bca01b3821f806ce063201b38171806ce16ce01b38031806ce0bd601b38227806ce0ed601b381df806ce036601b5816c806d6193601b58447806d61e5e01b5846d806d611c601b58353806d6075201b580eb806d6096601b583e3806d6096201b5830b806d60f7e01b581eb806d6074e025e80d9c002c0367044100d9c01fc03670e0300d9c10bc0367043300d9c38140367042b00d9c109c036709db00d9c2e0c03670e2300d9c22e40367044300d9c06840367002900d9c187c0367074f00d9c16ec0367075d00d9c31940367094300d9c024c03670e2500d9c145c036705b700d9c0b4c15e5) (ReplayFast.packedGroup 3 0x8982218022608820089870180226085e00898219802261eb20089808e8022612a200898014802261122008980838022615de00898099802260112013d805e804f60c86013d8539804f600b205408099c11040267043d0099c1284026707f30099c02840267000305954041e005e010787028041e0856010782138041e1172010782208041e087a010787018041e085e010782198041e08f6010785b38041e00fe010786588041e1966010782f58041e0ea2010785978041e05b6010786508041e0ede010783088041e19b60107805082a4a009f0f130027c002c009f00070027c243c009f09490027c3d1c009f04350027c10c4009f0e050027c1794009f0e030027c10bc009f04430027c0c64009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x133821f804ce16ce01338658804ce0bd6013381e5804ce077e01338083804ce05b20133846d804ce0fbe013381d4804ce038a0133848281452020f04350083c10c4020f0e050083c10ac020f0b670083c17ac020f04410083c10f4020f0cd90083c33b4020f0cdb0083c02841655008987028022617060089871180226005e0089821580226084e) (ReplayFast.packedGroup 0 0x4ce086a01338218804ce1c4601338702804ce08560133817e804ce0886))))
def a5 : List (Nat × Nat) := [(3,0x7f03c41c80e006a030015c084), (10,0x4001e20ee0720334152091), (18,0x9700f806e02f01680a805200e), (19,0x35807101f80f807883b81c80c004881840bc04f01f00bc05a01f), (20,0x1dac3880fc07882040c2020), (39,0x7883901c00d406002b8122084), (68,0x65e0e203f01f00f4078830013c09004202040c205e02780f805e01f), (76,0x4001e20ee072032415a091), (89,0x75638198d015c0a803e81e409e03e01b80b405400e), (113,0xbe81d00d80680328134092029), (131,0x6b02aa071019c0c004f02100e805e01f00e006002f016808003e011), (137,0x1abc1c007d03001740ac04d), (153,0x1ac0aa81c4070037c1a80ce066830013c09004201d007c03801800bc05a01f), (170,0xaa81c408f81b009a03e01800bc05a00e), (213,0xeac6af31a07101e20e005701f40f206c030013c09a04901f00c005a00e), (217,0x55405b82c015209104200b404a006), (218,0xeac7032aa071025c0e403c813406002f014808002200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc50013c2ef4004f0f470013c115c004f0a2d0013c0bf4004f04350013c10c4004f0e050013c10ac004f05e50013c109c004f09290013c00bc004f00f50013c01fc004f002700c3c371c030f045b00c3c377c030f0dcf00c3c23c4030f00b300c3c2e14030f03bf00c3c0ebc030f01b100c3c0afc030f07f500c3c085c158d00f583ad803d611de00f58336803d6088600f58220803d6087e00f58577803d60bda00f5816f803d6041e00f580dd803d6076200f5804c803d6130a00f58383803d611c200f58111803d605620ac68027c002c009f066d0027c0b2c009f00070027c0b04009f039b0027c110c009f04410027c10f4009f0f130027c0c64009f030b0027c380c009f042f0027c10cc009f047b0027c00e4009f0f490027c10d4009f04310027c3814009f042b0027c1794009f04270027c0224009f05ed0027c1924009f004f007ac371c01eb045b007ac377c01eb09db007ac23c401eb00f500c3c115c030f08f300c3c09ac030f0aa900c3c17ac030f064f00c3c029c030f013300c3c0b24030f04ad00c3c1d3c030f091b00c3c3424030f0a4500c3c2394030f02d900c3c2494030f0c3500c3c05841b6501338053804ce068a01338405804ce117201338220804ce087a013385e6804ce179201338012804ce08a601338181804ce014a013384f3813b201eb030b007ac3c4c01eb000b007ac00e401eb0435007ac10c401eb0e05007ac10ac01eb0443007ac001c01eb039b007ac19b401eb0f49007ac022401eb05ed007ac013c01eb0ddf007ac23c401eb043d007ac371c01eb0365007ac372c01eb0173007ac380c01eb042f007ac10cc01eb0427007ac276c01eb047b007ac116c01eb0441007ac192401eb05e5007ac202c01eb02cb007ac0b0401eb043f007ac0c6401eb0701007ac05b401eb00f50099c0b5c02670c970099c246c026703390099c041c026702110099c2e14026703bf0099c294c026703af0099c06c4026703050099c36cc026707f50099c143402670cef0099c04b4026702dd0099c0c0c026705530099c061c0a890107821e8041e06ca010782f28041e1016010782158041e11b20107845c8041e0882010782f58041e0c9e010784348041e02f20d18807ac0c2c01eb0f13007ac002c01eb0039007ac10d401eb0431007ac381401eb05e5007ac10ac01eb0443007ac001c01eb039b007ac19b401eb0f49007ac022401eb05ed007ac013c01eb0dcb007ac05b401eb0577007ac380c01eb042f007ac10cc01eb0427007ac276c01eb0441007ac192401eb02c1007ac10fc01eb043d007ac0c6401eb0e29007ac1d3c01eb00f50083c113c020f013f0083c294c020f0db30083c188c020f01150083c2954020f00570083c3b64020f02d9052f403d6085600f58213803d60e9e00f581cd803d60aee00f581ce803d60a2200f58714803d6058200f582f2803d60e0200f58221803d6011200f58137803d6037a00f5807a8041e0142010780648041e05b2010785988041e09ca010780d783b6201eb01bd007ac09bc01eb05e5007ac05b401eb02c1007ac1c0401eb080b007ac202401eb09e9007ac0b9c01eb01b1027840226041e00898151828c2009f0f130027c002c009f066d0027c3c5c009f0e390027c1834009f030b0027c00e4009f04350027c10c4009f00fd0027c38b4009f0e050027c10ac009f04270027c1794009f0f490027c0b2c009f00070027c10f4009f03190027c380c009f042f0027c0b8c009f004f0044c115c011308f30044c09ac01130aa90044c17ac01130d070044c1d3c0113091b0044c3424011308e50044c071c01130f1b0044c24940891004f871c8013e0c1a004f821a8013e0862004f807e8013e0596004f82218013e087e004f821e8013e00c2004f81088013e170a004f81df8013e075e004f80d88013e0536004f815c8013e0fea004f82618013e0426004f810a8013e009e0089848880226128200898044803d609ee00f581f2803d607d604848044c09bc011308bd0044c06f4011301cd02784013e1c06004f821a8013e087e004f81658013e0862004f871c8013e0c1a004f80308013e14a6004f82248013e0362004f81088013e0aee004f82208013e1c0a004f82f28013e00fe004f807e8013e0856004f81ce8013e0736004f82178013e0a22004f807a8013e089e004f81378013e037a04f08003c002c000f04430003c1104000f043f0003c3c4c000f03190003c380c000f042f0003c10cc000f047b0003c001c009f08ef0027c243c009f09490027c2984009f0bc50027c2ef4009f0f470027c15e4009f04570027c28b4009f02fd0027c10d4009f04310027c3814009f042b0027c1794009f04270027c24a4009f004f0044c388c01130b830044c0224020f0dc70083c116c020f0ddf0083c276c020f0dcf0083c23c4020f03970083c04cc020f044f0083c2fcc020f074d0083c041c03570aef00d5c17b4035702df00d5c057c035702d900d5c236c03570e3d00d5c0f04035703a900d5c391c035703d704dc4041e086a010782188041e1c0a010782158041e084e0107817e8041e1c06010782178041e08ae010782208041e1c46010782f28041e1706010785168041e17e6010783a68041e121e010786e38041e1292010786e78041e072e010786ef8041e11e20107821e8041e06ca010782198041e13b6010780178041e08860107821f8041e05c6010780b38041e020e01ab809f806ae035601b7816c806de11b601b786d9806de0fbe01b781d4806de127e07e48099c002c0267043d0099c0d94026704350099c10c402670e050099c2e0c02670e230099c10ac026702fd0099c380c0267042f0099c115c026704430099c10fc0267013300dbc2bbc036f05ed00dbc0b7c036f015f00dbc0b64036f0c9b00dbc236c036f08af00dbc2d84036f03a900dbc0f5c1371015f821e8057e00ce015f80178057e0886015f82208057e027a015f866f8057e0942015f803e8057e017a0a76809ec1104027b043d009ec0284027b00a3009ec237c1655) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ab821e806ae00ce01ab8160806ae0c3e01ab8221806ae079a01ab8405806ae038601ab8027806ae099201ab8712806ae05c20cd480c3c10d4030f043100c3c388c030f0e0500c3c1794030f02c100c3c187c030f042b00c3c109c030f095100c3c2e0c030f0f1300c3c0c64030f0e0300c3c10bc030f043300c3c11ec030f02e300c3c2d9c030f012700c3c17ac030f044f00c3c0a84030f004f00c3c3894030f0cd300c3c0bcc030f011d00c3c27dc030f08f3022b4013e075a004f80e082afa004f00070013c002c004f04430013c1104004f043f0013c10f4004f0f130013c0c64004f0e030013c10bc004f04330013c11ec004f066d0013c013c004f08ef0013c1d6c004f09490013c2984004f) (ReplayFast.packedGroup 2 0x48e0862012387018048e0c82012380d58048e0246044880d8c380c0363042f00d8c10cc0363032100d8c26cc03630e3900d8c202c0363043500d8c10c4036302c100d8c11040363043d00d8c0474036301ab00d8c113c0363063100d8c01dc0363009b00d8c305c0ec901ab81d8806ae0546))))
def a6 : List (Nat × Nat) := [(3,0x3c41c80e006a030015c084), (19,0x3c41c80e006a030015c091), (39,0xe204001fa0f106a033413a085), (68,0x1fa0f105d82b4122086), (122,0x5f80e204001fe0f1072024410a02c), (131,0xc681c405702a010207f03c813c05a014), (145,0xd105540e204001fa0f106a03341800ad04c82140c203001780a4040011), (153,0x1d58e061c408003f41e20ee072034015c02f01680a805200e), (158,0xaa81c40978178060029013008003e011), (175,0x1d58e065540e203900f205e02780f806002f014808003e011), (195,0xe806b02aa07101fa0f107203501800ae04802140c202d), (216,0x76a35807102000fd07883501800ad042818409e03001780a4040011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d008bc02dc022f01170097c2814025f074d0097c1944025f0a3d0097c0b74025f006d0097c13bc025f047f0097c3294025f02e10097c0404025f004902ce4045e087a011781b08045e0882011780118045e0f36011783648045e191a011781bd8045e026a0117842a81872004f091d0013c10f4004f02e50013c10c4004f0e050013c328c004f03610013c10ac004f04270013c2864004f08d90013c1104004f03190013c380c004f042f0013c10cc004f0e2d0013c3c5c004f00fd0013c1834004f0e390013c30fc004f005d0013c016c004f007d0013c0254004f00b70013c0564004f0027008bc045c025f013b0097c2814025f074d0097c1944025f06b50097c04bc02630d930098c0134026305df0098c176c026300750098c05c40169004d80c780136009a013180988061e01fe059e8097c10f4025f06b50097c0d84025f012f00c3c1cec030f041500c3c01d4030f013100c3c21540bb5013b8011804ee027606c88091c09bc024702a1026f4009e0416002781a28009e087a002781b08009e085e002782198009e13be002782248009e0b72002783318009e19160a048003c002c000f04430003c10fc000f043d0003c3c4c000f03190003c380c000f042f0003c001c004f00270091c048c030f08ef00c3c243c030f094900c3c2984030f0bc500c3c2ef4030f0f4700c3c15e4030f045700c3c28b4030f02fd00c3c10d4030f043100c3c3814030f0e2300c3c10ac030f05e500c3c2e0c030f002d00c3c109c030f092900c3c05a4030f099300c3c1d24030f018700d5c2bbc035705ed00d5c0b7c035701a100d5c123c03570ccd00d5c20e4035706e700d5c05dc1b8d01a1822180686079201a1825580686087e01a181e0819ba030f0e0500c3c10ac030f044300c3c32c4030f0b6700c3c0f2c030f03ad00c3c31b40bd5016987a3805a6086a01698218805a61c0a01698215805a6084e01698701805a6085e01698219805a61eb209da8091c009c024700070091c002c024704430091c11040247043d0091c3c4c024703190091c0c2c02470e030091c10bc024704330091c11ec024700390091c10d4024704310091c381402470e230091c10ac024705e50091c2e0c024709310091c109c0247080b0091c3d24024703cd0091c048c02d30dc700b4c116c02d30ddf00b4c276c02d30dcb00b4c183402d308f100b4c05a4030f0aef00c3c17b4030f006700c3c33cc030f02a300c3c0ec4030f0a3d00c3c0b3c030f018700d0c115c034301a100d5c113c035701ab00d8c0b6403630c9b00d8c0eb4036301bf00d8c132403630221028a406ae11e601ab8151806ae058201ab8701806ae085e01ab8219806ae13b601ab830f806ae1bbe01ab8478806ae08f601ab822d806ae001601ab8498806ae1b8e01ab8221806ae087e01ab821e806ae1e2601ab818c806ae036a01ab804d806ae014601ab85a7806ae166601ab80c8806ae05e601ab83a8806ae1b6601ab8276806ae052601ab8633806ae11c201ab8126806ae0402079280d0c23cc034303b100d0c0a8c034304ab00d0c110c0343044100d0c10fc034301c300d0c15b40343083300d0c08040343021d00d0c088c034308e100d0c149c034303f905004061e086a018782188061e1c46018781608061e1c06018782178061e0866018787028061e0856018782138061e13b60187830f8061e1bc6018783a48061e1262018786e38061e1706018782218061e087e0187821e8061e10760187804d8061e0146018780c88061e1b66018780c380686089e01a1808c80686169e01a1816c80686193601a18797806860c6601a186338236a030f004f00c3c1904030f0e2500c3c2f74091d01698701805a6085e01698219805a6061601698789805a600160169801c805a6086a01698218805a61c0a01698215805a6084e01698003805a6004e01698711805a61262016987a4805a60246016984ed805a60bca0169821f805a616ce016982f5805a6077e016980b48061e08ae018780c38068605b201a1864d80686177201a1865d8236a030f002700c3c0c2c030f0f1300c3c002c030f003900c3c10d4030f043100c3c388c030f0e0300c3c10bc030f031900c3c24c4030f0f4900c3c0b8c030f016900c3c115c030f08f300c3c018c030f044f00c3c007c030f000700c3c3814030f042b00c3c1794030f043300c3c109c030f012300c3c276c030f0b6700c3c17ac030f03af00c3c10fc030f03bf00c3c0b04030f061f00c3c372c030f080b00c3c2e0c030f044100c3c0684030f0c9100c3c0e7c030f02dd03fa405a6001601698220805a6061601698789805a600720169821a805a6086201698702805a60bca0169803f805a6004e01698711805a6000e01698160805a61c0601698217805a6086601698215805a6084e01698498805a61e9201698091805a613b60169830f805a61b9601698405805a617060169818c805a610220169804d805a6014a01698007805a6089e01698150805a602d601688091c10d4024704310091c3814024705e50091c202c0247042b0091c109c02470e230091c24c402470b830091c0b04024704410091c10f402470f130091c0c6402470e030091c10bc024704330091c38b402470f170091c2544024707490091c1834024708910091c38e40247061f0091c061c02470aef0091c17b4024701b10091c115c024701ab0091c1d3c0247012300dbc113c036f0c9d00dbc01dc036f009b00dbc2194036f0c1700dbc2024036f082d00dbc0e2c139d012381d88048e05460123816f8048e0862012387028048e0856012382138048e12a2012382218048e079a012385c18048e1c46012387018048e085e012382198048e0386012380278048e196e01238091806de099201b78712806de05ea01b78501806de091e01b78170833da0357043d00d5c019c0357043500d5c10c403570e0500d5c10ac0357042700d5c0b0403570e0300d5c10bc0357043300d5c1bd40357075100d5c048c0357044f00d5c32740357005900d5c026c133d) (ReplayFast.packedGroup 3 0x27818f8009e0416002786448009e1a36002786858009e197a0027844f8009e14fa002781648009e0f92002781608009e0246002782278009e004e011786e38045e08b6011786f18045e13b6011783068045e022e0131816c804c6026201598502805660ea20159809780566191a015981e080566035e015981d580566016e0159827e80566059e0a3c8098c0b640263089f0098c10f4026302d10098c00cc02630ed90098c32fc026303ad0098c06e40a29012f8220804be087e012f8502804be0ea2012f801f804be0782012f80d7804be0756012f82a6804be059e04fc808bc11ec022f045b008bc1834022f09db008bc0b04022f031f008bc29f4022f0773008bc1104022f043d008bc30fc022f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xce3008bc0474022f0f43008bc38ec022f0323008bc000c022f0077008bc3024022f0c85008bc31540e99002782218009e079a0027848e8009e0616002787898009e00720027821a8009e0862002787028009e0856002782138009e05ca002786518009e1432002783b98009e11fe0027821f8009e0632002787018009e085e002782198009e08f6) (ReplayFast.packedGroup 1 0x8bc10f4022f02e5008bc328c022f0361008bc2864022f0c9f008bc10ac022f0427008bc22ec022f0933008bc1104022f))))
def a7 : List (Nat × Nat) := [(3,0x1e20e407003501800ae), (19,0x1c407f03f41e20e4070030015e091), (38,0x11f03f81840bc05b027813407601f), (139,0xc685540e203c415e06102780c0040011), (151,0x174038811e050024410a05e01f007c03000e), (157,0x8e018409a03b016808003e01d), (180,0xaaa0fc07c0380180081), (208,0x1c407a02b4132085)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e5005ec328c017b0a19005ec23fc017b0441005ec10f4017b0f13005ec0c64017b00bd008ec1d3c023b011d0090c115c024301cb0090c2394024301490090c113c0243001f0090c032c02430bd50090c2cb402430db30090c09a4124900cb82218032e079a00cb86378032e106a00cb80e58032e0ee600cb847f8032e088200cb821f8032e0196012184548048603f60121811081222023b0e03008ec10bc023b0433008ec10d4023b0431008ec3814023b042b008ec109c023b09db008ec388c023b000b008ec001c023b08bb008ec24cc023b0801008ec0b94023b0a19008ec328c023b0345008ec1104023b043f008ec10f4023b0f13008ec0c64023b011d0090c0b0402430bd50090c18ac02430f430090c1a04024309f30090c0bcc02430db30090c113c024302a10090c013c0243041b0090c33f4024302930090c319c024307e70470404761176011d8499804760ee6011d847f804761172011d8221804760882011d821f804760fae011d80658047603f6011d82448047605c2011d8101804760446011d83e380476023a012182278048602320121825b80486011e0e3a808ec0a84023b058b008ec130c023b0a35008ec0a1c11c500cb83eb8032e0ee600cb82218032e088200cb821f8032e11c200cb84f18032e195e00cb80fc82052017b000b005ec001c017b08bb005ec24cc017b0435005ec10c4017b0e05005ec10ac017b0801005ec0b94017b0ca3005ec388c017b0e03005ec10bc017b0433005ec109c017b09db005ec2864017b0ca7005ec1104017b043d005ec034c017b091d005ec371c017b0345005ec0d84017b08b9005ec3c4c017b02d7005ec0064017b0457005ec02f4019702c10065c2f54019704bf0065c2cac019702fd0065c066c0197011d0065c113c0197001f0065c14fc019706430065c2ddc019700850065c0124019700cb020e404760016011d80038047605ca011d8702804761946011d850c8047611fe011d8789804760632011d80278047618ee0148805ec380c017b042f005ec115c017b02d7005ec002c017b0007005ec22ec017b0933005ec10d4017b0431005ec3814017b042b005ec2004017b02e5005ec328c017b0e23005ec10cc017b0427005ec276c017b0a19005ec329c017b0ddf005ec23c4017b0de3005ec11ec017b045b005ec2474017b0dc7005ec10f4017b0361005ec1dcc017b08ff005ec12ac017b0443005ec1104017b043f005ec1f2c017b00bd008ec113c023b001f008ec0474024303230090c000c02430c1f0090c33840243074d0090c047c02430b2d0090c36cc02430b810090c284c024307c70090c07ec0243092d0090c078402430c5904704047e068a011f803b8047e011e011f82ab8047e173a049e808ec1104023b043d008ec2cac023b0131008ec0bf4023b02f3008ec047c023b092506d9402f6086a00bd8218802f61c4600bd8005802f6000e00bd845d802f6126600bd8702802f6085600bd8400802f605ca00bd850c802f6194600bd81a2802f6087a00bd81b0802f6084e00bd83b9802f611fe00bd8221802f61e2600bd818c802f60ada00bd808e802f6060600bd8289802f6140600bd860f802f612f200bd849a81e3a003302d7000cc11040033043d000cc034c00330e03000cc10bc00330433000cc276c003308d9000cc22e400330443000cc15dc003308cd000cc2c9c00330573000cc056c0033061d000cc02f4003300190090c0d0c024303990323403a6061600e98789803a6001600e9801c803a6086a00e98218803a6000e00e98013803a61c4600e9845d803a6126600e98702803a6085600e98400803a6123a00e98213803a605ca00e98651803a6143200e9847f803a6088200e9821e803a61c0600e98217803a61e2e00e984a8803a61c7200e98653803a6022e00e9822b803a601d2012181608048617aa012180908052e0e9e014b80e58052e11ca014b80a48052e089e014b800f8052e165a014b82248052e04d2092480a4c099c12750121822080486087a0121825f804861656012180a780486131a0121836280486002606428074c380c01d3042f0074c0c2c01d30f130074c002c01d300390074c001c01d304350074c10c401d30e050074c22ec01d309330074c10ac01d300270074c200401d30e230074c109c01d309510074c247401d30f170074c38e401d301170074c115c01d304430074c0f3401d307730074c23fc01d304410074c10fc01d3043d0074c1f2c01d300e90090c1d3c024308e50090c31bc02430c650090c318c024308350090c085c024308a90090c0884091100e98701803a6085e00e98185803a61e2600e98005803a6007200e98003803a6086a00e98218803a61c0a00e9845d803a6126600e98215803a6004e00e98400803a61c4600e98213803a612a200e9848e803a61e2e00e9871c803a6022e00e9822b803a605ca00e98651803a6143200e98653803a6087a00e981b0803a6193e00e98306803a6068a00e9847f803a6086600e9823d803a60c6e00e9816b803a60f0200e9859e803a60ea200e9808e803a6089e00e9800f803a6024200e98091803a6029a00e980a4803a6029600e9835b803a6103e00e981cc803a6026200e98001803a601d2086a8098c007c026303450098c22e4026304410098c10f4026304bf0098c3184026307950098c02140901012382188048e1c46012380908048e003e0123871c8048e1c0a012382158048e084e012384a88048e087a012381b08048e0ee6012382218048e08820123821f8048e1c06012382178048e0866012385958048e0006012382998048e00ee012380478048e02a6012385a08048e167e0123806181122023b000b008ec10fc023b03c1008ec001c023b07cb008ec22ec023b0933008ec10d4023b0431008ec3814023b042b008ec2004023b091d008ec0b94023b0a19008ec1dcc023b08ff008ec110c023b0441008ec3c4c023b0319008ec3264023b0267008ec15b4023b08e1008ec31d4023b01fb008ec0fe4023b0489008ec088c18d1) (ReplayFast.packedGroup 3 0x74f005cc31540173090b005cc32ec017301df005cc076c01730009005cc113c01730457005cc13540173011f005cc0b240e550037816c800de08820037821e800de1b9600378069800de1c0600378217800de08660037823d800de08b600378306800de1b8e003781a2800de0ee600378255800de087e0037816b800de11b6003781e0800de0752003780eb800de16d200378292800de0962003786d9800de07b600378407800de04320037804b800de01720037816e800de03f2003785bb800de147a00378268800de006e047e805ec380c017b042f005ec10cc017b0435005ec10c4017b0e05005ec10ac017b0427005ec276c017b0e23005ec002c017b0007005ec22ec017b0933005ec2004017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x361005cc10ac01730427005cc2864017308bb005cc24cc01730773005cc110c01730441005cc10fc01730319005cc380c0173042f005cc10cc0173047b005cc247401730027005cc200401730e23005cc03a401730dc7005cc116c01730ddf005cc276c01730dcb005cc23c4017300bd005cc0b6401730c9b005cc3cbc017308e3005cc00dc0173) (ReplayFast.packedGroup 1 0x5cc002c0173043d005cc001c017302e5005cc0c2c01730f13005cc00e401730435005cc10c401730e05005cc328c0173))))
def a8 : List (Nat × Nat) := [(12,0x2e8071023c0e006001fc0f206002780e006002d012008003e011), (27,0xaa81c407f03e01c00d706002bc15009d048018006002d014808403e011), (92,0x3f81fa0f107203801a80c0), (101,0x38810007e83c41c80de06782bc13e084), (143,0x75638184441c807902680ec07003001680a4022008), (145,0x1da8d101c408f03b81c00cf06002bc15809904801840bc04d01800b405201f), (152,0x155038805002680c005a029010007c022004), (164,0xf107703901bc0d4067833411c04e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8f000bc23cc002f0d13000bc3804002f031b000bc0d9c002f0017004bc3814012f042b004bc1794012f05ed004bc00bc012f00a7004bc3c14012f0f09004bc0414012f0709004bc179c012f0c21004bc0de4012f009d050e4005e12de001780038005e1c120017817f8005e1c060017852d8005e11ee001780908005e1e260017818c8005e0296001786888005e1442001783a68005e0ea2001780058005e14f2001781748005e063a001785478005e062a001787008005e0e42001783b48005e0f8a001787448005e1abe001783848005e0f72001781738005e1aea0017805c829ba001700070005c3824001702ff0005c380c00170a5b0005c23dc001701210005c3c4c001703190005c052c0017031d0005c2a3c001708f30005c344c00170d110005c0c5400170e010005c0c6c00170e070005c10b4001704290005c005c0017074f0005c368400170e1b0005c35dc0017079d0005c35f400170dd70005c376400170ddb0005c109c0017079f0005c05b4001700a70005c0dc4001703670005c10ac00170e050005c10c4001707150005c1f14001707e30005c3a240017000b004bc10d4012f02d9004bc074c012f01cf004bc17bc012f0bd3004bc008c012f0d5b004bc3674012f0093004bc0244012f00970081c0294020705bf0081c14d402070a670081c210402070aab0081c0cd40207010300a6c0204029b07a100a6c06740b5d012180f68048612fe0d56800bc3c4c002f0319000bc001c002f0e09000bc0bfc002f0e03000bc296c002f08f7000bc052c002f0d11000bc0c54002f02d7000bc005c024302d90090c288402430e710090c109c02430e0502154005e1c02001787018005e15160017816b8005e1e260017818c8005e000e001787048005e05fe0017852d8005e11ee001780a58005e063a001785478005e11e6001786898005e062a001787038005e085a001782148005e085e001782198005e0242001782138005e08be0017822e8005e0f3e001782158005e08c2001787028005e005e001780538005e08620017838a8005e0f8a001783f18005e1d12001780058005e086a0017854b8005e03a6001780e78005e0bde0017824a8005e17a6001783068005e088a0017821d8005e02e6001781b48005e01c2001785558005e1dd20017804e8005e034e001780518005e014a001783d08005e0826001780418005e02c6001785218005e1a72001784278005e06b20017800b805361502014d870e8299a02430e010090c380c02430a8b0090c3c4c024303190090c001c02430e090090c0bfc02430a5b0090c23dc0243014b0090c0c7402430a8f0090c23cc02430d130090c34440243042f0090c10cc024307510090c0484029b043500a6c1c74029b072300a6c1ca4029b043100a6c1f34029b0e0500a6c10ac029b05e500a6c17b4029b05eb00a6c00bc029b0a9700a6c0d9c029b014d00a7c259c029f0a8700a7c10ec029f0f1d00a7c29bc029f0f0500a7c0284029f0325061640536086a014d8218805361c0a014d8701805361c12014d8479805361e26014d818c805361ace014d8173805361c02014d82f280536005e014d8215805360bd6014d843c805360bce014d81b3805360bda014d81a2805360e9a014d81b88053616ba014d8394805360e46014d838e805360672014d80038053611ee014d817f8053614b6014d818e80536085e014d8219805361dba014d81748053601aa014d878e805361bfa014d8787805361e62014d878c8053600f6014d803c80536089e014d8607816fa02430e010090c380c02430a8b0090c3824024308f30090c3c4c024303190090c12540243060d0090c10ec0243014d0090c053c0243012100a9c0b9c02a700a700a9c14f402a70bd907084053e063a014f87048053e000e014f85478053e0bda014f86ba8053e0856014f80708053e1abe0e0480a6c001c029b031d00a6c3824029b0a8f00a6c23cc029b0d1300a6c35c4029b05eb00a6c0384029b042b00a6c357c1c090121832a80486000e01218789804860632012187048048605fe012187018048614b601218688804860ea20121847b804860296012181b3804860242014d8702805360bca014d807083c120243096f0090c3c4c024303190090c001c02430e090090c0bfc02430e030090c296c024308f70090c052c0243074d0090c3444024307510090c0b5c02430e010090c1da4024307c50090c0484029b095700a6c02e4029b00df05884052e03e2014b814681472024304950090c001c02430f130090c0c6402430e090090c0bfc02430e030090c296c02430d110090c1d44024303670090c0b5c02430e010090c0c74024304310090c1c54024307210090c1da4024307c50090c114c02430aa70090c255c0243074d0090c002c024305ef0090c02e402430b110090c038402430ef306f7402e6067200b981a2802e600ba00b9802d802e6012a00b9860983042001703150005c3a2400170e090005c1f8c001701cf0005c074c00170bd30005c1c840017031d0005c2a3c001708f30005c344c001709f102c94001e1e260007818c8001e1c06000782178001e00160007821e8001e087e000782208001e088600078003802e605ca00b9847f802e60ee600b98499802e6117600b9805c80486121e012184a48048618920121857d80486178a012182bc804861e8e012180b48048608ae0121817e80486086a012184c9804860862012187028048608560121850c80486194601218213804861252012183a480486084a0121805e804861002012187118048601d2012186e3804861b9e012181cb80486023a0121816c8048619360121846d804860796012185978048611a60580808ec00ac023b0781008ec1104023b043f008ec10f4023b0ca7008ec19f4023b0b53008ec02bc023b0003066e403a612a20ce2805ec23fc017b020b005ec02f401d308e10074c081401d302bf0074c13bc01d302170563402f6056200bd84a9802f604460ac6805cc002c01730f13005cc02e4017b0f49005ec19b41e3d) (ReplayFast.packedGroup 4 0xbc001c002f0e09000bc002c002f0a79000bc0ba4002f0f13000bc0c2c002f0315000bc0bfc002f0317000bc3784002f0e03000bc296c002f08f7000bc0484002f0319000bc052c002f031d000bc2a3c002f08f3000bc344c002f0d11000bc3804002f042f000bc10cc002f0751000bc2884002f001700a6c10d4029b072300a6c1ca4029b071900a6c359c029b043100a6c0b9c029b0e0500a6c10ac029b05e500a6c17b4029b05eb00a6c00bc029b009700a6c2a1c029b0ae900a6c2664029b010300a6c0414029b014300a6c0514029b073300a6c11c4029b06a100a6c1cc4029b00a1061b4040e06ce010383a68040e06e2010387008040e005e0103819c8040e1e0a010387868040e14de010381928040e066e010380068040e00ba010382df82d32012f0345004bc1d34012f0339004bc3804012f063b004bc3574012f009f004bc0274012f00a5004bc304c1821001780038005e1c120017817f8005e1c060017852d8005e11ee001780908005e1e260017818c8005e0296001786888005e1442001780058005e14f2001781748005e063a001785478005e11e6001786898005e002e009786b88025e0bd6009786af8025e1c0a042a800bc25bc002f0655000bc001c002f0e09000bc0bfc002f0e03000bc296c002f08f7000bc0484002f0f13000bc0c64002f014b000bc3444002f0a21000bc1d44002f000b000bc29e4002f02e9000bc0c74002f))
def a9 : List (Nat × Nat) := [(3,0xf107203801a80c0), (5,0x1c507f03f41e20e406a030015c091), (11,0xba01c507e83c41c80d406002b812201f), (75,0xcba5d02aa071413803e01800bc05a029010007c032004), (92,0xaa811f01800b405202000f8074032004), (94,0x4001fe0f107202f81760b70578244076037), (116,0x5d02aa07101e20af048018409e03001680a403e011), (129,0x65d2e8071413806402f015007c02f01680a404001f00c802800c004), (142,0xafc5540e203c415e07402f013c06002d014808003e011), (144,0xe283f41e20e106f034013e091), (165,0x4001fa0e106f034013a091)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103808180416020a014380a180516028a018783998061e0d420187861b8061e08e60187805081cc2029b001700a6c10d4029b043100a6c3814029b042b00a6c380c029b0f1300a6c0c64029b017100a6c17b4029b000700a6c3824029b08f700a6c03b4029b075100a6c23cc029b02ff00a6c296c029b031d00a6c1c74029b0f4d00a6c17ac029b05e500a6c2a9c029b074d00a6c1ca4029b072300a6c3804029b042f00a6c10cc029b0a8b00a6c2a5c029b014d00ad405c61c1201718479805c60b1e0171804c81cba02b70e0100adc00bc02b70a6f00adc028402b7042100adc0d9c02b7042f00adc10cc02b70f0500adc0ddc1859014d8789805360632014d87048053611e6014d80038053605fe014d87018053614b6014d818e805360e3a014d87a680536086a014d8218805361c0a014d8215805360bd6014d81b38053611ee014d8076805360bca014d83e68053605ae014d800580536085e014d81748053601b6014d806a805361df2014d877d805361ac6014d86fe805360876014d81d98053606ea014d871c80536029a015b83978056e089e015b804c8056e1ab2015b82f68056e1c4e015b80538213a029b0e0900a6c23dc029b041900a6c053402b703c3077a4054e05c6015381ba8054e06ce015387018054e085e015382278054e1c4e015386ac8213a029b0e0900a6c23dc029b041900a6c26ec029b0a9f00a6c0994029b065d00a6c08e4029b03e100a6c272c0ee100ed8704803b603e60a4a800bc002c002f0007000bc3824002f08f7000bc23cc002f02ff000bc380c002f0a5b000bc0c74002f0f13000bc0c64002f00170076c054c01db014d0076c381401db042b0076c03b402b705eb00adc084402b708d500adc2a5402b7049b00adc240402b7059500adc137402b7029500adc238402b7029f00adc100c02b7097d00adc140c02b709a7020f403b6000e00ed8704803b6002e00ed80a9803b6001600ed80a6803b61c0a00ed80ac803b6085600ed824a803b60c1a00ed821c803b612de00ed832c803b611e600ed8700803b6063a00ed818d803b61e2600ed818c803b61c0600ed80768056e0bda015b852c8056e0b1e015b87a58056e1dce015b804c8056e0ea2015b84e18056e0582015b84ad8056e03e2015b83848056e0eae015b83a68056e06ea0edc8076c001c01db0e090076c005c01db01530076c002c01db014d0076c381401db01590076c125401db060d0076c10e401db096f0076c196401db08f70076c380401db031d0076c0c6c01db0f130076c0c6401db0e030076c03b402b701f100adc2a9c02b70be500adc17fc02b70ba900adc2adc02b702c100adc256c02b709c300adc270402b707090780403b6014e00ed81a2803b605c600ed816f803b6085600ed824a803b60c1a00ed84b7803b60caa00ed816b803b61c1200ed8700803b61c0600ed80768056e088a015b85578056e0ea2015b87848056e06ce015b804b8056e1e0a015b80028056e020a0a1e8076c1d3401db00a70076c0dcc01db03450076c380401db002f0076c196401db06570076c125401db02d70076c382401db02ff0076c296c01db031d0076c0c6c01db03690076c3ba401db04b90076c056c01db02c10076c19d401db00ed00b8c1f3402e3009500b8c2a4402e309ef03aa4056e014e015b84b78056e0cb2015b824a8056e1c12015b87008056e063a015b818d8056e012e015b83a88056e03e6015b853f8056e159e015b84e18056e1312015b838483c0202b302e900acc036c02b30ef102f3405361c02014d801780536092a014d8306805360872014d84b7805360cb2014d8003805361c12014d847b8053611e6014d817f805361c06014d852d80536063a014d818d805361e26014d818c805361c0e014d8216805360e2a014d8390805360ed2014d83e2805360eae014d83e680536154e014d87a6805361e96014d83848053616be014d83a6805361522014d83a880536029e014d819c8053605d2014d834f80536029a0159802e805660142015982f0805660d8601598527805660e06015986c88056605ce01598176805661352015987818056609be015985598056604aa026480a9c005c02a7000b00a9c125402a7060d00a9c10e402a7096f00a9c0b5c02a70e0900a9c23cc02a7000700a9c0bfc02a70e0300a9c296c02a70e0100a9c0c7402a7031b00a9c3c4c02a7031900a9c179402a70e0500a9c1c8402a7076900a9c1f1402a707cd00a9c2a9c02a70f4d00a9c3d2c02a7070900a9c1ee402a7074d00a9c2a4402a70e2b00a9c35c402a70d7500a9c1d4402a7014f00a9c0ba402a70eff00a9c1a7c02a7044500a9c017402a7005b00a9c1b0c02a7070300a9c04b40e49014f82bd8053e1c12014f818e8053e000e014f84958053e1de2014f85928053e0af20e4e800bc002c002f0495000bc1834002f0439000bc25bc002f0659000bc3824002f08f3000bc001c002f02ff000bc380c002f0a5b000bc3804002f0f13000bc0c64002f0e07000bc10b4002f0a8b000bc10ec002f01a9000bc1114002f0913000bc2354002f0ab7000bc2abc002f0b5f000bc1d44002f001700a7c00bc029f00e100a7c05b4029f0a6f00a7c0284029f014d00a7c17ac029f042b00a7c3814029f071500a7c1f14029f07e100a7c0b9c149d014d83a68053612de014d832a805361c06014d81b3805361e0a014d876e805360bda014d83e2805361c0a042a800bc3c4c002f0319000bc3824002f0007000bc0bfc002f0e03000bc296c002f08f3000bc2354002f08f7000bc3804002f031d000bc1794002f0eff000bc3814002f02e9000bc20bc002f00d9000bc1c84002f0def000bc37fc002f0ab9000bc0ecc1ded000b80038002e1c12000b847b8002e05fe000b87018002e14b6000b80908002e0016001780a68005e002e074e80a6c0c54029b0e0900a6c381c029b042700a6c10ac029b046100a6c3814029b043100a6c1f8c029b0e8900a6c10d4029b01d300a6c073c029b049500a6c3584029b0bd300a6c11140c19) (ReplayFast.packedGroup 3 0x65900a1c1cfc0287096f00a1c18340287043900a1c255c0287075700a1c1c240287044500a1c30e40287036900a1c10ec0287015900a1c30b402870ee900a1c02940287084304fc40416156e0105855782882020702d90081c3824020708f70081c0c7402070aa70081c39341441001780038005e1c120017847b8005e11e60017817f8005e1c060017852d8005e1c020017818e8005e1e260017818c8005e085e001782198005e002e0103821a8040e0e3a010383918040e0e520103838c8040e0862010385538040e1e9a010387028040e0856010382f28040e0bd6010380178040e01da010383a88040e02e2010382f68040e014e010380a68040e02b20103804b8040e150e010385748040e1332))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31d000bc3c4c002f0319000bc005c028702d900a1c288c02870eef00a1c040c028702c100a1c1724028704c100a1c1c840287095b00a1c11f402870e1100a1c383c02870e0500a1c0b9c0287042b00a1c17b40287010500a1c1c740287034500a1c0c6c0287031d00a1c270c02870e0900a1c38040287042f00a1c10cc0287049500a1c195c0287) (ReplayFast.packedGroup 0 0xbc0b5c002f000b000bc3824002f0007000bc0bfc002f0e03000bc296c002f))))
def a10 : List (Nat × Nat) := [(5,0xe283f41e20e406a030015c091), (11,0x5d00e283c41c80d406002b812201f), (118,0x358197438a1000708378132091), (129,0xba01c508003901c20d404f0244108021), (130,0x5d007c83c41c20d40678278122021), (167,0x1c507f83f01e20e406a030017c0ac0540270130084), (169,0x6b02aa033018007d01f80c005a029010007c03a019), (172,0xc680ff07883901c20d406780fc05e01f), (173,0x1974ba01c504e01b80c805e01f00bc05a029010007c032004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1004ec3824013b0007004ec0bfc013b0e03004ec296c013b0f37004ec0c74013b0c3d004ec1d34013b000b004ec3804013b0a8b004ec1d4c013b002b004ec0b5c013b08f3004ec0c6c013b02e9004ec036c013b00d5004ec0384013b0efb004ec3694013b043b004ec3ca4013b03b3004ec1834013b0e39004ec1254013b0723004ec3afc013b0d41004ec0144013b0059004ec01dc013b0507004ec15d4013b0dbf004ec2a34013b0303004ec152c013b082d004ec0b3c013b077f004ec271c013b071b004ec0ee4013b02fb02524002e1c02000b87018002e1516000b80008002e0ea6000b80038002e1c12000b847b8002e11e6000b817f8002e14b6000b87898002e0632000b82f28002e1c3e000b86b68002e1b46000b87028002e0862000b83908002e0f8a000b821a8002e092a000b83068002e002e000b86cc8002e1ce2000b87448002e0016009d879b8027603de009d840e802761ade009d817b802761cd2009d801d8027600b2009d82cb802760902009d802580276105e009d806c80276013a00a586f7802961bfe00a585b182fa200970e010025c00ac009702d70025c15cc009709ef0025c012c0f21009d8003802761c12009d847b8027605fe009d87018027614b6009d8789802760632009d840e8027603de009d82f2802761c0a009d8390802761b46009d816b802760002009d870080276063a009d817480276105e009d806c802761bde009d86ff802761e52009d869d802761a5a009d812e802760a0e009d844681d62002f0315000bc06a4002f074b02224002e1ae6000b82f28002e1c0a000b82188002e086a000b83b48002e08a2000b83e28002e0e42000b870f8002e1c02000b83a98002e0056000b816b8002e1c12000b847b8002e05fe000b87018002e14b6000b818c8002e1b32000b87388002e1e6e000b826b8002e1cce000b87428002e1766000b802c8002e05f6000b81418002e1b52000b85888002e0bd2000b80ce8002e0082000b807f8168a000300070000c3824000308f70000c23cc000302ff0000c380c00030a5b0000c0c7400030f130000c0c64000300170000c000400170ee10005c3b5c0017049d0005c082c001705310005c0724001706ff0005c2f7c00170f4d0005c30f400170cc70005c0f4c001700990005c0914001702410005c132c0017091f0005c101413a50001878980006063200018003800061c120001817f800061c060001852d80006002e0001818e80006001600018000802761b2e009d83a780276084e009d8215802761c0a009d8218802760e42009d821a802760f9a009d855380276092a009d830680276013a00a5816c8029613b200a58775802961b3a00a580d4810ea013b0001004ec3c4c013b0319004ec001c013b0e09004ec0bfc013b0e03004ec296c013b0017004ec1d3c013b0427004ec10ac013b0e05004ec1c54013b0db9004ec23c4013b0e01004ec35dc013b0431004ec10d4013b0495004ec1d5c013b0e07004ec10b4013b08f3004ec0c74013b0721004ec3d34013b045d004ec2a9c013b0ddb004ec386c013b07c5004ec27ac013b07cd004ec37dc013b000b004ec10a4013b042f004ec10cc013b0143004ec3d2c013b0a91004ec053c013b0edb004ec117c013b079f004ec1e74013b0dd9004ec0ba4013b0367004ec30b4013b009f004ec0274014b00a30052c0294028b0c1305334050e0002014387898050e0632014380038050e1c120143817f8050e1c060143852d8050e002e014383a78050e084e014382158050e1c0a0143838a8050e1b72014384788050e1c02014386bb8050e08620143821a8050e092a014383ab8050e0c1a014387038050e085a014384798050e063a014383908050e1e9a0143822e8050e1c36014383e28050e13d6014385538050e1bee014386ea8050e0016014386cb8050e11ee0143818d8050e0852014382178050e08660143821d8050e0352014382228050e1226014385578050e15720143822f8050e0f3a014386ec8050e0be6014381b38050e001a014384438050e08c6014380a180516185a0145843e80516013a056e80a1c10ac02870e0500a1c381c028702e900a1c2f8c028703b3077b4005e1c120017847b8005e063a001780f68005e154a001787268005e13b20017855382a8a0003000b0000c38240003031d0000c001c00030f130000c0c6400030e070000c005c000304270000c10ac000304610000c3814000304310000c1c84000304350000c1f3400030aa70000c12540003060d0000c10e40003000100a1c0b640287085300a1c3bac0287044500a1c06a4087500018213800060856000187028000608620001821a80006092a000183068000608720001870380006085a00018789800060632000187048000611e6000180038000605fe000187018000614b60001818e800060e42000187a68000608ba0001832b800060caa00018700800060ed20001838480006154e000183e6800060f8a0001838a80006005e0001816b800060616000180a1800060876000187a5800061522000180a7800061db60001822f800060f3e000185af8000605d200018555800061dda000180508000601460001805280006088a000186ca800060a8e0001842180006157200018532800060f42000182f98000608de000180358000602ba00018000813e20287042700a1c10ac02870e0500a1c10c40287043500a1c12540287071500a1c38040287065900a1c1d5c0287060d00a1c381c0287042d00a1c3c4c0287031900a1c3824028708f300a1c001c028702ff00a1c380c02870a5b00a1c0c740287072100a1c3d340287045d00a1c1cfc0287065700a1c1da40287070900a1c1f140287002f00a1c10a40287042f00a1c10cc028701a900a1c064c028700e100a1c11140287091300a1c214c028707e100a1c2ae40287045f00a1c1e7c028702e700a1c17cc02870c2d00a1c0284028701a700a1c028c028700a500a1c15240287041300a1c210c0287037f00a1c1e840287075500a1c1b041501) (ReplayFast.packedGroup 3 0x14385458050e0ea6014380158050e05ae0143847b8050e063a0143824a8050e12de014383068050e0876014380528050e0286014583a88051609ae01458537805160a3a014585d58051605160145802c82c5202870e0500a1c10ac02870f1300a1c0c640287000100a1c38240287000700a1c0bfc02870e0300a1c296c02870f3700a1c0c7402870c3d00a1c0b5c028708f700a1c23cc02870e0100a1c381c02870e8500a1c2ecc02870d3f00a1c0a0c028708e900a1c0f4c0287023500a1c2cdc028704e900a1c0c0c028701ff00a1c0a4c0287050700a1c17ac028708e100a1c350c02870d3d06fe402961c0200a58015802960ed200a583e2802961cce00a5802c81a7a013b0f13004ec0c64013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f700a2c23cc028b042f00a2c3a14028b0bb300a2c34fc028b02fb00a2c0a0c028b08e900a2c0f4c028b044f00a2c2fec028b023500a2c2cdc028b0dfd00a2c13a4028b01ff00a2c0a4c028b050700a2c34f411c1014387898050e0632014380008050e1c12014380038050e05fe014387018050e14b60143879b8050e0e9a014380058050e1c02) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43500a2c10c4028b0e0100a2c380c028b072700a2c3c4c028b031900a2c0004028b0e0900a2c001c028b02ff00a2c296c028b0f3700a2c0c74028b0c3d00a2c0b5c028b) (ReplayFast.packedGroup 0 0x28b))))))
def a11 : List (Nat × Nat) := [(0,0x38a0f10720350180091), (5,0x174038a0fe07883901a80c005700b804001f), (11,0x1dac1fc0c004081fc0fa011), (37,0x32f974038a11e04c01fc07c022010007c02200b), (78,0x174038a0fe07e83e01e20e406a030015c09c04200fc04001f), (82,0x358997caa81c506a017807c030010007c03a011), (161,0x1ac4ba01c507f03f41e20e406a030015c09c04200f804001f), (162,0x1ac038a0fd07883901a80c00570270132084017807c03a011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31006ac0354028b009d00a2c217c028b0c0100a2c135c028b0ecb00a2c12d4028b0b5b00a2c086c186100d58005803561c0200d58000803560ea600d58015803561c1200d5847980356000e00d5817f803561c0600d5852d80356063a00d5818d803561e2600d5818c803560b9200d58260803560e3a00d583908035612b600d584e1803561c2200d5824a803560cb200d584b7803561c0a00d583ab803560e1200d582158035602b200d585568035600b200d5805080356185e00d5861d8035605ce00d58402803560bda00d5826f8035609ba00d5814f80356052a08e0804ec3824013b08f3004ec3c4c013b0319004ec3984013b0edf004ec3944013b04d7004ec0774013b0e5d004ec396c0a3d00318000800c60ea600318003800c61c120031847b800c611e600318789800c6063200318701800c614f2003180188027616fa009d85cf8027618be009d876881cba006300070018c382400630a790018c1d34006300010018c1d4c006308f70018c23cc006302ff0018c380c00630a5b0018c38040063031d0018c3c4c006303190018c351400630d470018c35340063051f0018c381400630b5b0018c086c0063042b0018c2014006302b30018c0ad4006305eb0018c15d4006308e10018c238c006302930018c0fec00630d4f0018c17e4006307510018c135c00630a030018c0bdc006303390018c0d9c006307e90018c14e40063003b06174002e0002000b83a98002e000e000b87048002e11ee000b817f8002e1c06000b852d8002e1c02000b818e8002e1e26000b818c8002e00160031804e800c617ca0031840e800c60ea20031817b800c601aa0031806d800c607a200318146800c600620145818880516082201458473805161d7601458628814ba01ab0e01006ac00ac01ab0001006ac382401ab08f3006ac001c01ab02ff006ac380c01ab0a5b006ac3c4c01ab0319006ac183401ab0e39006ac125401ab0435006ac1c7401ab0723006ac1c9c01ab0431006ac381401ab042b006ac330c01ab0c57006ac397c01ab003b006ac023c01ab09f7006ac17b401ab0597006ac0c1c01ab0481006ac020401ab00130275400c6000e00318704800c611ee0031817f800c61c060031852d800c61e260031818c800c6013a0031840e800c6063a00318700800c617ca0031816b800c6000200318479800c6051a0031801880356073600d581ce803560b9200d58260803560a1e00d5827f8035607aa00d581ec8035604ca00d5823b80356081600d5814d8130a006300070018c3824006308f70018c0bfc00630e030018c296c00630f130018c0c640063009d0018c2074006302f70018c0c7400630e010018c2f94006307510018c002c00630a8b0018c0004006307530018c00ac006308f30018c3cdc006301430018c0bb4006302450018c1664006305750018c13b4006303070018c00c401ab063d006ac10d401ab0431006ac381401ab042b006ac17b401ab08b1006ac007c01ab0059006ac023c01ab077b006ac26b401ab05e7006ac34ec1bf9003183a8800c61c0200318701800c61516003183a9800c606360031824a800c612de00318306800c6087600318222800c601c2003180b6800c606d60031806a800c61c0a00318215800c60bda003180188051600760145863582202006300e10018c38040063002b0018c0b5c0063031b0018c21fc00630e8b0018c00c4028b063f00a2c02041a71014380038050e1c120143847b8050e05fe014387018050e14b6014387898050e06320143840e8050e063a014387008050e17ca014380008050e11e6014381e98050e09fe014385c98050e0542014382c98050e00c6014381ee8050e09a6014383038050e04ba014381258050e15aa07c6806ac1f1401ab08810734402760002009d83a98027605ae009d8003802761c12009d847b8027605fe009d87018027614b6009d818e802761e26009d818c80276013a00d58188803560e9600d585be8035612fe00d5820880356180a00d5875d8035609ae00d580ee80356092600d581cf803561d0a00d581e3803560f7a00d582738035607c608e8804ec0004013b0753004ec3c4c013b0e03004ec027401ab00db006ac183401ab0495006ac1c7401ab0f13006ac000401ab0753006ac027401ab00db006ac183401ab0495006ac10d401ab0431006ac381401ab0e01006ac380c01ab042f006ac10cc01ab000b006ac1ca401ab0a97006ac1c9c01ab0e39006ac1d3401ab0a8b006ac00ac01ab02d7006ac382401ab0007006ac0bfc01ab0a5b006ac0c6401ab00d500a1c330c02870ebf00a1c01640287010d00a1c151c02870c2702a44036e087600db800b810e201ab009d006ac1d3401ab000b006ac380401ab0001006ac1d4c01ab002b006ac0b5c01ab0007006ac382401ab08f7006ac23cc01ab02ff006ac380c01ab0a5b006ac0c7401ab0f13006ac0c6401ab042f006ac10cc01ab047b006ac18dc01ab02e9006ac036c01ab00d500a1c038402870efb00a1c37340287043b00a1c207c02870da500a1c0ecc0287060d00a1c38e40287049500a1c10d40287043100a1c381402870cc300a1c3a4c02870ebf00a1c1d440287005100a1c292c028703c100a1c3994028701dd00a1c113c0287051b00a1c10640287091700a1c095c028701d700a1c13b40287049b00a1c228c0999009d83a6802760016009d8700802760002009d83a9802760056009d8704802760636009d8003802761e26009d818c802761c06009d8217802760866009d870380276085a009d804e8050e0582014382e48050e09820143838e8050e12b60143824a8050e0cb2014384b78050e152e014383068050e0876014380708050e15120143802c8050e0142014386178050e18760143840c8050e05ce0ce6804ec1d34013b000b004ec0004013b0753004ec0b5c013b0007004ec3824013b08f7004ec0bfc013b0e03004ec296c013b031d004ec3c4c013b0319004ec02740287014300a2c0514029b04d700a6c1474029b0bab00a6c0a2c07a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14d82878053609fe014d81ea8053607b2014d82be805360816026480a2c001c028b0e0900a2c23dc028b08f300a2c0bfc028b0e0300a2c296c028b0f1300a2c0c64028b0edf00a2c269c028b097b00a2c1064028b093d00a2c1aac028b059904be40356000e00d587048035611ee00d5817f803561c0600d5852d803561e2600d5818c80356103a00d580008035611e600d5818e8035607a200d581468035614f200d5859d803561a8e00d5828f8035616b600d5869180356056a00d581ce8035608ea052e8018c002c00630e010018c0004006307530018c00ac006302d70018c001c00630e090018c23dc006308f30018c0bfc00630e030018c296c0063031d0018c3c4c006303190018c1d340063) (ReplayFast.packedGroup 2 0xa6c3824029b02ff00a6c380c029b0a5b00a6c0c74029b0c4100a6c2ad4029b050700a6c091c029b0ab1030340516000201458003805161c120145847b8051611e60145817f805161c060145852d805161e260145818c80516028a014d873080536175e014d85ad805360736014d81ce805360982))))
def a12 : List (Nat × Nat) := [(5,0xba01c507f03c41c80d406002b804001f), (24,0xba01c507883901a80c0057027004001f), (78,0x38a0ff07e03e01e20e407083781800ae04f0270120084), (106,0x38a0ff07e83c41c80d406002b813c09d), (109,0xed60fe07e0300102011), (161,0x7141fa0f807883901a80c806002b813a084), (162,0xe283fc1f80f807883901b20d406002b813c098), (166,0x7141f20f107703841b60d4064030015c0a804e824010807e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0500acc10ac02b3014f00acc0f4c02b30f1300acc0c6402b30e0900acc001c02b302ff00acc296c02b30f3700acc002c02b3074f00acc1f4402b30af900acc1d4402b308f300acc0bdc02b30e5f00acc3cac02b300e106fe4053e1e26014f818c8053e0002014f87048053e000e014f817f8053e1c06014f852d8053e1e6e014f80058053e0e9e014f857c8053e0ea2014f83a98053e11ee014f84798053e0b9e014f80318053e05ee0e5e806ac380401ab0001006ac1d4c01ab0e09006ac001c01ab02ff006ac380c01ab0a5b006ac23cc01ab000b006ac1d3c01ab074d006ac2be401ab0751006ac3c4c01ab0319006ac3cdc01ab0031006ac00b401ab07d1006ac0c7401ab0495006ac25bc01ab060d006ac10ec01ab0445006ac05b401ab005f006ac381401ab0f1d006ac10ac01ab00d500a7c3054029f049b00a7c17b4029f030700a7c0a6c029f001b00a7c34cc029f0d2500a7c34e4029f05e700a7c0204029f0a6300a7c18fc029f009b02fe4038613fe00e1813b803860bae00e1815d80386076a0a9c806ac381401ab0e01006ac125401ab060d006ac10ec01ab016d006ac382401ab08f3006ac34a41a69005f83a88017e06d6005f84b78017e0e9a005f819c8017e1c12005f847b8017e1c02005f818e8017e0636005f83b48017e0f8a005f87378017e08a2005f84c38017e00a2005f801d8017e021a005f85dd8017e0be6005f83818017e003a005f808c8017e008e005f828d8017e05f6005f81418017e0e36005f82f48017e070a005f80228017e0216005f82408017e065e0a0a8023c08fc008f096b0023c0994008f09b50023c0bbc02150031819c800c61c020031818e800c60636003182f2800c61c3e003186d1800c61b3e00318702800c61cde003181b5800c608620031838a800c60ed200318028800c600760031821a800c6137e003185dd800c6130e00318753800c60e06003186f7800c6023200318667800c61bce00318375800c60f1a0031829c800c6008e07108005c000400170e090005c0c74001700070005c3c4c001703190005c381c0017042d0005c10a4001702d70005c002c006304270018c10ac00630e050018c10c4006307210018c10d4006304950018c183400630031002fc0b6400bf0e49002fc276400bf0e71002fc10ec00bf01a90222400c6001600318213800c6085600318702800c60e420031816b800c6000200318003800c61c120031847b800c611e60031817f800c61c060031852d800c61c020031818e800c61e260031818c800c60062005f85f28017e103a005f802f80356062e00d5806a80386028a00e184738038604fa00e187638053200bf0007002fc382400bf08f7002fc0bfc00bf0e03002fc296c00bf0f13002fc0c6400bf0031002fc207400bf031d002fc380400bf0be5002fc002c00bf0427002fc10ac00bf0e05002fc1c5400bf0431002fc10d400bf0659002fc381c00bf0461002fc125400bf0757002fc183400bf07c5002fc1da400bf0001002fc0b5c00bf0e17002fc10b400bf043b002fc038400bf005f00a7c036c029f043900a7c38bc029f0d8100a7c06a4029f044500a7c1f84029f027900a7c3304029f05e300a7c02840d11005f80038017e1c12005f847b8017e05fe005f87018017e14b6005f87898017e0632005f80188017e103a005f818e8017e1c02005f85f28017e0016005f82138017e0856005f87028017e0e2a005f82188017e086a005f824a8017e08a6005f83b48017e0e42005f87038017e08c2005f80008017e11e6005f818d8017e1e6e005f802f8053e0286014f85be81d6200bf00e1002fc109c00bf042b002fc381400bf0431002fc10d400bf0659002fc0b5c00bf0e17002fc381c00bf042d002fc0bb400bf0245002fc25ac00bf0703002fc166400bf04ed002fc117c00bf0307002fc0a6c00bf044d002fc020c00bf0811002fc34e400bf00a1002fc007c00bf068906c0400c6001600318213800c6085600318702800c60e420031816b800c6000200318003800c61c120031847b800c611e600318789800c606320031802f800c60062014f804e8053e10be014f84298053e09ae014f876983b2a0063005f0018c381c0063000b0018c109c006304610018c35540061005f80058017e084e005f82158017e1c0a005f838a8017e0862005f821a8017e0cb2005f87008017e1c0e005f82308017e092a005f83ab8017e0c1a005f83b48017e0e12005f83e28017e0002005f816b8017e1c2e005f87048017e1e26005f818c8017e085a005f821d8017e01c2005f80188017e01b6005f821c8017e1c5e005f86c78017e0352005f834f8017e088a005f80508017e198207e08018c002c006304270018c10ac00630e050018c10c4006304350018c1964006304950018c1da4006304510018c1f14006307210018c1c5400630e010018c0004006302d70018c381c006304610018c385c006300070018c3824006308f70018c23cc006302ff0018c380c00630a5b0018c0c740063031b0018c3c4c006303190018c10b4006304290018c1f8c00630b970018c3cdc006304d70018c077400630e850018c2ecc006302830018c23a4006303d30018c1f54006302350018c2cdc006304e90018c07fc006302930018c1174006306f70018c1ea4006300a10018c026c006307550018c3b9400630d6b03524002e05ae000b80008002e1c12000b87008002e063a000b80038002e1e26000b818c8002e0ea6000b8005800c60fd60031802f800c617ca074c8005c0004001707530005c0b5c001700070005c3824001708f70005c23cc001702ff0005c380c00170a5b0005c38040017031d0005c0c6c00170f130005c0c640017000b0018c0c5c0063003100a7c2f94029f081d00a7c1d44029f00d500a7c0514029f085f00a7c239c029f027d00a7c0ba4029f0ec700a7c0534029f02c100a7c1724029f071d00a7c256c029f09c300a7c3844029f0e0f00a7c1254029f065900a7c25bc029f075700a7c1c24029f00ab00a7c220416b1) (ReplayFast.packedGroup 4 0xc60e9a00318003800c61c1200318005800c60e9e0031857c800c60ea20031819c800c60002003183a9800c611ee00318479800c605fe00318701800c614b600318700800c6063a00318789800c6063200318217800c608660031823d800c60c6e0031879b800c60062008180168020601aa0081821a802060e4e00818218802061c0a0081821580206029e008181e980206089e0081800e802060e7a0081802880206011e008180ac80206103e008181b5802060102015d828d8057605f6015d8582805760a6a015d86fe8057606ae015d86988057616520d268040c10ec01030e390040c38040103002d0040c3824010308f30040c001c010302ff0040c380c01030a5b0040c0c7401030f130040c0c64010302f70040c091401030e5f0040c1ec4010304ed0040c37140103063f0040c0c1c010300810275405661c0201598000805660ea601598016805661e260159818c805661c12015980038056605fe015987018056614b60159879b80566085e0159839380566086a01598218805661c0a0159821580566029e01598227805660e7a015980478056600a20159800e805660016015983a78056615f2015983a88056606720159847b8056611e60159818e805661e3a015980ac805760a36015d817d80576160a015d829a805761bfa015d81ab8057616520d2680acc10d402b3043100acc3c7402b3031d00acc380402b3000100acc1d4c02b30e0300acc1c9c02b3))
def a13 : List (Nat × Nat) := [(5,0x7141e20e406a030015c01f), (24,0x5d00e283f81fa0f807883901a80c00570270108020), (35,0xd6214e08c03b81c20de06c834019e0c906282380dc05e02a014009e038010006402800e), (47,0x358997cba01c508003f41dc0e106a034013809804701fc0f206e018008002200e), (112,0x4001fa0ee07083641a80d0067832418a0bb05702b011c03a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4587018011614b60045870080116063a0045818d801161e260045818c80116085e00458219801160e9e004583a9801160e9a0045806d801160e9600458306801160c2a0045871c80116092a004583a480116086a0045838e801160e4600458394801160e32004585e0801160e4e004582478011608620045831580116067200458702801160856004582f28011619860045854b801161642004580288011600760045808680116008a008181768020608320081849e802060c7a0081817c80206104600818452802061b9200818092802060d76008181b5802061cbe008186cd802060f62008185af802061d2e00818375837f2008b03390022c1254008b04350022c1d2c008b0e030022c10bc008b04330022c0f4c008b04490022c2a7c008b0bbb0022c1764008b0dc90022c364c008b01410022c04dc008b03750022c306c008b05370022c03cc008b03850085400c6000200318003800c6006200458213801160856004587028011608620045839080116086a0045824a801160c1a00458022802061d7604448022c3804008b00310022c109c008b042b0022c3814008b04310022c10d4008b07690022c1254008b060d0022c10ec008b09870022c1954008b00010022c1f14008b0e070022c1184008b042d0022c10a4008b06570022c1d1c008b095d0022c1964008b0f130022c0c64008b0e090022c001c008b02ff0022c380c008b0a5b0022c1c84008b0f370022c10bc008b04330022c1c54008b0a970022c2e5c008b000b0022c23dc008b08f30022c0114010300d50040c020401070e1d0041c0a9c01070cc10041c035c010700dd0041c374c01070ccf06f940206084e00818215802061c0a00818390802061c120081806a802060fa20081818e80206063600818789802060632008184798020608620081821a80206092a00818306802060876008180b980206008a008180418020605da008183818020608320081832a802060f8a008187038020608c20081870080206085a00818214802060cae008183a38020612ba0081832c80206172e0081838a8020605fe008187018020614b60081839e802060102014f803b8053e03fe014f81528053e0526014f81208053e08ba014f82838053e11c2014f837b8053e04ca014f81e78053e1082014f84e48053e081e014f816d8132201ab0427006ac10ac01ab0e05006ac0c7401ab031b006ac3c4c01ab0319006ac382401ab08f3006ac10c401ab0435006ac125401ab060d006ac10ec01ab0173006ac011401ab0083006ac0bb401ab0703006ac380401ab0769006ac261c01ab0655006ac1f1401ab0e07006ac118401ab042d006ac10a401ab0657006ac1d1c01ab095d006ac196401ab0e03006ac10bc01ab0433006ac1c5401ab0a97006ac2e5c01ab07e3006ac1c8401ab02ff006ac296c01ab0e1b006ac376c01ab04d7006ac0a9c01ab0081006ac3a1401ab0cc1006ac07fc01ab0293006ac0a0c01ab00d7006ac2f8c01ab0507006ac34f411c1008382138020e0856008387028020e08620083821a8020e0caa008383e28020e1c0e008382308020e1c02008382168020e08520083832b8020e0e8e008384ae8020e1c12008383ac8020e0be6008385c98020e0516008382c98020e0b9e008380318020e08ba008381818020e05ee008382528020e06d2008383408020e061a008380bf8154a008b0f130022c109c008b042b0022c3814008b04310022c10d4008b04950022c1834008b043b0022c05cc008b0e090022c0c64008b0b970022c1c84008b08f30022c0bfc008b0e030022c296c008b031d0022c0c6c008b0e070022c10b4008b04290022c363c008b0d890022c2be4008b07d10022c3604008b08990022c0114010702ed0041c1064010707030041c0204010701ff0041c0a94010702930041c0904010705070041c2384010702650041c0f3c010709c90041c1de40107040f0041c0eec099100818213802060856008187028020608620081821a802060caa008183e2802061c0e00818230802061c02008182168020608520081832b802060e8e008184ae80206092a008183068020608760081838a8020608a60081832c802061c12008184798020605fe008187018020614b600818789802060632008182cc8020609da008182ba8020608be008181838020605360081801180206089a00818041802061a7200818697834da008b036b0022c109c008b042b0022c3814008b0e090022c381c008b042d0022c1d64008b05f30022c2e4c008b028b0022c164c008b00630022c04b4008b045d0022c0c0c008b04a50022c1c94008b030d0022c06040aa500318000800c61c1200318479800c6000e0031817f800c61c060031852d800c61c020031818e800c60ea6003183a6800c60062004581888011616fa004585bd80116180a0045875d801161436004584c480116092600458173801160eb200458708801160e5e004581d28011616360045801680116092a004586fe80116185e004583068011601360045821d8011601ae0e368018c001c00630e090018c002c0063074f0018c2be4006307510018c1d34006300010018c1d4c00630f130018c0c6400630e030018c00c4008b05c90022c1304008b071d0022c1c84008b0e110022c25bc008b0e050022c0114010302e70040c3394100900458789801161c060045838e80116092a00458306801160876004582228011602e6004587008011606360045826080116063a004582e4801161386004584c380116005a0045822880116085e004582198011612b60045854b801160e420045819c80116000200458003801161c120045847b8011605fe0045852d801160632004585898011600a20045801d801160346004585dd80116161e0045800e80116023200458022802060a360081817d802060506008185cd802060e36008182f4802061bfa008181c3802061a6204128022c1254008b060d0022c1114008b036b0022c0ce4008b02f70022c13fc008b07b10022c17dc008b063f0022c01140d0d) (ReplayFast.packedGroup 4 0x63000b0018c0004006300070018c3824006308f70018c23cc006302ff0018c380c00630a5b0018c38040063031d0018c3c4c006303190018c10bc006304330018c381c006300310022c011400d704270035c10ac00d704610035c381400d704310035c1c5400d707210035c10d400d70a970035c125400d7060d0035c10ec00d700db0035c10e400d70d890035c06a400d707d10035c111400d70bf10035c1f8400d70d810035c0b9c00d7006b0040c10640103027d0040c24f4010302970040c146c010306270040c1664010305750040c0fac010303e70040c131c010304cb0040c1fe4010304070284401ae1c12006b8789801ae0632006b8213801ae0856006b8702801ae0fc2006b8173801ae0862006b821a801ae0caa006b83e2801ae1c0e006b8230801ae1c02006b8216801ae0852006b832b801ae0e8e006b84ae801ae0e42006b838a801ae11e6006b818e801ae0eb2006b82f9801ae00d6008181e28020609360081812a80206053a008181328020611c2008181ff80206047a008183828020609b2008181dd803ea00d704270035c10ac00d70e050035c10c400d704350035c196400d704950035c381c00d704610035c3c4c00d703190035c10b400d7045d0035c15d400d7000d0035c0c0c00d702910035c1bdc00d7006b0040c03c4010304f90040c289c0103019f02d84011600620045800580116000200458003801161c120045847b8011605fe))
def a14 : List (Nat × Nat) := [(24,0x1c507f03c41c80d406002b8138020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31d0041c3c4c010703190041c2d94010701e90041c3a740107051d0041c2ce401070ba90041c0a14010708b50041c3a8c010705030041c1aac0107049b0041c2b640af9002d8018800b6008a002d8000800b6000e002d8704800b611ee002d8479800b61c02002d818e800b61e26002d818c800b6005a0083842f8020e010600cd821380336085600cd870280336086200cd821a80336092a00cd830680336087200cd80668035e019e00d7874c8035e17e20eb88067c10c4019f04350067c3824019f08530067c3c4c019f03190067c135c019f0ed3076840336010600cd821380336085600cd870280336086200cd821a803360caa00cd8000803360f8a00cd87038033608c200cd870080336085a00cd8214803360cae00cd83a38033612ba00cd801880336008a00cd824a803360c1a00cd821c803360e2a00cd8229803360cb200cd83b48033608a200cd801680336134200cd870480336000e00cd8429803361e2600cd818c803360fc200cd83908033611e600cd847b8033610be00cd817480336001600cd817f803361c0600cd852d80336063a00cd8717803361b1e00cd86c480336198200cd874c803361d3a00cd85f88033603ce00cd804f80336019a00cf82318033e048600cf86ff8033e113200cf82cd8033e107e00cf82cc8033e0bd200cf82268033e161207a48041c00c401070e090041c23cc010700070041c23dc01070f130041c0c640107002d0041c217c010702e90041c01140107000b0041c000401070e010041c0c7401070e030041c1d3c010707530041c3a6401070e9d0041c2fc4010700830067c1724019f04c10067c1c74019f0eb707054020e1c12008380038020e0016008383a78020e1d3a008384798020e11ee0083874c8020e0002008383a98020e1e260083818c8020e10be008380228020e05fe008387018020e14b60083818e8020e0486008386008020e0fa2008382cc8020e166a008380f38020e1212008385848020e0492008384738020e11c60083828d8020e05520083812c8020e0efa0083820681f0a005b00310016c0114005b00010016c001c005b0e090016c23dc005b08f30016c0bfc005b0e030016c296c005b0e010016c3c4c005b03190016c381c005b042d0016c10a4005b002d0041c109c0107042b0041c118401070e050041c10c4010707210041c1f14010704350041c0274010700810041c1254010706550041c195c01070e990041c3a740107060d0041c1d1c010704630041c37fc010704390041c11140107095d0041c033c01070ead0041c33141d35002d8018800b60016002d8000800b6000e002d8704800b611ee002d8479800b61c02002d818e800b61c06002d83a7800b60ea6002d83a6800b61d32002d874e800b60106002d82e4800b60982002d838e800b60e42002d84ad800b61c22002d8709800b6092a002d832c800b61c0a002d83ab800b6005a00d782158035e0bce00d780678035e1d6a00d781738035e100a00d780548035e0df200d782f68035e076e09808041c3824010700070041c00c40107000b0041c1d3c01070e9d0041c23cc010708f70041c3a640107074d0041c0004010707530041c0114010702ff0041c380c01070a5b0041c0c740107031b0041c3c4c010703190041c381c0107042d0041c0204010707510041c020c01af00d70078c035401e30e050078c37f401e3042b0078c179c01e3034f0078c033c01e303630078c037401e302ed0078c106401e3093d0078c0be401e300f30078c1bec01e30a030078c3abc01e300f1007dc25cc01f70655007dc1cfc01f70379007dc1c4401f7037d031a403ce11e600f3860a803ce12fa049a8078c382401e300070078c00c401e3000b0078c1d3c01e30e9d0078c011401e300010078c1d4c01e3074d0078c3c4c01e303190078c020401e307510078c381c01e3042d0078c23cc01e308f70078c3a6401e300830078c035c01e300d50078c37f401e30e050078c179c01e300cf0078c10ac01e30e010078c00b401e3057b0078c15e401e302ff0078c380c01e30a5b0078c1bec01e30e4f0078c17ac01e30a030078c1b4c01e30893072f4037611ee00dd84798037607a600dd854f80376154200dd81ea8037611c200dd82be80376055e0502806ac10c401ab0435006ac125401ab096f006ac183401ab0e67006ac10e401ab00d502224035e1c1200d7818e8035e05ce00d780558035e015200d785f68035e180605e0806ac0ce401ab031d006ac0c6c01ab0051006ac00ec01ab0823006ac2eec0e05008387038020e0bca008382308020e1b32008386f38020e0bea008387028020e1d3e0083875983ac201030e090040c23dc010301eb072640116062e0045800580116000200458003801161c120045847b8011611e60045818e801161e260045818c80116062a0045853c8011605d20045804080116008a008382f28020e1b16008386bb8020e1b3e008387028020e18b60083874c8020e0e420ea48040c382401030c5d075e401161c1200458479801161a92004586a68352a0063000b0018c0004006300070018c3c4c006300310022c011400d7006b0040c109c0103042b0040c3814010304310040c10d4010304950040c18340103043b0040c036c010304390040c3624010301a90040c2d940889006b8704801ae11ee006b818c801ae1c06006b83a7801ae0ea6006b80f4801ae01b6006b85d4801ae12c2006b8306801ae092a072e8022c0c74008b0f130022c0c64008b00070022c3804008b0e090022c00c4008b0be50022c002c008b00010022c23dc008b08f30022c0bfc008b0e030022c296c008b042f0022c10cc008b0e070022c0a34008b09dd0022c1474008b0d890022c1d3c008b0e1b0022c36e4008b0d770022c3684008b0e170022c2a64008b04270022c23c4008b042b0022c3814008b04310022c1c54008b07210022c1da4008b07c50022c2e5c008b04350022c3cdc008b04950022c261c008b02a70022c34ac008b02e90022c2f8c008b0b1b0022c34b40285) (ReplayFast.packedGroup 3 0x435006bc125401af060d006bc10ec01af01a902224033605b200cd870480336063200cd8701803360ea600cd806d803360e8600cd830680336092a0a4a8018c3824006302ff0018c380c00630a5b0018c0b64006304e30018c1f8c00630d3f0018c381400630e230018c10ac0063042703a1400b60016002d8000800b6000e002d8704800b611ee002d8479800b605fe002d8701800b614b6002d8700800b6063a002d8789800b60632002d8018800b6062e002d8022800b6005a00cd85f280336103a00cd8041803360e9e00cd80a280336084e00cd84738033604fa00cd8215803361d8e00cd80a6803360e420e048041c001c01070e090041c23dc010708f30041c0bfc01070e030041c296c0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf1827a803c60c1a00f181f4803c60a0600f183e0803c612f600f181fa803c60d5600f182cc8132a019b0e090066c0bfc019b0e030066c296c019b08f70066c0c64019b02d90066c1474019b00310066c0a3400d50031816c800c601ae00318702800c6085600318213800c60632003180188033201af0e09006bc10c401af0853006bc39c401af) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf1852d803c611ee00f1816c803c60a3a00f18271803c611e600f1818e803c60e9e00f183a9803c60e8600f1874c803c61aa200f1813f803c615a200f1813d803c6092a) (ReplayFast.packedGroup 0 0xf18704803c605fe))))))
def a15 : List (Nat × Nat) := [(22,0x7141e20e406a030015c020), (24,0x38a0fe07883841bc0c004e0240102021), (34,0xe283fc1fa0f107203501800ae), (53,0x7141fc0fc07883841a80c004e824010201e), (64,0xe284001c80e106a027c132084), (65,0x1c507f83f01e20e406a030013e09d), (102,0x38a0fe07883841a80c0048020404201e), (103,0x65f0e283fc1f20f107203841800bf04f0270120011), (106,0xcbe5d00e283f01f00300100074032011), (107,0x197c38a0fe0788384140081), (110,0x4001fe0fc07c03c41c80e106a034019e0c806282e8130084), (120,0xcba5d00e284001fe0fc07883901c20d404e024004201e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccf004ec3aac013b0dff004ec023c013b011f004ec19e4013b0ea9004ec38640c85008787048021e15f2008783e58021e16ae0087847b8021e11e60087820c8021e0b26008782e78021e153e008782698021e1566008781ee8021e15aa008783d18021e049607c68041c10ac01070e050041c1da4010704310041c10d4010704510041c1f14010707210041c3824010708f70041c38040107031b0041c381c010704d70041c3a1401070bb30041c3a34010702fb0041c0a0c010705ef0041c118c010705e90041c020c010f0ddb0043c3874010f00df0043c1894010f005904424020e003e008387008020e0232008382188020e086a008383b48020e130e008383e28020e06e2008380208020e1c36008383158020e1cce008383ca8020e18c2008380288020e09020083819981c6a0083002b0020c037c008300410379401ee1d760444802fc000400bf0e07002fc10b400bf0429002fc001c00bf0e09002fc3c4c00bf0319002fc0bfc00bf0e03002fc296c00bf000b002fc109c00bf042b002fc381400bf07e3002fc1c8400bf0cc9002fc117c00bf0045002fc2be400bf0899002fc360400bf0d8f002fc0dc400bf0e2f002fc1c5400bf0431002fc10d400bf0495002fc114c00bf0b57002fc1e7c00bf0769002fc114400bf0659002fc2e5c00bf02e7002fc1f1400bf045d002fc23dc00bf08f3002fc380400bf031d002fc0da400bf005f003dc361c00f703d3003dc131c00f70023003dc020c00f70d8d003dc333c00f7022b003dc118c00f7009d003dc17a400f70135003dc14d400f7007b0043c024c010f0b0b0043c26c4010f08c10043c021c0f41009d81e68027603ca0b188041c117c010700230041c10a4010708990041c0dc40107079f0041c29a40107085d0041c2c2c0107044b0041c1134010709cd0041c081c010702510041c0b4c128d005f87048017e15f2005f81b88017e0856005f87028017e172e005f81738017e0f8a005f818e8017e0636005f87038017e05e2005f82e78017e15fe005f83818017e05ee005f82318017e0e4a005f802982c72008b0d8f0022c0dc4008b0e2f0022c3804008b042b0022c3814008b04310022c10d4008b07690022c261c008b04510022c1f14008b07210022c3824008b08f70022c381c008b0d890022c135c008b09570022c3a14008b0bb30022c3a34008b02fb0022c0a0c008b0d870022c118c008b05e90022c008c008b00df0022c01040de5002d8704800b6000e002d817f800b61c06002d852d800b60016002d85ab800b60002002d8479800b61c02002d8789800b60632002d83a9800b60e9a002d8016801160622004585be80116160e004585bd80116180a0045875d8011605ce004583ac80116131200458397801161c1e0045870280116092a0045832c8011612de004582158011616b2004582f68011600ee0045804780116068a0045858b801160606004581488011616c60045837b801161c26004582e2801160cf2047e8016c1d34005b00010016c1d4c005b0e090016c001c005b02ff0016c380c005b0a5b0016c002c005b0b570016c3804005b031d0016c3c4c005b002d0022c2be4008b07510022c0ce4008b0045002fc0b0400bf05c9002fc130400bf071d002fc1c8400bf03a1002fc0e9400bf0e0f002fc125400bf096f002fc381400bf0e8f002fc0d9c00bf0009002fc183400bf062b002fc10ac00bf0801002fc111400bf05ed002fc006c00bf0345002fc186c00bf017d03c7401160e9a00458003801161c12004580168011615f2004583a88011606720045800580116039600458000801160ea60045817f801161c060045852d8011616ae0045847b8011611e60045870080116063a004587898011606320045861e8011619920045817380116008a005f87028017e0856005f82f58017e1406005f82f68017e0036005f81b88017e0c36005f82fe8017e05ee005f80288017e0a36005f817d814d2008b0e010022c10c4008b07150022c1f14008b04350022c1254008b096f0022c1834008b062b0022c10ec008b04450022c26fc00bd002d83a6800b60002002d83a9800b61c12002d8003800b605fe002d8701800b614b6002d8005800b616ae002d847b800b61c02002d818e800b61e26002d818c800b60e9e002d8015800b6005a004582fc801160ea20045826b8011605ee0045819c801160a3a0045806b80116175600458145801161c0a004581e9801161c1e00458215801160742004581d28011606ce00458004801161d1e0045829c8011610020045801d830ba005b00010016c1d4c005b0e090016c001c005b02ff0016c380c005b0a5b0016c002c005b0b570016c0c54005b08f70016c0c74005b0f130016c0c64005b0bb30016c00b4008b04c10022c1c84008b03a10022c0e94008b0e0f0022c3814008b0e8f0022c10ac008b08010022c3a440bd9002d8003800b61c12002d817f800b61c06002d852d800b61e26002d818c800b611ee002d8742800b611d2002d817a800b605f6002d85d9800b61c02002d83a7800b61516002d83a6800b60002002d83a9800b60016002d85ab800b6062a002d818e800b6085e002d8219800b608f6002d831b800b6187a002d8746800b61992002d81e9800b605ce002d8176800b6003a002d8702800b60856002d82f3800b60bd6002d82f6800b60036002d81b8800b61d06002d806f800b61d0e081e800ec3804003b074f000ec00ac003b074d000ec0c74003b031b000ec1e44003b0703000ec260c003b073d000ec0074005b0051038d4002e0002000b80038002e1e26000b8005800b6005a0045806680116008a0083804e8020e010600f1872583622013b0f13004ec001c013b0001004ec002c013b002d004ec0334013b0045004ec3824013b02ff004ec380c013b0a5b004ec23dc013b0319004ec0b64013b051d004ec138c013b08f3004ec0c74013b00f1004ec109c013b042b004ec3814013b0721004ec214c013b009d0079c393401e70e590079c29d401e700dd0079c09140b31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2d817f800b61c06002d852d800b61c02002d8789800b60632002d8703800b6085a002d8214800b616ae002d80168017e084e005f822e8017e0856005f87028017e0862005f83908017e0f8a005f83f18017e172e005f821a8017e1992005f81738017e092a005f832b8017e0cb2005f822f8017e0f3e005f83068017e0e8e005f821d8017e00f6005f81888017e06d2005f802f8020e01060087857c8021e010e009d82f7802760232009d804e803c61c3a00f18246803c60c5600f18737803c6001200f18436803c6011e00f1824f803c602fa00f183bb803c606b207b0804ec10ac013b0e05004ec10c4013b0f13004ec0c64013b0007004ec3824013b02ff004ec380c013b0a5b004ec0004013b000b004ec1c84013b0311004ec021c013b05ef004ec007c013b0e01004ec0464013b0af9004ec0da4013b0b97004ec0b9c013b0435004ec381c013b042d004ec10a4013b009d0078c118c01e300f10079c2c0401e703390079c002401e7061b0079c05f417fd00f181b8803c61c0200f1808c803c60f8a00f18315803c61cce00f18605803c600ee00f180b1803c6136207a0804ec0dc4013b0e05004ec10c4013b0f13004ec0c64013b0007004ec3824013b02ff004ec380c013b0a5b004ec0004013b000b004ec1c84013b0311004ec021c013b05ef004ec007c013b0af9004ec0da4013b0435004ec1964013b0495004ec2e5c013b02e7004ec1f2c013b08f3004ec381c013b042d004ec08b4013b) (ReplayFast.packedGroup 0 0x2d8005800b60002002d8704800b6000e))))
def a16 : List (Nat × Nat) := [(5,0x38a0f107203501800ae), (14,0x197cba01c504f02700b805602400c0040011), (22,0x1c507f03f41e20e406a0300138020), (32,0x3f81780b805b02780f006e02000f807402200c), (34,0xbf21c508003f41c80e106a03401800af050827813809003f80b4040010), (61,0x1dac38a0fe07e83c41c80e106a0240108078)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f0006c004c001b04270006c1174001b042b0006c3814001b04310006c1da4001b07c50006c10d4001b04950006c1834001b043b0006c036c001b04390006c06a4001b0e2f0006c3604001b04450006c255c001b02790006c09f4001b05e30006c17cc001b00350006c03bc001b000d003dc1b8c00f70519003dc067c0b490013816b8004e1c12001387008004e1e26001387018004e085e001382198004e0ea6001383a88004e01b6001380158004e0c1a0013871c8004e092a0013821a8004e0e460013838c8004e0e4e001382188004e1c0a001382158004e0bda0013871d8004e00760013802c8004e0b2e001386278004e0902001381748004e00260f2c801ec001c007b0e09001ec23dc007b02ff001ec380c007b0a5b001ec3c4c007b0319001ec00b4007b081d001ec0c74007b0e01001ec2f94007b000b001ec0004007b08f3001ec2d5c007b003d003dc109c00f7042b003dc381400f70721003dc1f2c00f70cc9003dc012c00f703d3003dc134c00f70b7d003dc164c00f70a9f003dc2acc00f703dd003dc23ec00f70ad5003dc092c0f8d003d818e800f61e26003d818c800f61c12003d8016800f6000e003d862d800f605fe003d8701800f614b6003d8005800f616ae003d847b800f6103a003d817b800f61c02003d85f2800f60002003d8479800f60636003d83a9800f60ea2003d83a7800f6007a007b82e4801ee0982007b838e801ee0e42007b84ad801ee0742007b81d2801ee1386007b8707801ee092a007b832c801ee12de007b8702801ee1d1e007b81b3801ee0012007b8215801ee1002007b82f6801ee16b2007b81a2801ee0076007b803b801ee0bba007b82e0801ee0aae007b82aa801ee006a007b82f3801ee0606007b81c7801ee05ba007b82f1801ee091606f6801ec3804007b0001001ec1d4c007b031d001ec3c4c007b0319001ec3824007b002d001ec001c007b0c5b001ec1d3c007b002b001ec2f94007b0751001ec0bfc007b0e03001ec296c007b000b001ec2d5c007b08f7001ec2074007b02f7001ec23cc007b0c3d001ec3324007b02e7001ec00f400f70e05003dc10ac00f705eb003dc17b400f70367003dc0d1400f7004b003dc0f4c00f70b7d003dc164c00f70829003dc2a7c00f709a7003dc0c0c00f704cd003dc0ee400f703b5003dc0f7400f709f5003dc0ff400f7078b003dc36dc00f709b7072b4012e07a2004b818e8012e1c12004b862d8012e051a004b840e8012e13fe004b811f8012e11f6004b81f98012e049e004b86228012e094e004b81de822ca007b0007001ec3824007b031d001ec30f4007b02e7001ec3c4c007b0319001ec002c007b0cc9001ec00b4007b0c5b001ec1d3c007b0e01001ec2f94007b0751001ec0004007b0753001ec0bfc007b0e03001ec296c007b0b57001ec23dc007b081d001ec0bdc007b0e07001ec10c4007b0769001ec1f14007b0435001ec1254007b0657001ec25bc007b060d001ec39bc007b043b001ec01ec007b003b001ec0164007b0077001ec165c007b0481001ec012c007b02e9001ec037c007b00d9001ec00f40107042b0041c118c01070b5506ff400f60862003d821a800f605ee003d82f5800f60bda003d82ee800f6068a003d801a800f6101e003d84b5817ca005b000b0016c0004005b0e090016c23cc005b00070016c0bfc005b0e030016c296c005b031d0016c3c4c005b03190016c381c005b042d0016c10a4005b002d001ec00f4010704270041c10ac01070e050041c10c4010707210041c035c010704350041c2c0c0107005f0041c12540107045d0041c2d7c0107045f0041c1e7c0107060d0041c10ec010700db0041c10e4010701a90041c064c01070e2f0041c363c010704450041c1f84010702e70041c020c010f04d70043c3604010f08990043c021c01230d870048c059c0123084f0048c024c0d85008787048021e0fc2008781738021e1c02008782188021e086a008783b48021e092a008783068021e0876008784c38021e0e2a008784df8021e0872008783908021e0f96008781728021e11ee008784798021e063a0087818d8021e05e2008783818021e010e0091828d8024604b2009181408024604a60091812b80246122e00918526802460c4e0091811c802460476009184848024611d600918668802460f86009183a2815fa010f000d0043c0d9c010f04310043c10d4010f06590043c1254010f07c50043c1da4010f0e010043c0c6c010f02f70043c09e4010f05390043c178c010f00530043c01e4010f00910043c043c010f00ef0043c2c74010f06c10043c155c010f0c130043c12e4010f07a10043c03dc010f07b50043c156c010f039500854020e0016008387898020e06320083818e8020e1c12008380038020e05fe008387018020e14b6008385818020e00020083847b8020e0c060083817d8020e0106008786c38021e07a6008780b38021e109e008785b58021e032e0087818681592010703c70041c09fc01070e090041c23cc0107031d0041c1064010702570041c245c01070a4d0041c189c010703fb0041c272c0107023b0041c25dc010704d10041c0ef409cd003d8016800f60016003d8172800f60002003d8003800f61c12003d847b800f611e6003d817f800f61c06003d852d800f61c02003d818e800f61e26003d818c800f60ea6003d83a6800f601b6003d8306800f61c72003d824a800f6086a003d838e800f60e46003d8393800f61aca003d8218800f60c56003d8702800f60856003d82f5800f600be003d82f6800f61002003d871d800f6068a003d8047800f6162e003d8181800f6007a008384368020e01020750801ec1d34007b0753001ec1d3c007b003d0041c0bec0107051b0041c1474010701dd026b4017e126e005f82cc8017e1562005f814f8017e052608e0801ec17ac007b0b5f001ec17b4007b0801001ec38ec007b0345001ec006c007b0051001ec01dc007b008f001ec16f4007b071b001ec2c5c007b0355001ec00f400bf0303002fc190c0aad) (ReplayFast.packedGroup 4 0x9c001c0027000d0009c382400270a790009c0ba4002702ff0009c380c00270a5b0009c002c00270b570009c0c5400270f130009c0c6400270c490009c308c00270bc70009c0b94002700010009c23dc00270e010009c0c7400270e070009c10b400270a510009c30f4002702e70009c004c005b04270016c1174005b045f0016c1e7c005b042b0016c118c005b0e050016c37fc005b04310016c1f14005b07e30016c10d4005b04950016c1834005b002d001ac1114006b0035001ec00f400bf0e7d002fc135c00bf0e1b002fc012c00bf0f43002fc046c0be5003d817f800f605a2003d873b83b3a006b042b001ac3814006b0431001ac10d4006b0e2f001ac3cfc1b11002d818b800b61c12002d817f800b614b6002d85be800b6173e0ab48009c0b9400270e090009c0bfc00270e030009c296c00270f130009c0c64002707530009c1d3c00270e750009c39f4002705f90009c0bdc00270e570009c3814002704310009c10d4002704950009c3b24002704450306400360002000d8789800361c06000d801e80036001a0013838e8004e1c660013824a8004e01b6060c8006c3804001b0e030006c3c4c001b00070006c0004001b002d0006c00f4001b006b0006c2a2c001b0e090006c23dc001b02ff0006c296c001b03190006c2074001b02f70006c0c74001b0be50006c002c001b08f30006c381c001b042d0006c2c0c001b))
def a17 : List (Nat × Nat) := [(6,0x7141fc0f10720350180020), (9,0xe283f41e20e406a0300108020), (37,0x7142000fd07203841bc0d0064830015e0ac04e8260120084)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3190009c381c0027042d0009c10a400270e4d0009c004c005b00cd0016c035c005b02d7044e4004e1c12001386248004e18460e488006c002c001b00010006c001c001b0e090006c23dc001b08f30006c0bfc001b0e030006c296c001b0e010006c0c74001b031b0006c3c4c001b03190006c003400270bc70009c312400270c230009c004c005b002d001ac1724006b04c1001ac1c74006b0721001ac270c006b0e13001ac3814006b0e23001ac1144006b042b001ac179c006b0427001ac1d3c006b00d1001ac3954006b005b001ac00d400770be5001dc207400770751001dc3b24007702f7001dc1704007709a7001dc13fc00770a03001dc140c007703d5001dc126c0077040302be400d61c0200358390800d61c4600358701800d60636003582e4800d6063a00358260800d613860035838e800d61c0a00358215800d6084e003583a7800d61caa00358063800d600b200358068800d612de003584ad800d6092a00358229800d61c16003581b7800d60cb200358704800d611e60035817f800d614b600358789800d60632003583a6800d6007e00358589800d610a2003582e9800d605ce00358226800d60316003580ca800d60b9a003582f4800d61d860035814f825f2005b000b0016c3c4c005b03190016c001c005b0e090016c0bfc005b0e030016c296c005b000d0016c3124005b0c230016c2f1c005b00010016c23dc005b031d0016c381c005b042d0016c2c0c005b0a510016c00b4006b003b001ac109c006b045d001ac117c006b042b001ac118c006b00ad001ac3814006b0dff001ac1f14006b0035001ec17e4007b003d002fc386c00bf0dd9002fc39bc00bf0077002fc023c1e81003d8213800f60856003d8702800f60862003d821a800f6092a003d8306800f61bfe003d8703800f6085a003d822e800f608be003d8056800f608c6003d8068800f61cf6003d876681112006b003b001ac109c006b042b001ac3814006b0431001ac10d4006b0495001ac1834006b0e09001ac3c4c006b0319001ac002c006b000d001ac3124006b0dff001ac00b4006b0e07001ac10b4006b031d001ac001c006b02ff001ac380c006b0a5b001ac2c0c006b045d001ac2944006b045f001ac02b4006b0bc7001ac118c006b079f001ac308c006b0001001ac23dc006b0e01001ac0b44006b0be5001ac3934006b0035001ec3b3c007b02e9001ec033c007b002b001ec3cf40889003b8016800ee1e26003b818c800ee0016003b8006800ee063a003b8704800ee14a2003b8003800ee05fe003b8701800ee14b6003b8581800ee1892003b8611800ee178e003b8000800ee11ee003b83a7800ee007a003b82fc800ee05ee003b801d8017e1c0a005f87408395a00770007001dc002c00770f13001dc0c6400770e09001dc0bfc00770e03001dc296c0077000d001dc312400770c23001dc0004007708f7001dc00f4007705f9001dc0bdc00770751001dc1d3c0077002d001dc0c7400770a51001dc2c0c00770013001dc2f1c00770e01001dc10c400770769001dc1f1400770435001dc25bc0077003b002fc39bc00bf02e7002fc240c00bf07e1002fc091401b9003b8015800ee0076005f802c8017e011e005f82cb8017e1c8a005f82408017e0bd6005f82f68017e1406005f85bb8017e0b820de8801ec00b4007b0f13001ec0c64007b000b001ec0034007b031d001ec3824007b0a51001ec001c007b02ff001ec380c007b0a5b001ec2c0c007b0c49001ec308c007b0001001ec23dc007b0e01001ec2f94007b0e4d001ec0774007b051b001ec0bec007b0035001ec0ba4007b0e53001ec00d4007b02e9001ec001c007b0f13001ec0c64007b0e09001ec23dc007b02ff001ec380c007b0a5b001ec3934007b01dd001ec146c007b031d001ec3804007b0be5001ec1d34007b000b001ec0034007b0c49001ec308c007b074f001ec00b4007b0a51001ec004c007b0001001ec23cc007b0431001ec1da4007b0435001ec1c24007b096f001ec033c007b00a5001ec0b9c007b05cd001ec095c007b097d020f400d6002600358005800d61e260035818c800d6000e00358704800d605fe00358701800d614b600358006800d6189200358611800d6178e0035849583972005b0f130016c0c64005b000b0016c0034005b031d0016c3824005b0a510016c001c005b02ff0016c380c005b0a5b0016c2c0c005b00130016c3124005b0c230016c2f1c005b00010016c23dc005b0e010016c381c005b042d0016c388c005b07530016c38bc005b0d850016c360c005b0d890016c35fc005b04af0016c3634005b04310016c1da4005b07c50016c1e7c005b09570016c0dcc005b034f0016c0344005b04350016c2214005b07090016c016c005b00950016c031c005b002d001ac17e4006b0d81001ac0bdc006b05c1001ac1a4c006b065b001ac01d4006b0a6503fe400b61c02002d8005800b61e26002d818c800b6000e002d8704800b605fe002d8701800b614b6002d8006800b61892002d8611800b60002002d86c4800b61c46002d83e2800b6178e002d8257800b61b1a002d8068800b60ed2002d8717800b60862002d821a800b6110a002d8063800b600ba002d81a7800b60026002d86c2800b6063a002d8528800b61afe002d81b9800b61c0e002d8216800b61606002d83a9800b60f3e002d86c1800b611ee002d85f2800b61c9a002d80ee800b61b1e002d828d800b6007e002d8428800b605f6002d838d800b612aa002d83d0800b6011a006e8009c002c00270f130009c0c64002700070009c3824002702ff0009c380c00270a5b0009c003400270c490009c308c00270bc70009c000400270e010009c0c740027031b0009c0c5400270b570009c29e4002702e90009c004c005b05c90016c1304005b071d0016c1c84005b03a10016c0e94005b09c30016c383c005b04950016c3814005b0e230016c3a3c005b060d0016c10ac005b0ed10016c109c005b05ed0016c2004005b04450016c1d3c005b0e910016c1c241cfd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f70006c0a2c0a35000b82218002e1a2e000b813a8002e0cda000b82bb8002e11e6000b847b8002e0f9a000b81308002e1242000b81318002e1a26000b85598002e09da000b814d8002e11c2000b811c8002e047a000b84718002e049e07c68000c001c000302ff0000c3c4c000303190000c380c00030e090000c296c000308f70000c00040017000b0006c0034002700130018c1c74006307210018c125400630e230018c18340063002d0018c312400630c230725400b61c12002d817f800b61c06002d852d800b60632002d816c800b60a3a002d8018800b6051a00da8009c0034002702d90009c002c002700010009c001c00270e090009c23dc002702ff0009c380c00270a5b0009c3c4c0027) (ReplayFast.packedGroup 2 0x4e0882001382138004e08c20013803f8004e087a001380698004e08860013821f8004e085a0013822e8004e0c9a001380538004e004a0013834e8004e1a1e001380d38004e0182068c8006c034c001b074d0006c1d3c001b07510006c229c001b03390006c00fc001b01470006c219c001b08950006c17bc001b))))
def a18 : List (Nat × Nat) := [(0,0x1c507883901a80c0), (5,0x38810007e83c41c80e106a033c122084), (6,0x34497402000fd07083781a009e04e02600fe04f01d80e006e020), (9,0xc6c5d10e202b815007f03b01b80bc038016808003e00e), (22,0x1dac38a0fe07883841bc0c00480204042011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5380298020e0aa6008380c18020e030a0b228029c110400a7043f0029c10f400a700b10029c05bc00a70ad30029c116400a7005d02e1400f6005e003d801f800f602e6003d80a3800f60d72003d839b800f6030a003d81af8154a001700210005c38140017042b0005c109c001700070005c09d4001700010005c19b400170b8d0005c11040017043d0005c3c4c001703190005c380c0017042f0005c15dc001708f30005c2a14001707cd0005c002c007b0921001ec0524007b074f001ec2034007b0e31001ec1834007b0495001ec10d4007b044f001ec1124007b003b001ec07cc007b01f1001ec1d44007b08a7001ec3894007b012d001ec1754007b005305c4400ee09c6003b84d581472004300010010c01ac004300070010c2e34004308d90010c22e4004304430010c11040043043f0010c10f400430f130010c0c6400430e070010c10b4004304290010c10c4004304350010c1254004306590010c18340043080d0010c2d140043043b0010c297400430d170010c0d94004301730010c002c004305f10010c00f4004302fd0010c23e4004300770010c008400770d77001dc1d3c00770e1b001dc376400770d7d001dc376c0077079d001dc017c00770211001dc2b7c00770b87001dc17cc007705ef001dc04b400770023001dc27ec00770035001dc33c4007701b3001dc12040077046503344008600020021822080086087a0021800380086171a0021821880086086a0021824a800860c1a0021821d8008601a60021878980086168a002180b98008606ca0021822180086101a0021868b8008614ba0021821f8008606320021870380086085a0021803d80086084e0021822f8008608c20021803f8008602da00218017800860062002180098008605ce0021856f80086170e002182f9800860bde0021801d80086022a0021802b8008600420083801a8020e025a008383c38020e0252008386ee8020e0bee0083809a821c200f700d3003dc0d9400f70431003dc10d400f7074d003dc1d4400f708a7003dc2b2400f70339003dc00fc00f707ad003dc219c00f701a5003dc225400f705f3003dc17bc00f70711003dc340c00f7030902b8401de000e0077847c801de000200778220801de087a007785c6801de086a0077824a801de0c1a0077821d801de01a600778221801de101a0077868b801de14ba0077845c801de087e007780f9801de177e007785d8801de0bde0077803b801ee1aee007b86be801ee1bb6007b86eb801ee00fe007b80b6801ee00460716803bc000400ef043d003bc001c00ef043f003bc2efc00ef0f13003bc125400ef060d003bc2d1400ef0b8d003bc10ec00ef0173003bc110c00ef080d003bc345c00ef0441003bc381c00ef042d003bc01dc00f70427003dc117c00f7045d003dc118400f7007f003dc029c006100778000801de087a00778003801de087e007785df801de05fa00778220801de171a0077824a801de0c1a0077821d801de01a600778789801de168a007780b9801de088600778406801de1a2e0077852e801de0cb2007784b7801de0e9a0077801f801de00ee007b86ba801ee1af6007b80b6801ee005e007b835c801ee0142007b80d2801ee0f5e007b805f8104a00ef0001003bc110400ef0007003bc2e3400ef060d003bc203400ef0a5d003bc1d3400ef003f003bc10f400ef043f003bc2efc00ef043b003bc034c00ef0f13003bc2d1400ef0173003bc0c6400ef0077003dc35c400f7007f003dc05b400f7002f003dc1ae400f70ae7003dc017400f700a1003dc341400f70545003dc01c4090100778306801de168a007785c6801de101a0077821d801de14ba007783a6801de004600778678801de087e007781e0801de03e600778168801de11f20077817e801de087a007781b2801de11b20077845c801de0882007781a2801de10ba0077824f801de00ea007782a9801de05ee0077825e801de05f60077847a801de15b600778258801de059a0464803ac236400eb08b9003ac110400eb043d003ac061400eb0479061f400f60002003d8035800f60886003d821f800f6000e003d801e801d603da007583e9820f200d704430035c23fc00d707730035c082c00d707c90491400f60002003d8221800f6000e003d85c6800f60862003d821a800f6092a003d8306800f6101a003d868b800f61c0e003d8216800f61e26003d818c800f6087a003d8220800f604ea003d821d800f614ba003d85a2800f606ca003d8005800f60be2003d84eb800f6001a003d822f800f6084e003d80b9800f60cb2003d846c800f61172003d821f800f60852003d8230800f6007a006b870d801ae1bb2006b86ed801ae0f3a006b802f801ae0422006b856f801ae170e006b82f9801ae0bde006b8096801ae0046006b801a801ae13f6006b8678801ae0902006b80d9801ae08ca0668802fc109c00bf0461002fc110400bf043d002fc034c00bf0365002fc236400bf08b9002fc10b400bf045d002fc193400bf0869002fc05e41a31003d8003800f60002003d85c6800f60862003d821a800f6092a003d8306800f60876003d8703800f6084e003d8230800f602da003d8220800f60886003d8406800f61a2e003d8216800f608be003d803f800f61e26003d818c800f604ea003d84eb800f6087a003d8069800f6168a003d80b9800f606ca003d852e800f6087e003d80a3800f6005e003d8009800f60422003d856f800f6170e003d82f9800f60bde003d808a800f60076003d802b800f60042003d801a800f605ee003d8096800f60a36003d86ee800f605f60870801dc11040077043d001dc381c0077042d001dc10a400770b01001dc1eb41c390035808a800d6087a003581b2800d60cb20035824a800d611b20035845c800d60882003581a5800d601ca00358010800d619e20035842e800d60f12003582a9800d6031200358236800d6064e05688018c00bc006301470018c05b4006304410018c10f4006300d30018c110c006308590018c2044006300c10018c069c0825) (ReplayFast.packedGroup 3 0xbcf0043c27ec010f05eb0043c2874010f02e70043c1bbc010f06050043c06cc010f09af04184020e03da008383e9820f200a703390029c00fc00a7002f0029c29ac00a706df0029c016c00a702fb0029c1af400a702f7028d400f61016003d8702800f60856003d8213800f604ea003d8336800f60596003d8220800f6087e003d821e800f60632003d8701800f6085e003d8219800f605a2003d8497800f603e6003d84eb800f6090e003d85df800f61c6a003d8684800f609c6003d828e800f6101a003d8718800f60bd6003d801f800f605ee003d813d800f605f6003d8306800f606ca003d821b800f6092a003d821a800f608ae003d8224800f6005e003d80b0800f6007a005386e68014e072e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b0043c1794010f000b0043c00f4010f07510043c0d8c010f080b0043c09d4010f066d0043c2364010f08b90043c1104010f03190043c380c010f042f0043c2974010f0d170043c3894010f06490043c17b4010f03390043c00fc010f00530043c115c010f0db10043c36b4010f0cb50043c05cc010f0a0f0043c2e54010f07110043c19ac010f) (ReplayFast.packedGroup 1 0x43c0084010f0e050043c10ac010f04270043c001c010f00010043c10fc010f04430043c020c010f074f0043c10f4010f0f130043c2e34010f))))
def a19 : List (Nat × Nat) := [(5,0xf107203781a80cf0600244108020), (16,0x32f83c41c80d40600244108020), (24,0x1c403f81d809e03001780a804001f), (26,0x1ac438810007e83c41c807f03c81d80b004f026812405a005), (29,0x2000ee07083781a80d0067828011c04e), (30,0xcbc1c407f03c41c20de06a0338180099048820405e020), (41,0x2000e106f034009e03e01e00ec06e02f010007c03a019), (47,0x18d8ba21c405702a010207f03c813c05a014), (53,0x3880f107202bc122084), (58,0x155038817903a017809e038014808003e01d), (59,0x1a241e20e406f83501800ae04c824409e020), (61,0xcbe5d007e83c41c20bb04f027013007f03c81d80bc04f01d80dc04001f), (65,0x3841bc0bb05b827c122084), (67,0xfd07883901bc0d40600244108020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4950066c1964019b0b8d0066c1834019b080d0066c10ec019b00c50066c1104019b003f0066c051c019b043d0066c0334019f0957044540316088200c5801f80316087a00c5830680316168a00c581b28031611b200c5845c80316088600c5868280316067e00c580628033e08ca00cf84c8833ba019b043d0066c10c4019b04350066c1254019b060d0066c2d14019b03650066c2e34019b043b0066c2034019b06590066c2364019b08b90066c110c019b04410066c0174019b007d0066c031c019b01850066c2644019b0cef0066c127c019b04690066c154c019b03410066c0bdc019b00cd0067c09c4019f05f30067c2f0c019f07870067c192c019f08d102fb40336086a00cd824a803360c1a00cd8185803361d0a00cd85a18033605f600cd8145803360bee00cd82f780336118e00cd807f8167a017f0007005fc0004017f0b8d005fc10d4017f0495005fc1834017f043b005fc051c017f0f13005fc2d14017f0173005fc2034017f0659005fc24bc017f089f005fc249c017f0443005fc1104017f043f005fc381c017f042d005fc10a4017f0e17005fc01cc017f06a5005fc3874017f00b5005fc3a84017f00a9005fc01fc006100b580558057a00e7016d0039c051c00e704350039c1cfc00e706550039c22e400e704430039c110400e7043d0039c0c2c00e7003f0039c1a1400e700950039c028400e700c70039c069400e708490039c104c00e703130039c02fc00e706a30039c151400e707af0039c17bc00e700710039c01cc016b096d005ac008c016b0ae7005ac1a0c016b08c5005ac05940ab100b18218802c6086a00b18497802c6124e00b18220802c61c0e00b18216802c61c0600b183a9802c60e9a00b183a7802c612de00b185cc802c6007e00b18015802c600ba00b1802c802c6012200b18046802c6014e00b18742802c604e200b18136802c60be600b182f7802c6162a00b18736802c6002200b18316802c615da00b1804282b9a014f02fb0053c0a2c014f0ba102f7402760882009d821e80276015a0f408046c381c011b04610046402460882009185cc8024600ba009185ba80246034a0091805080246028e009182218024602da0091850a8024608260091817380246017e009185c3802460bde0091808c8015a011b07530046c1104011b092f0046c1d3c011b09270046c1d34011b0b990046c0244011b008d004ec0b7c15dd0091802c8024600ba00918497802460e9e0091801580246088200918493802460e9a0091801f8024608620091821a8024612de009184b880246005e009187428024605e6009181388024604da00918362802460be6009186d4802460c5a0091804282b9a011b09270046c1d34011b092f0046c1d3c011b04410046c1d4c011b0b990046c0174011b0b750046c0284011b00950046c01f4011b00590046c10c4011b04350046c25bc011b04430046c10f4011b05eb0046c20ec011b00210046c0a8c011b002f0046c3a14011b0a290046c0bcc011b02710046c0b9c011b09d102f9400be05f6002f8145800be17420da88010c17ac004304410010c10f4004305ed0010c20041e81000b80038002e0002000b85c68002e0886000b82208002e087e000b821e8002e1e26000b818c8002e1c06000b80358002e0042000b87028002e0856000b82138002e0016002f817e800be11ee002f847c800be0e9e002f8017802361b62008d82f880236196a008d8329802361b5e008d852e802361a2e008d8712802360bda008d804380236177e008d856f802360ea2008d83d681122010f04410043c00fc010f05e50043c202c010f042b0043c10f4010f064f0043c17ac010f00a70043c32541a1d002f8010800be1c0a002f8215800be084e002f8003800be0016002f847c800be0e9e002f817e800be0002002f8035800be0bca002f8336800be171a002f8221800be0882002f821f800be087a002f8789800be0632002f8701800be085e002f80178021e01920087802d8021e01420087805b8021e018e00878043802360ea2008d804680246101a00918718802460c1a0091871c80246092a0091821a802460122009d816f8027615be009d8577802760892009d809680276143a009d80f8802761232009d85728113a0123043d0048c10ac012304270048c1d44012303630048c229c012305e50048c202c012308d90048c193c012305eb0048c02d40123003d0048c05dc01230b7f050e402360002008d821e802361c0a008d821580236084e008d8453802360ea2008d83a7802360bca008d8405802360cda008d845c802360886008d822080236087e008d8003802361e26008d818c802361c06008d82178023614ba008d868b802361c4a008d850e802360c92008d801e80236007e008d83d6802360dbe008d82f5802361196008d856f802361a2a008d8388836d2010f00010043c002c010f02fd0043c0084010f0e050043c10ac010f04270043c001c010f08f90043c1d3c010f006b0043c1794010f002f0043c0324010f00a10043c01f4010f005d0043c09d4010f066d0043c2e34010f04430043c10fc010f043d0043c3c4c010f03190043c380c010f09270043c07cc010f0bbf0043c01dc010f064f0043c17ac010f03610043c00f4010f0b8f0043c345c010f020f0043c38c4010f0c070043c2b74010f04490043c0b0c010f0a2b0043c0584010f055f0043c0b6c0b21003d82f2800f61016003d8215800f60882003d821e800f60c92003d8012817b2001700010005c01ac001700210005c3814001705e50005c202c0017042b0005c109c001700070005c09d400170b8d0005c22e4001704430005c11040017043f0005c10f400170f130005c0c6400170e030005c10bc001704330005c002c007b003d0043c1d44010f00830043c1d3c010f08a70043c021c011b080d0046c1834011b0e390046c1254011b04350046c115c011b00530046c1d34011b01f10046c2dfc011b052d0046c2074011b09070046c17b4011b044f0046c0bdc011b04490046c2b9415c5) (ReplayFast.packedGroup 3 0x70067c0004019f0b8d0067c24bc019f089f0067c10c4019f04350067c1254019f060d0067c2034019f043b0067c2d14019f01730067c02c4019f04270067c381c019f042d0067c10a4019f06570067c1d1c019f09270067c1104019f043d0067c051c019f00bf0067c230c019f04610067c0b8c019f08ff0067c1dcc019f08bb0067c1174019f079f0067c0334019f06a50067c3874019f04550067c02b4019f011d0067c329c019f0399072a40336171a00cd821880336086a00cd824a803360c1a00cd821d80336101a00cd832a80336088200cd80668033e111200cf80158033e173200cf80568033e003600cf802e8033e00b200cf829d8033e014e00cf817983a12019b04310066c10d4019b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b821e8026e0862009b821a8026e092a009b83068026e168a009b81b28026e101a009b818a8026e0876009b844f8026e0886009b87018026e085e009b82198026e1c0e009b82168026e1076009b80338026e16ce009b80558026e013600d1863c8034608be00d1839e803460be600d18151803461bf600d18138827f2019f0f130067c0c64019f) (ReplayFast.packedGroup 0 0x26e1c36))))
def a20 : List (Nat × Nat) := [(5,0x3c41c80d40600244108020), (16,0xbf05540e204b02500ac0540240022004), (23,0x4701fa0e106e830015c03b017007c03a011), (30,0x18d038812e05702b005200e), (57,0x34497e8ba21c407e83c41c207f03b013c07c02f010007c03a00e), (67,0xc685540e202b815005e016808003e01d), (70,0x32f974038810007e83c41c20de06002b813209003f813c05c020), (72,0x1a24aa81c407e83c41c207f03b013c07c02f010007c03a011), (77,0xcbe5d10e204001fc0f1070837818009e02780bc05202000f007402200e), (78,0x2aa071025812801680a4022004), (83,0x68908e03f41c20dd01d807c03a011), (88,0x32f974038810007e83c41c20de060026412007f03b013c07c020), (90,0xeac7032aa07101c807902f013c07c02f014808003e011), (95,0x34497441e20e406a030013209002780bc04001f), (98,0xeac7030e204001fa0f107201fc05a024010007c03a005), (102,0x65f2d407102000f107703901c20de06a02f813209003b013c05a029012008003e01d), (103,0x197c1e20e406f0350180099048013c04001f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9387038024e085a009382148024e1c5e009386c08024e11320093861f8024e0066009382348024e02f60894800dc002c00370007000dc000400370b8d000dc11040037043d000dc380c0037042f000dc10cc00370927000dc24bc003700a3000dc381400370e23000dc38940037042b000dc109c0037074f000dc00ac0037003f000dc02ac003705e5000dc286400370ca3000dc006c012700ad0049c321401270c730049c321c012708170049c024c0163099b0058c28e4142100ab8215802ae084e00ab83a7802ae005600ab8498802ae113e00ab8220802ae087a00ab8701802ae085e00ab8219802ae08f600ab831b802ae104200ab85c1802ae15de00ab81b0802ae00ce00ab8372802ae015200ab86de802ae087600ab840f802ae1c7200ab867c802ae0e1a00ab803e802ae014200ab835781d92015304410054c10f401530b990054c0284107500a380008028e000e00a385c68028e125e00a3844f8028e124e00a380058028e088600a382208028e087a00a3817f8028e061600a387038028e085a00a382188028e086a00a3824a8028e0cb200a3857a8028e0c1a00a384068028e168a00a3821d8028e062a00a381b28028e00a200a3817e8028e016200a383a78028e1b1200a3870d8028e1bb600a38051802a61aee00a98461802a611fe00a98499802a6117600a983cf802a608ba00a98056802a619fe00a98407802a60be600a98681802a61b4e00a9808c802a60dae00a987a1802a60006011e8051c3c4c0147060d0051c2d14014701730051c110c014704410051c0c6401470e070051c10b401470e170051c05b40147009f0051c25b40147007f0051c02a40147001b0051c2044014706d50051c069c014700c102094027e02da009f83068027e168a009f821e8027e1076009f85b38027e0156009f804f8028e034e00a380518034608be00d18209803460546018c8058c002c016300510058c0bf401630f130058c0004016304310058c10d4016304950058c183401630b450058c001c01630b8d0058c10ec016301730058c381c0163042d0058c10a4016306570058c1d1c0163092f0058c227c016309270058c11040163043d0058c0c64016300b10068c109c01a300bf0068c118401a308c30068c23fc01a309330068c22ec01a3079f0068c117401a300230068c1a9401a30e1d0068c115401a300ad0068c047401a30ca70068c0e641ca90023817e8008e171a002382188008e086a0023824a8008e0c1a0023821d8008e101a0023832a8008e0886002382208008e004600d1844480346005600d185cc80346003600d180568034600b200d182da8034617e600d182f9803461a0605ee8011c10d4004704950011c196400470b8d0011c18340047080d0011c10ec004700c50011c11040047003f0011c0bf40047043d0011c2d14004703650011c2364004708b90011c110c00470c3f0011c255c0047005d0011c01f4004700950011c02dc004700c70011c264400470cef0011c127c004704690011c0d04004704510011c033c004702e70011c2e1c004705ef0011c008c01a308710068c0bec01a301350068c17a401a306050068c0fbc01a30bef0068c130c01a3064b0068c0c1c0ab100cf82208033e087a00cf83338033e0aba00cf8036812020163000b0058c0144016302fd0058c3c4c016300010058c10c4016304350058c12540163060d0058c2d14016300070058c2e340163043b0058c05cc0163043d0058c0d94016304430058c2034016303cd0058c24bc0163089f0058c249c016305770058c22e4016304ab0058c110401630e070058c10b4016307530058c1d340163096f0058c00ac01630b990058c00fc016300910058c0174016300590058c01f4016300950058c031c016301110058c2dd4016300a70058c02c4019f08ff0067c1dcc019f09330067c0044019f0aed0067c006c019f009b0067c21c4019f0a110067c0b9c019f037b0067c2e1c019f04510067c17bc019f01190067c1c7c019f01350067c0664019f05e90067c1074019f03ef0067c0fc4019f02e10113400460ea6001180158004608620011821a8004612de00118493800460e9a001184978004608860011804e80046019e0011817380046002200d185c3803461cda05ee8067c1d4c019f09d50067c1b74019f0dc10067c340c0be500b18220802c6173200b1802e802c616ea00b180d2802c6022200b18063802c6012a00b1803e802c600b200b1801f802c6005600b1817e802c6092a00b18306802c6168a00b180b9802c6087a00b181b2802c6087e00b181e0802c6125e00b18493802c60aee00b1845c802c6088600b1818c802c61c0e00b18230802c6011e00b18577802c605c600b1800d802c610e200b18508802c606f600b18166802c608a200b1804d802c605ce00b185c3802c61b5200b18263802c6023200b18736802c60e3e00b1809a802c6058600b180cc802c60bd200b18409802c6083a00b181f6802c607e200b180ea802c605c207b6804dc006c01370059004dc017401370441004dc00fc01370857004dc192c01370aeb046e4023e05fa008f82558023e0886008f82208023e087e008f816f8023e0042008f81518023e094a008f82618023e1452008f81898023e0572008f81f78023e0fba008f810f8023e05ce008f82098023e131e008f81ef8023e137e008f810c8023e05ba06ae8028c3c4c00a300010028c10c400a304350028c125400a3060d0028c2d1400a300070028c2e3400a3043b0028c05cc00a3080d0028c24bc00a3089f0028c249c00a304410028c10f400a303190028c381c00a3042d0028c02c400a300cf0028c362400a30e1b0028c376c00a300d10028c026c00a30d770028c230c00a308bb0028c117400a300ad0028c1b5c00a30f430028c0144011f008f036d4026e1b12009b82188026e086a009b824a8026e0c1a009b821d8026e113e009b82208026e1c0e009b82168026e1c2e009b80b68026e013600d3843b825b201a303150068c0bcc01a301190068c37ec1d09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70049c000401270b8d0049c110c012704410049c10f401270f130049c381c0127042d0049c10c4012704350049c1254012706590049c18340127080d0049c2d140127043b0049c05cc012701470049c01ec012704270049c01cc012704610049c024c012b08bb022e401ce0f020073816b801ce1c0e00738216801ce1c2e00728049c109c012701470049c3c4c0127060d0049c2d14012701730049c10f4012703650049c22e4012704410049c0c640127030b0049c381c0127042d0049c230c012704610049c0d14012700c50049c024c012b0b99004ac02b4012b007d004ac02540147009b0051c2f6c15ed0093821e8024e06ca009382208024e007e0093816a8024e0f020093846c8024e1172) (ReplayFast.packedGroup 2 0xfe0002003f83c0800fe05ae003f845c800fe0882003f821e800fe05aa003f801f801760126005d8702801761c46005d8215801760056005d8213801761586005d83a880176114e005d802e8025600b6009581b180256138a009585d282bba012702d50049c0b5c0127))))
def a21 : List (Nat × Nat) := [(8,0x197cba01c409604a02200fd07883b81c20c0056026412004f014808003e004), (13,0x7883901a80c004c821009e020), (17,0x32f96a038810007883b81c80e106f835012007602780f805a029012008003e01d), (31,0x1e20e406a0300130090027808003e01d), (40,0xcbe0f107203781a80c004c824009e020), (57,0x1a24ba21c407e83c41c20c004801fc0ec04f017808003e01d), (71,0x1ac4bf05540e205f825812808003f41e20df06e035017009003f81e40ec04f01f00a4022004), (77,0x155038811f03b00e006002d010007c03a011), (79,0x3ab1c0cbf45d12aa07102000fd07883900fe07602f013c07c02f014808003a011), (84,0xe201fc09e02f014807c03a011), (85,0xc681c407f03c418009e04e026412004f017808003a011), (103,0x2aa071025812803400e006002d014809003a004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1000fc1e04003f02d7000fc001c003f0b8d000fc22e4003f0441000fc10f4003f0f13000fc380c003f042f000fc10cc003f0753000fc2654003f074d000fc1d44003f08a7000fc0d8c003f0067000fc007c00b30e05002cc10ac00b30ca3002cc2e0c00b30aef002cc17ac00b3007f002cc1c3c00b30ce9002cc184c00b300bb002cc33ec00b30a3d04b34007e1e26001f80038007e0002001f85c68007e0036001f80058007e0ea6001f801f8007e0e9a001f80338007e0886001f81e58007e087a001f816b8007e114e001f83a88007e132a001f83c08007e0882001f818c8007e1c0e001f82188007e086a001f824a8007e12de001f83068007e101a001f85a28007e0876001f80b98007e028e001f83058007e0ffe001f802d8007e0142001f805b8007e034a001f82f98007e12d2001f85bc8007e147a001f81388007e08a2001f800f8016605ca005980b68016600e2005982b88016608260059824080166150600598388801660bd20059818980166058a00598173801660d7a005980f1801660d460059868680166059a005982628172a003f0001000fc10f4003f005b000fc2de4003f0435000fc25a4003f01a5000fc0444003f0059000fc001c003f0b8d000fc1254003f060d000fc10ec003f0147000fc3c4c003f0b45000fc05cc003f080d000fc00ac003f0781000fc15dc003f0443000fc1104003f0319000fc381c003f0af1000fc0254003f08ff000fc340c003f05ef000fc0464003f001f0051c1b140147063f0051c0124014700850051c04040b3900958138802561ae20095814c802560126009586d480256023200958458802560e3e0095817380256061204dc8049c2e4c012706a30049c0c240127031302094019e087a006783a88019e06c60067816b8019e114e006784ca8019e0f02006787018019e085e006782198019e08f60067831b8019e00120067802e8019e0862006787028019e1a02006780498019e1bca0067821d8019e103e0067871c8019e19d60067867d8019e012a006780338028e107200a380ba8028e10ea00a3803e813e2012b0d01004ac1d44012b0009004ac10f4012b0363004ac1e04012b02d7004ac1104012b05e5004ac2864012b0345004ac307c012b0f41004ac329c012b0a0d06274024e1a02009380048024e087a009381b18024e0056009383c08024e087e0093818c8024e1c06009382178024e08660093823d8024e0c6e0093846b8024e0ca6009380a38024e0c16009383738024e0e720093802d8024e00b20093803e8024e059a009384648024e0d22009382fe8024e1432009380be8024e058e0093800f8024e088e0093855f836aa00bb0009002ec10f400bb0363002ec00ac00bb0781002ec110c00bb0435002ec125400bb096f002ec183400bb080d002ec2d1400bb043b002ec051c00bb060b002ec1b9c00bb0739002ec016400bb007d002ec02dc00bb017d002ec0d6c00bb0a3d002ec155c00bb006d002ec0b9c00bb0e6b002ec2e1c0bdd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2b843c800ae05ce0a288004c001c001300010004c2e340013001f0004c109c0013042b0004c3814001304310004c10d4001304950004c18340013043b0004c051c00130b450004c1e040013001b0004c10fc0013043d0004c3c4c00130e070004c10b4001304290004c230c001304610004c01240013002b0004c02b4001300030004c2c04001300330004c002400b306e7002cc182c00b3017d002cc016c00b3007d03484000e015a000380158000e092a000383068000e168a000382208000e087e0003821e8000e194e0003833e8000e187e0003872a8000e015e000380018016607320cdc8024c381c0093001f0024c109c009304610024c23fc009300010024c230c009303450024c3c4c0093042b0024c3814009304310024c10d4009304950024c183400930b450024c001c00930b8d0024c10ec009301730024c051c0093043d0024c0d940093080d0024c0bfc00930af50024c1964009307810024c006c0093000b0024c110c009304410024c0c6400930e2f0024c3604009300330024c00140093005b0024c02dc009300c70024c06140093084d0024c28f40093006d0024c120400930049002cc021400b306d1002cc2e5400b30cef002cc127c00b3071102a940016087a000580198001606ca0005846c80016117200058220800160cfa0005861f8001605920005842680016000a0059819d801660fb20059803c8016608ce005981738016602f20556800fc002c003f001b000fc00fc003f) (ReplayFast.packedGroup 2 0x4c10ec001301730004c051c0013043d0004c0d940013080d0004c19640013000b0004c006c0013003f0004c1e04001302d70004c110c001304410004c0c6400130e070004c10b4001302df0004c0024002702e50009c385c0027016d0009c004c0057045f0015c0a8c0057002b0019c20e400670e19005a400ae1b1e002b86c0800ae051a))))
def a22 : List (Nat × Nat) := [(1,0x35895503880f1057817809e02d014808003e011), (2,0x155038811e07702bc10808103c817809e029012008003e019), (4,0xed670335897443880fe07883901c20d4060021010207902780a404001f), (15,0x5d007883901a80c0042013c04001f), (46,0x1a24ba01c407f03e01e20e1040813c05202000f806402c011), (51,0x17403880fe07883841a80c004e826010204f014808003e011), (73,0x2fc0fd078838419a0a903f81d80bc03e), (74,0xd625540bf053822010007e83c41c20ce064830015c07f03b01780a804f01f00b805a028010004401c004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1969 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1969 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1969 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1969 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1969 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1969 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1969 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1969 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1969 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1969 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1969 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1969 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1969 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1969 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1969 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1969 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1969 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1969 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1969 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1969 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1969 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1969 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1969 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1969 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1969 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1969 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1969 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1969 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1969 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1969 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1969 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1969 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1969 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1969 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1969 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1969 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1969 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1969 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1969 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1969 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1969 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1969 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1969 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1969 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1969 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1969 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1969 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1969 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1969 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1969 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1969 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1969 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1969 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1969 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1969 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1969 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1969 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1969 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1969 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1969 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1969 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1969 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1969 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1969 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1969 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1969 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1969 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1969 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1969 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1969 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1969 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1969 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1969 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1969 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1969 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1969 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1969 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1969 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1969 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1969 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1969 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1969 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1969 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1969 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1969 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1969 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1969 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1969 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1969 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1969 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1969 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1969 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1969 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1969 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1969 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1969 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1969 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1969 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1969 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1969 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1969 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1969 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1969 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1969 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1969 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1969 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1969 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1969 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1969 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1969 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1969 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1969 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1969 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1969 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1969 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1969 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1969 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1969 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1969 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1969 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1969 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1969 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1969 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1969 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1969 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1969 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1969 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1969 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1969 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1969 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1969 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1969 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1969 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1969 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1969 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1969 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1969 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1969 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1969 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1969 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1969 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1969 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1969 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1969 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1969 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1969 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1969 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1969 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1969 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1969 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1969 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1969 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1969 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1969 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1969 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1969 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 30, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1969 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10014) : outRef i%2≠0 → outRef i/2<1969 ∧ newAt (outRef i/2)=i := by
  by_cases he0_78 : i<4992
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
    · by_cases he39_58 : i<3712
      · by_cases he39_48 : i<3072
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
              · by_cases he46_47 : i<3008
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
                · have h := routePg47 ⟨i-3008,by omega⟩
                  rw [show 3008+(i-3008)=i by omega] at h
                  exact h
        · by_cases he48_53 : i<3392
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
              · by_cases he56_57 : i<3648
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
      · by_cases he58_68 : i<4352
        · by_cases he58_63 : i<4032
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
        · by_cases he68_73 : i<4672
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
              · by_cases he76_77 : i<4928
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
  · by_cases he78_117 : i<7488
    · by_cases he78_97 : i<6208
      · by_cases he78_87 : i<5568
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
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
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
      · by_cases he97_107 : i<6848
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
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
        · by_cases he107_112 : i<7168
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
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
    · by_cases he117_137 : i<8768
      · by_cases he117_127 : i<8128
        · by_cases he117_122 : i<7808
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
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
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
        · by_cases he127_132 : i<8448
          · by_cases he127_129 : i<8256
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
      · by_cases he137_147 : i<9408
        · by_cases he137_142 : i<9088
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
        · by_cases he147_152 : i<9728
          · by_cases he147_149 : i<9536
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10014 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10014 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10014 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10014 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10014 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10014 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10014 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10014 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10014 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10014 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10014 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10014 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10014 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10014 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10014 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10014 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10014 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10014 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10014 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10014 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10014 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10014 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10014 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10014 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10014 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10014 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10014 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10014 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10014 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10014 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 49, newAt (1920+i.val)<10014 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1969) : newAt i<10014 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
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
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
