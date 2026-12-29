import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2ab0ac57c11ee77b4c886396c75c7bedee67b49ec23959ee57b04e163db8f740c84f700c78e5807686211931edb7b3debf1389ece7af83112af830e0c34abc0c2cab90c29ebd07348bc22c81c907201c713604e30eb43b604903ae0ea83a90b502cf0a6029e0a6811e068c1a1067819c else (if page < 2 then 0x7bdd0af42b10c57c7501f4074f3d3d3936a7c81f087badee07b59ec83370be72fe4be64e94bf82fdd47129a0a77299d36129c53601e547921e6535c4e69f071331ee94c193044c093750c99ed57b142a90795325078932032e8cc432dccc94274cb94249f057ba1edf7b51ec42a6cf5d else 0x6545a276b098436af984268057885e157845f8d8fc62818a75bc16ef609982460897f25fad7e85ba57675d914d753695a27cb5f2c7ca9f277c5df117c31efa7bbdee37b69ecc7ca5f267c59ee27b6553856952954a1929451f92985201f257c29eed7b6158947751ee47791ed47c5465)) else (if page < 4 then 0x66ade1566a98fa4f013be4ef58b162c1df677d5df4789585c616de2377c1def7811e0377ade057809e015ce1b586d7db556d9db56744dcb56abd29d4a7929c4a7d9f5462d1f847e51f647dda0d722d984708d98b720dc1a61698575fe179b6fc579a64e995b68e592465a1a5b64b9ae8 else (if page < 5 then 0x526548a520547651354294db132b4be114543250313e00f52398ce213684cf42fecacd29ec8c921887ae0ef832a0aac1e605a5ddc7a3ddde7a45e927a15d7575fdd7479fdd817a05d3474e1d397279e3f7159c547171e537951b756de1e467a11b396cb5e396cd1b376a75a9a6a9d9a9 else 0x60d583360a182560817625db16ec512d5843df952d3984acb51f0be24058bd82f71012298d1ac2964f2f2184858217085a4550e17056814321441257d89f553a18c5e30a0c0f3024ad815a055114ec53714c45231478509141dde94be55d4572d5c256995a4562d54254e553254a550a))) else (if page < 9 then (if page < 7 then 0x7d1c02363a975b6e20a9f6f89e143168c5b0d4cd564b859f24d6de607985e9d7ad9c7071c9e287ab1e096ff5ea27a6de987a5dea57a65e9668459e97971e5d796db217251b0e7579b177239d5d712da7a7119d0e6721bda6785bd6755d9e473edbce5c9dbcc5c259e05c1d9dc6765847 else (if page < 8 then 0x6235bb957b5e8209780271ea11ec5dcc08b7404aa153a9f5825e57ea6f7c01d16f587905f51b162155f876d1a703335f5629a8a976ed4d735dd1819780084053314334f1151851e54424e5d52b0139358565d5a1757125d74311a957215bc7d6df547d4df527d41f4f7d35f4c7d2df4a else 0x4b892e410a844c1231127107c4a709048040d71c905ef97b775e1c985ef58cc61b1b3d72a9b4072b1e51091590676e1db976ed90768496e76fb1c636275d537531ab976b5e8a76c9d9776542c409c1469632d7a863a03955ed97af5e9d7ab6e615d56411dae76c58c95d717c57839e2d)) else (if page < 10 then 0x25750b945450d9bb875c90972ab41e178c178a719ca69208519e481c2c822988a20650ab2064cf6471481b35e6521805397cd5e418ed60d9d6e3cedd7074218175d6565e796540e75e8d1e28888c4442481b0bf4834632823b4af12b14e284943594dfd0e1d20e483c3a007c81f5 else (if page < 11 then 0x68a853e14495566538e2646e40392f1c45d0da11f30b48f3466b830255a19167d64dd95458d7006691bc4a5ce5d3de943109e54ca58e90ef0a110284d1570b69bd5150605f5d70390a1081028602214e816e8dd81ff1f606a913d94f55b9929d5b9a6714ed03b3907c4d653c53f211a5 else 0x72b471120702464bc9b136bdc26e3530cd74835e0a271198e390088a542c16c5cf1bc26f05bb45f49bc44f343725141b8f798d884750808f4f09273321833a2a9c97d2e082962a802140db442e07a0f1304040130ba4743083920620b480d1cad717614984d073c9fd264578c474d55c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x6cc8d7b4299c0f0dc46040c20c9d0714d884a3193678e109817000424ee562d7a0d63074817e258b961b58c95d9799ddaf714c4176d6872c76486fc365837b0930d00201956a6f6d5b02031d3542104377a7d8341ecdb6c76dd26a4fb4c6025e8c742d547b436c4db22ff55de5f3163b else (if page < 14 then 0x70c41ec40b192d290169d5e1d14657c98125768adf6ed979561447a3230d455559cd9778b97e777a959c450d7d1654db125439a6513bc065114805103b91b235704304b789e10cfc3e23c7c33b20150a076a49a5181d0951d49bad66f9bbd61417965df85ee0bb49ca47991dc567d550 else 0x1a5599536156ac7ae169e77959306e4582f7689c20699dd9f694d3ba7301ca314fd8806bd5bbe795de0f58856185b5de436fcdc9b55e1e446ddde4d7999e727331b747959e947175798456df635bd99f328e5c13708977f6575d966505bbf34a5c925674f624b118132898e81674998a)) else (if page < 16 then 0x6745b766c10289784090600b0c982390d9a0704cbe69f1ca41061c4957fd3e80e7984f5a2d2f008556336198d761c503974dfdcdb6f84ceb2e8d68901d9c606b95dba39994596c7cbaa71e4ce0758841a2b31b9d750565b71a02475b91de75310f8f6a59745225c079582c08c169d4f5 else (if page < 17 then 0x1a0445b769868267582bc107165c11393bb28b196c48115b460e194634504675b4196e563c0bd7681d0d65bd2d25a81b93757d86a5aad6cf28a8a65043cb696da444066150b174599495be99b60435afa46b58606389260010c88c21817760858d9b362cd913674d8e45417da479da7f else 0x47508075a5462d49f1b6369745bb5f616577469aa17471716280465e330908d08f5be53449d1717b065b70f89dc32f19eb26415b369394ab4a107705de95c965c1a762715c335081aef6531f2e45946be1bf8d52673d71e48f068448f44576aed2660884d6e792c9ae2dc96637085c82))) else (if page < 21 then (if page < 19 then 0x144c3745c1569442258112b1d66a4b219db6c01b0811c090e72ddb03499d2501bbc234186c6c71df5d1168f1ae90f75af26b89b3b240db147131cbf6bb9a412fb806122d96035ae5c484fe9a255d011a06ebda790d9962c5d408243c516bb59b065850081e07451b5c2a8847768add9e else (if page < 20 then 0x47446bc02a84725b483c60efd6866a94cd2082009d59d967145ac8ea47a556216995617901dbd76f93c74d38dd352b1b86555154e3ef07f8552923346055586a8c999056015320989a629207481a34f44406c702493cd6335845411e3c78a1db5b681e9c655192d5df1b147751c01cbd else 0x694806626555d25af0783568d3c35be556d6ae95fc2658b652b8c3182ed8b8c0d3c5ae4bc4e903a94ecc3fb87b26bf91f55f2d53a60f9c7876f054007e06e82e00c7619655cd1118406344d29a0aa0bc8574c2ec593434559fc7ad652cb67064576f11a14e0573d4df26c17b02759b3f)) else (if page < 22 then 0x5d782cd6964d7e7018cd1035dcbb1c3cb5b2d980d52d649b52dd8a36741955d1c39e496d7471206c43fb68a1c8d364cd6a03b0c7c5bb56f776fdb5b44f961e661db0a6a2cd87618d641360cd863649a3b643076c1dada5e16ac3196d8561c58816a9598184e5a4d9cd630d6b45955c89 else (if page < 23 then 0x3440d9f2e556052e48bda44b55bd3680675325cb8f44cc9b118c14e217c5be95384f7f63948686db5575637560863817a059a1c145bed6565bf56fc6c8886f6581a7e1ec0bca653c45c26703f359f5a6072196a62e4191d59e192263158c4617da80341968465b566659216d62fb5934 else 0x1f66343cd9444b867b44c107e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b43a877b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b48520005423344c8f33f342dd3fc503234a4d1534515c657a5c55 else (if page < 2 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded)) else (if page < 4 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else (if page < 5 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded))) else (if page < 9 then (if page < 7 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else (if page < 8 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded)) else (if page < 10 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else (if page < 11 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else (if page < 14 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded)) else (if page < 16 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else (if page < 17 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b4b1d77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded))) else (if page < 21 then (if page < 19 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else (if page < 20 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded)) else (if page < 22 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else (if page < 23 then 0x77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded77b5ded else 0x77b5ded77b5ded77b5ded77b5ded)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x13a05d01e807c03c01d80c80357607b01d806e6e12f9b847e6e1199b01d807c03801b80c804c016b703b80dc04f880bc05a0119784b65e11f9784665e111fc06202f013cb423f2d088ed01880b404b880bc05a02bd603b01780afb01780ac017ac05e02d015de02d015802f380dc05e027dc05e027003e101080640230807c03a0118f84763e1198f8446f808403e00f8e84663a111b603b00d802ed80ec03e01bb601f00d802fb00f806c0176c07601d00df601d00d802fb00f8074037f00e806c01719088d701b805c00f5c06e01f00bd701b806402f5c032017003ee01900b801fe01900b801f1017804401f3c05e01f007e202d0088036680b403a00db403a00d002cd016804401b3403a011006da01d0088036d00e8034017d00880340170806402200992029008802648064022009920290048016480a401200792019004801e48044012007c8044012007,0xa6d0a0909da09c409ae09980934090508d808c208ac089608800853083d082707f907cc079e07710743071606e806bb068d0660064a0634061e05f005da05c405960568053a050d04df04b2048504590443041503e703b9038b035e0332030502d702aa027c024f022101f301c60199016d0140011200e400b60088005a002c0000) else (if page < 2 then (0xb884a7f81bc09e02fde06702780bff81c40de02fb6852fe81b409a02dda06b02680b7881a4092029f207103480a7c81c40d2049b0853ec212fb0847ec211db08466c2111fe05f027807fe817409a01dfa06102e80770817409a01dfa06102e8137e81740b601dc205d02d8076040f206102cf902c8124033e40c205900ce102c8124033e40b2057024e102c815c033840b2057024f102881240234409a049008e1028813c023840a204f024e1028813c09b4f097d380dc05e028013c09404600753423fb40ba04d022ed028813408bb409a04b022eb02d813c0973c09a04b005d2423349088d902481140139c09e047003e702b813c08f3c092047003d7027812408ffc07e02f00fff01f80dc03ff80dc05e01ffe03f01d807ff80fc07602ffc07602f00ffe03b01b80be7612f9d847e7611d9d8466761119d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a,0xa880a720a440a1609e809d209a409760948091a08ec08d608c008aa0894087e0868083a080c07de07b007820754072606f706c9069b066d063f061105e305b505870559052b04fd04e70483046d043f041103e303b503870371035b032d02ff02d102a302750247021901ec01be0190016301360120010a00f400de00c800640000) else (0x50827c13a091a104f82741337e0a104f826eec13a09b045dd827c13a09b9f04e826c1174209f04c825f5c16e097043eb827c12e087b704f825c10f4209104682273c13e091047d0827412208dcd056827411b5a09d04682173412208d042d6827411a08bcd04882341173a091046822f24152099044e482a4122089a904c8244113520910448216a4132089043d482441120878103e81e40c30207f03c8186040fe07d03cdfc2fb7f0bcdfc2e37f0b0dfc2777f09bdfc25f7f094dfc23f7f08edfc2337f088df42e37d0b0df42777d08edf42330207d03d81b6040fe07d03dff03d81ac077f40f605b01dfd03d81ac077f40f606b02dff03e81ec077fc0fa07b02dde42c379097de423f7908cc081fc0f2077ee06702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057,0x9a709780949091a08eb08bc088d085e082f080007d107a207730744071506e606b706880659062a05fb05cc059d056e053f051004e104b20483046d04570441042b041503ff03e903d303bd03a70391037b0365034f03390323030d02de02af02810253022501f701c9019b0185016f01590143011400e600b8008a005c002e0000))) else (if page < 4 then (0x1c20d10678247841a20cf064e8833c19a091ee06f034019e0ca063023bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04eed066831411bba0cd0628237b41ba0cd062f6834419a0c5dd068833418bd60db067832fac19a0cb045e7833419608bdb0678334197d20d10648317641a20c9062f483641920c7e9068832418fb20c906383179c1ae0cf063f3833c1920c7d7067832418fca0cd0628217fc17e0af04fff82fc16e09fbf05b82bc13ffe0bf05d827efc1760af04fff82fc1760b7bf05d82dc15ff40be05e02ec1640aa04d7d82ec13603bfb05d82ac077760ab04d80efec17a0bb01dfb02f81700b7059029812d7c0b805b82c814c09601b7b82dc12e037f705b829c06f6e0a704b80defc16e09701bfb82fc16e097f106082c415b620ad0548247041620ad054d882bc152091c105882bc15b620af05682a7ac1760ab045dd82b415608be9054829c1136e0a9053821f9c15e0a9053d782a414e087e10508264123c20a104e82478414209d04cd08274132091e1050827c123c20a104f82668413e099048f0828413e09d,0xcd10ca20c730c440bee0b980b420aec0abd0a8e0a5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b30684065505ff05d005a10572054304ed049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x37c0bfba05ddb02dec8167540aba2051c9024e3811efc07f62031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463401b1600b89004c3801e1400b0107c83841830107e83e41c30107f83841830107f83e41c30107f83f41c3fa0fb0768377fc1f60db05dff83ec1d60bbfd07d836c177fa0fb075836ffc1fa0fb05dff83f41f60dbff07b835c16ffe0f707382dffc1f20f705bfe83b419a0adfd07683ac19bf20e906482a7a41ce0c9054fc83a41ce0a98083841b20d18083841ba0d1ff06f833c13ffe0e106f827ffc1c20df067c041fa0e106efe83841ba09de106e833413bfa0e106e8337841ba0d504efe83741b609de106c8324133b20d50648267841b20d704cf08344192091,0x8d608c108ac08970882086d08580843082e0819080407ef07da07c507b0079b07860771075c07470732071d070806f306de06c906b4069f068a06750645061505e505b505850556052704f804c9049a046b043c040d03de03af03800351032202f302c4029402640235020601d701a701780149011a00eb00bc008d005e002f0000) else (0xcb047822eac11e08bab046822e6c11a08b8f046822e3c1120878b043c58217c81d40abf40f2075f606b015ef03681afb819c04fec0b601bf605d02dfd01e8077e80f405be80b403be80ec03be80ec05be4072019f203901bf203700cf2037014f500aca015f402b98057b01b80cf280b404b6809400bd00a8017a01900aca00d002f40396ec2357e402b815004801700a3f01c009e03e018003d900ae04f012005c01ee005402780c002800f5702a013c02e014007b8013c09c0300078039900ae048012005c010c805402400900280087c027812007800f00438013c09003000780215c09e04800b803c010f804e02400f001c00864027012004800e0043381300900270060021900980480120030010e283138a044808207fc0fffa07dfb03dfc81e7dc0efde06fed036f581afa40d3ca065,0x998097609540932091008ee08cc08b708a208810860083f081e07fd07dc07bb079a077907590739071906f806d706b7069706830670065d064a062a060905e905ca05ab058b0573055b051204c90480043703ee03a5035c031302ca0281023801ef01a6015d011400fe00e800d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0xb4c57faa80860420018009dc0bb05802bc14c08ee606b032018e086fe07e03c01c20de06e03401800a09d01e807c03c01d80a8035ea0e805802a414dc50668326020c104f01f80f006000f4041fe0c104f01e00c001ebc03e01d808003e01d00b00500196003081780b80580280082fc07f03d01d80dc05e01f6f02f814009f04d025b8a04d024fa83941abfa0f506afe83d41cbfa0f907af5832c157da0eb055f683ac197de0ed075fb839c18fde0e7053f783a41cfea0ed072fa83a41cbda0e9072f5839fac1cbce0e5f706b825f741aa095dd06c83576c1abae0d5fd05e8277f417a0adbd0568277f417a0bbbd05d8276f41760adc105e82efe41720a9b90548266e416e0a9c105c82dfd01780b80590290129ea0a5a504ade8297d417372095bb05b82cf941520a5a90528216b41520a5d504a82175413a0959d04a8217541320959d04c8256ac13608b,0xa600a480a0909c00984091408bd0881085e080707b0074106ea0693064a0627060505e305c1059f057d055b0539051704f504d304b1048f046d044b04360421040c03ea03c803a60391037c035a0338031602f402d202b0028e026c024a0228020601bd01a80193017e016901540132011000ee00cc00aa00880066004400220000) else (if page < 8 then (0xec05e02c015a0a40467602f01600ad05502933015809c04682281090007e83e81d80dc8c01d40b002000c8022aa071422008402800b40400110060020009e00cc06401840a2011bc02000f2074038819c06f700a004e826411e087aa802f00f803c009c4059ce817407a01f00ec05401ae806ed03501980c9c08d63698130018e406a033018a0a90488227b41ca0b805802a414d5500140060024600c204901c0064028011dc05e028013a09a046554042802800dfc0fa0790278134076037bc05802b41540a40466602b013808f0468213880c105ffe83541780b805902901337e04001fc0fa06e02f00ec03fbb0d5f7803e81e40e204900cfa03700f807803b01800bc05402600d73831c1700b00548293801a00c005802781380910470230041700b0054829011e087ea06d033019608ae606b03381900c78c81d00780380190090029c08dda0e00306da35783581a805602a6b0343833809dcb0e2e0e603370236c83680b5b60d5e0d402a6b03438330099d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce046dbd60689d5c687d1065fd0c65dcbc637c6c5fbc685f9bf45d3bf05d1,0xe340deb0da20d590d1c0cd20c450bfc0ba50b5c0b1d0b070ab00a710a590a3409de09950963090c08c30891083c07f307aa0787073106cd06b5066b05ef05a6052904e004a40468041103df03930361032f02fd02cb02990267022801f601b70192017c01660150013a011500f000d800c000a80090007800600048003000180000) else (0x17e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d2e03700f805e02a013003ae008003881b80d806801847807c02000f806802c00e9701b807c03001780a801d1802c00e004001900a00223005801c008003201600a4700b803c010007402800c8003f41e80eb05d82b78417009d04c8258111c20b804c82581280888003f41e80ec06e02ee000fd07a037019a0adb805002741320960447082f813e09a04b023b7017809d04d0250119800bf05d02d815c09efe06002fc1740b60577f030017e0ba05b027bc01de0ea073033815d0007083781b80d80684600b002000c8058011c00c005082701300908083f01f00f00700302020fe07c03c01c00c08083f81f80f80780303801800a104f0260121c00c00508278138098c40520250118088042fb03b81d00e7063029be81dc0ec0758328155d80dc068033419408c8003e41ec0f407402e3e41ec0f40740360171f40de06e036c19409aff07d03d81dc0de05f4001fe0fa07b03b81bd0007f83e81ec0ee05f4001fa0fa07a03b01790007e83e81e80dc05e5280d405a026012c0152803400c00520260045e010007903b01a00b1bc0be04f826812c08ed0058024411c08c0447702c015e0aa053023a5806c01800b405400cd805c026412c0940446802c01400910470223401400910470230111a00b00500244118088e106f03701b00d005064026012008904302130014209e04e02601210007f83d81dc0de05f4001fe0fa07b037817dbc0a004f826812c08ec6053025811c088043dc02c01520a60520223e01e00e90730390191f80f007683a81c80cc,0x12ed1296123f11e81191113a10e3108c10350fde0f870f300ee60e9d0e540e0a0dc00d770d2e0ce50c9c0c530c0a0bc10b770b2d0ae40a9a0a500a0609bd0974092b08e208990850080607bd0774072b06e10697064d060305b9056f052504dc0493044a040003b7036e032502dc0293024a020101b7016d012400db009200490000))) else (if page < 10 then (0x31a02b805dc08d5e118030816806e02000c8023811abc0b405602a70236183540b4056e046af06b81680a9f80f007503901780b005682a81490007e83d01c20db05ddf810007f03b017809e037017f1427407a01f00f007603700d4d816c07601f00e006e032003c001fa0e106f036019e0cdee06f034019e0ca04b821f2c15c0ac055de010007903a01c40920198e013407802000e8068029ec0e705f02dc1640a901b5e010007903b01d009203897812805401a00700300177f03b01780b0057023005a3207602f01600ae04600b46408c02600b00380100078e81e80bc05c02d812803511023009802c00e004001e3e07a03701b00d604a0154001f20f406c03241531802c007c032011003f402e01600a9052021ef008003c81cc0d00388e00b404001d00d00179c1700b005482901116e0b00548290132087ee05f02bc1540a90475d828013a094048822e000ff07e83d019a0bbbc01f40f206102480a7fc1fa0f906682eff81ee0e606b02dba81740ae055822b9816c0ae053821b5013809804a8213f01f00f50720353880cf027c001fe0fd07a03701770007903b01d00c205e02c0140070020b002000c205e0278124040019bc02000f207402b80e002f7004001c40d806802780c23006102b80dc04001900a4700b803c010007402800b8e01ec0b603c0100074029fe0cf05f027c1340960474600b003800c8058028008be02000fa07a03a01b00797c03e81e80e806c02e00f2d807c03801b40d40640264b80dc03e01800bc04c00eb002000c205e02e01600412c03600f006002d01500925806c01e00b40540240065e00f207603a01a00b0038bc02000f207403401600714c03601700a004d025003220050010004401c00c0044400a00300088038018008,0x14261401138e134f131012d11261121711b3114f10eb1094103e100f0fb80f610f0b0eb40e5d0e060daf0d580d010caa0c530c090bbf0b760b2c0ae20a990a500a0709be0974092a08ee08b20876083a07fe07c2079f075506d80674061d05c6056f051804c1046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 11 then (0x1920b704f827413374813c09000f0042e9026012001800873f07e03c00f8070fd06a82741340918003e81e80e206501e00e00600290137f03e81e80f205c02780f8078037e406a03200dc05e02700900280090007d03a016c07c03b01500763c05e01f00ec04001f00e803a000fa06102f014003a0190067402dc1600a905002641100378f00f804001f00b00340177804001f40f206701b80a7880f9048c7007602d010007403200bd620f00386e02f013a09a04a0247ab9ac758808fab1c0c0fa071036819b8807f03e80823204f02480bc04c016004001efc07f03d01b80ae04f01f00dfab1c0c2f80f003f81f40de03bc6c5d105702a006e027c680ae05600ec057b68d5e0e106c82640ac0548003f81e80e206701f00dc0600290046b10700183e41ce0c805802a41480980480212e008003e81c40ca05002480c2aa006402200a004f4037681f40da066016eb032e8714098048d806482e0132096042fc83241600a90520267b51abc0fa071036819aaa013402200d00373e376f602ec1600ad05502a6fc08003f81f40dc05e01d80bef014007c031016808003e01600880380115500920110050026aa013c02200f00276a35781a80cc0648c01600920380100064028011ed46af011f02357804fb51c0e000f907083781b80d004cf0235781fc0be054027f0235781840be054027ff83841b80d80680283811abc0f205a02c8067f41c20de06c0340141c20db05d828013a094bf00e807382e016e0b005680a2e982a00517ec15c02ecbe0c8024689067013afc02b00598d016c036,0x11f911bd117e113f110010c410470fd80f690f060ea20e3f0ddc0d850d2e0d0b0cb40c8f0c460c2e0c160bca0b9a0b360ad20a6c0a2009e10988090b08e60876081207d30787074806ff06b6066a062b061305ca056604dd049e045f042003bc03970372035a030302b7026b022201d6018d014400de00b90094006f004a00250000) else (0x1fc0f0077833815d7401380980108046000fa07902b80dc04001900a4600f2061010006402c008c680b605701fc07f0007e83d019a0ad04efa837019a0ad0500277e81c40dc06802800c005202600458010006102e016009e020e046af02f815009e01fbc02000fa079034015c071ac0cba1c50660322000c205e028013405a01d00cf283241600a9048cd816c07601f00ec0700370134d816c07601f00dc04c016d6065d0e2819758197438a005d6065d0e282174419a0c505e02c015a0a4cd06583141780b00568293441920c505c02c01520a4e805c02c015a0a90444001fa0ec07583701600ad0526b032e87140c2051027c700b802000e8068019ac0cba1c502af101fe0e1060828358197438a0d5bb05802b41540a40464001f20f4073831c17155009e02f0078013b81cc0de06b034019e0ca064013ba01c08d5e17e04001fc0dc06402f015007c03be046af0b002000c2058028011404001fbc05c01f00f004001f00e806801c00cb704001fc0d603c01d80dc06002f00d4740ec03701900c405e02000f8068033c08d5e5540e204bc0c202f00f8076aa014009e03b0180074032011004c001f40f407403600f807602a00d5e02c00f804001f00c805801c00896047006002d015008003a01a0065c01f00f006e01f00e806803200eaa811802c00dc0400190050022ec0fe07903880ec06e02f014f203501980c802c014009400990058028012804801400600247007801f00e805002200b9401c409203701780a40231002800b40400110070022f007903a01c40c204901c4700fa04d016808003a0148c016006e02000f8064029000710370124052026008fa02f01640a904c8217ac19a0b00568290117760b0056829013a08b8c015c09202000c801e3006102a80dc03e0198c016006e01f00e8066dc1520a004e826410f7803f81f40f204901bf3f07f03c00fc070,0x1575153914fa14971440140113b7136e12ff12a8125c120511c61163112710c3106c103a10080fd60f800f2a0ed40e8b0e270ddb0d910d5f0d220cf00ca70c5d0c1e0bae0b140a940a18099b091d08aa083707c7075806e70678061205af054d04eb0494043d03e6038f033802e1028b024201f901b00166011c00d20089003f0000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2000e106f03601a009ded61c407f03f0041c401f80bf341780b005682a81530006102f01700a002000e8068019e40bc04f02480f806e01f00c8046740ba01f00ec06402d00d002e5c06e02780f805e02a013007e300610248080032016003dd004f02400c2021ed617c07e03e00fe05c01deb032e871419e0b005002641230007e83ac1b60cdbf02000fe07902f013c06e02f8003e81d00d804d0100074028011ba009801b808802e00a00277037819e0ca063024410804e9f048823c109fe0fd07703b41ce0e106f03773c13e08f0424001fe0e406a033c17c0b7c905482281139e0910478213b817c0af05682a411c084cf057823c1091408604276b08003fc1f40f807703981bc0d6ff07d03e41dc0de05f4001f20f4070832415378092037017808003e01900a003bb81c20d0067832818c0af04fcb80dc03e01780a804c0118003f41f20eb06e02f2c007d03081780b00490100046e9027813809804800863806102d80ec04001d0064600f204901b808003e0190047d03c81840bc04f02680b40413c09203e01b808003e01a00c80538183c00e1920c505c02c015a0a905373f080838418207e03e460092037010007c0320148003fc1f40ee06f02dee008003c81c409e04901800be3c05e01b80bc04001f00c803b58197438a0e5e203e817c0bc047822ff81f20f50600047880bf04ff101fe0bfba009e04e02400c205c02c013c07c03beac6af07801fc0de064027d5507002780c001eba009800c5d004f007ae80270039fc0fc07c8300023740b4e022ba45a90115d22d3827804401ebb04f826c10c084f807803901900b805802a4148088e806402e01600ad0548260120084,0x132612dc129d127a123111c1115210ee108a10330ff40f9b0f350ef80e940e240dcb0d680d390cd60ca70c500c210bf20b9c0b6d0b4b0ad80a8f0a4509d60973091c08d2086e082207cb0767070506960671061b05cf0578052e04ca0466043403ea03ae038b036802e8028f0250022b020601e101a50180015b011c00e000700000) else (if page < 14 then (0x3880b005782a6e8027013005001c005802200e00600234383f01e00cc03801b405bc404e82641237403880610108067fc1a80cf05b828013e084e805802a412e087ff077833c063bc0cf05f02dc13e09a0450213941920b805802b415208ad006782c014009d04882181097401a80cf05f028010801e00e7b839c1700b005482938a0f605f02dc14c09f043e582f01600ad052022f2e87141e00510278046e8027813003700bf0232e87140b4056ed46af07801c32f030013c0980480087f01e00ef0768390199d20e705f02dc1300950480226000f907a039c1c00cf064031c18bdac2000ee07203781a80be03f01e38a0cd04f8244063d00b005482981119a09f04e8247f41a00cd06502b413b97438a0f003801a80cdfa0e106f034019209f04cda82aa8240024010e8011e03901780a803e01b808003e01d00700131a02e815806e01f00ec064030017806801d5500bc05c01f00f003e01d00c8038018004e046af2aa04780c205401b80bc04001f0026b032e87140fe07d03c81b809e03b01bf02357858010007b03b81840bc0500106e02f00dc06002f013007c03a01900774035785f80fe07d03701900c205401f4d82300b603b016007c037010007c0337407a03700f807603001780b401c00cc205e02680f807601f00e804401df40f407903881b80d803c01800a6f017007c03b010007c03a00e0064001e40ec07402c008003201600a7f03e81e40dc05e02e00ec05f0007f83f41dc0e406f035017df40b603e01d80a804001d00cd540e205f40b001f00c80478a13a03e81ac076037017dc00f20710360184052011ef07382e01600ab05482937019a0ad04e8268129fa0eb05802bc15a0a4cd05d82c015a0a4045f101ec0b8054827c10f9e0c905782a412c0878e01f409a01d00c80463803b00e806402200b8e01840b603b00e8066f007f03e81e40b0037bc01f40f206102b80df9f83f81f007e03c73f07c03c00f0070,0x162615f61576151d14ed14ae1458141c13ed138a133412d1126b122211cb1182113610f710b81086103a0ff10f8e0f1d0eaa0e6d0e310e020db90d6d0d170cd80c3e0bb10b240a970a170997091b089b081d07a0073106c2065305e30581051d04bb0462040b03b4035e031502cc0283023901f001a6015c011200c8007e003f0000) else (0x11c030816c07602d00e8047880c10568246e9027813809003080879019e0bb05802bc13e084e203fc1fa0f9d406782f81760a004f8213880ff07c8307880c004f82641230007e83841a80cf0648314141f20e406f034019e0cd05802b415208e045ff83f41f20e406a033c17dc407603901600ad054f101c209f04cff83e41c80e106a033c17dc40708274133dc0e406f035019e0c9048821009d0007f83e41a80cf05d82bff41da0e6056dd00e2027403c010e106b02ec14009d0467101c209f04ef3039019a0bb05802b4149fe0e106f8353fc1f00ef0748390191dc0e405f02c015e0a90470213b81c80be05782a414e08e0427203781a00cf065031815e084e106f835019fd40e405b82a414fda0e606682b7ab81cbfc1be0d4067ff837c1a809fff077839019ffa0e106e835be41c20da06cf7839019e0afdf06a033c13fb40d606a7503981c9f20ea07482a7880f605f02e01600a9052021f88033ed073fcd0648290132091042f101ce0be05c02c01520a404b71023e08003c81a00c202000cf101f20b005682ac153c407c83b01600ad054f101ec0be054825810fc20cd05e02c015209d048fe83e81e80ec07082f38419e0b00568264123fa0e607202ec1600ad0524001f40e806c03081780b805801e0083f41f40f406e03341780aded61c406081f80f1c409d01740b603e01571007bc407e83241600ad054822b811abc2c008003f81840a004d0100066fd17441820b101600a3e41ca0bc05c02c815a094e202b4152091,0x114d10f610c6107a10240ff40f9e0f6e0f310ecd0e430ded0da30d730d1d0ced0c7d0c260bf70bb80b6f0b3f0ae90aba0a710a0e09ab0948091908dd08ae089608670838080907da07ab077c074d072b070906da06760660064805ff059b053704ed04a30459040303ba0371031b029e0248020901bf01a9015200d2008600300000))) else (if page < 16 then (0xe506a82f01700b205682538810007f839019e09fe203fc1f20b005682a413b5500dc05e02280f806002f010007c01c00d004fc03dc1e00e90720322e8071018201e00c55409b03a01b00d0067832416c08403b00f806e0090027100c202100fdd00e20244038018ba01c40708240043c403b016007002f0100064028007e203e01e00e005702000f0060018007e000f907a03241520998003f41f40f407302b6c015c09e03e01c008003e01900a003a000f907a039c16e0a9d0058027413209104702138817e03f81e40dc061027cb01dc0e406482f81760b705782a411c03c01800b4019d80bc05d82c015a0a4045ea033c18e09f04e826c1098d016c09e03f80fef01600ae03e010007c03200e0046c032016e0a805002641280900427e838417809d04d0244119dac3880e10608274041c08dda5d00e200840232c03600ec06002f0168033fc19c0c104c0138099c406082c3441920c505802a414dc08d5e0e002f815003f6003081780b0050026808003ba80cf05f028013e09a04255409701b80ce03e01800bc05a00e00268833418a0b005682ab58197438a0cf05f028013e09dba01c407c83841818d03880ac04880ac051c08d5e07d03081740ad0007e83e81aa0bc04ee870b003e019808003081780a002000ec001fa0f407803901b80cc05e02b3811b0c1c005f027807e000ff07e83b81bc0be05dde02e00ec05e02000f807402800eba009e04e016c037fa0f907083781a00a08003e41e80d706382e3901a80d10678314122084cb05d02b015774016c09c04c00f807003701900980400160047203841a80d10678314109c40bc83075887102020f006081831b17441820b101700b3880ff07083041338a09d048823410ddac1fc0f805b02000dc05e01f00e006e03200b740376955025c06e03200f80760300178038009bc0d405f028013e0990470212aa013c03e00f0026b12e91554120010bf20fe05701c40de064,0x161c15c6157c1525148b14421403134f131f12e012a1123011b21168111e10a2105810020fab0ef90ea30e4d0e0e0d9f0d2f0cd90c8d0c410bea0ba10b7e0b350ae90a850a2f09af0966090008c10875082907df075f06ee06a2064b05dc059d0554050a04b4048503eb03950372032602da029d026101c7012d00ca008b004c0000) else (if page < 17 then (0x1c08d6065d0e285801c0080027808003a011e046af08f015009e03e01d808003e01d0076b032e87142000ff07e833c17dc08d6065d0e2858010006102f014004001d008fe83601aa0cd0648252aa02ec14009d04882100320150055d00e2047813c09101f00800300160077101fe0ee06a034019e0cd0488212e8047813c09801f00dc04001a0077f83e81dc0e606a034019e0c805f023810c04ee046ed32e87142c00e0040013c040019e2038419e09f048de01000790388154092038ed61c407283840fc07cfd06a82ec13a091045fe838419e0c905b82641238d023c0ae04f027013004f01f00ec06e020e0465d2aa07142c20e006a01b80a805002780f805e02000f803bfc1c80cf05d82c015e084e406a033c18a0af0548280123dac1c20de06802800f8078e806ed31a04b815c06e032013c07c03b0180048009fe0fd07203841a80cf05f7141be0d405f02f01760b805bf2035019e0c505802a4140091cba1c50bf03f81f80f007202000e006e02780fbfc1a80cf05d828013e084ff07083541a00c50504001fe0e406a033c17c0bbd6065d0e2833c1980b00548244119c80cf05b82c015e09f0427f839019e0b705802bc10997438a16007802000e00610278080033c08d5e06102d016408a019e806ed2aa04b80dc06402780f807603001780135784781c005402780f807602f010007c03b0007f83901a80cf05d827f2e974038a11e04e017807c02000f806401d8a0bb05b82b4152091cba1c507801bc09e02f8003fc1c80d406782ec16ffe0fd070833c132091c40548274122085e106482a414009904a55409d02e813e09d04d821007c03b01900b4009ac0cba1c507f03f01f00f007083781800a004ec001fc0fa07902c013c07c03b01be802a41400910470233880e106a028013e08ee0617c07e02000f206c033019007803bba01c406002440440170050013b5871026c0fe07c00f804c016ba01c4070815402b6e0a004c8250122087dc06801f00c005e0290130038011c5056824404397818009c04c018404374013c09c0308086e80278138098010dd004f02600c20219d02e80da06b01f00f0076032e706c034019e0c90548222e8046013c09c04c016006fc4072835415a099,0x195118c4183717d1173716ee167b15fb158a15171480140013c3136c132012d7128111f4112610d0106d10140f6d0f170eb30e500db60d600d170cc00c4d0bf70ba10b210ac80a2e09a1094a08bd0874082807d10788074c0703066905cf055f051604cc044c03e60380034102f802890259020d01ce018f015000ec0096003d0000) else (0x7d03c81840bc05c02b814006f550388057016807c03a01900a7c83241760b005682a413a084a401e40ce04f02480640237c04001f40f206b02680ee000ff07703901a80b704ff101fa0b005682a413e0998c01e409202000c8050023d40e807202dc1600a904472033c17c0af05482441090007f83b81bc0d405d82de000fd070837819e0cd04cc001fe0ee07203781760b7e203e01600ad054826410b6003e818409e04900f8066e8155038809800f80740233605b01e40ae03b01b807f880f006002b00f0031017c6006e02000f8064028008e2835c17c0b805b82c814ddac3880ff07e82b4062020ff07583901ae0cf05d82de3805c02680ec03a019008c780fe04f01d807c03a0118003e41ec0c906282c0153c403f816c05402000f8067880e004001c40c002f00fec032415209d04c825a3004901b807c03a019ed61c4070833c0fc07ce203e41b20c104e82678a0d106782440e0060be01f40f206102d80efc01800ac01880bc0236e0b00548290122087fc078038018008103fe783341600a90500247941920b005682a41331c030813405a01d00cf141ec0bb05b82bc153c407c83300c2051f9070830013e09dfd07c8384132091e2c6b032e87178a0e406f03501a00cf05f02ec16e0af04e8210074036cba57e0e284780c204f01f00ec06e02000f8046c008003c81840aa04d0100047811ac0cba1c50b002000f20610278083880f407282f0152094fc07c03901780b805902b413a09a042c041fe0f007703901c00de06002f81780bb05b82c01520a404200eb581974aa81c508e03841920b605802b815a0a904c81f404001d008fe83e41c80cf05d82dc15e08401d702358197438a0fe070020009e03e01b808003e01d0077f83ac1c20db0678334135d00e046af0bf02000fe06e032015009e03e01df0232e871423811803c80f0076038010007403201100476b0e203840f0020ed61c407f83f41c20cfd621c40bc03fc10006001e008003a019e046b032e87142c00fe070020009e02000f8077fc19e0b704f8268132084d6065d07e83e41c80b005682a758197438a0cf05f02c015e0ad,0x183317d1176b170816b1165a160315ac155514ff14a9145213fb13a4134d12f6129d124611ef1198114110e81092103b0fe40f8d0f360edf0e960e4c0e000db60d6c0d220cd90c900c470bfe0bb50b6b0b210ae40aa80a6c0a3a098808ee088a080a07c00743066a058f051f046b0415037b02c70288023c01bc012200cc00660000)))) else (if page < 21 then (if page < 19 then (0x5d00e2030013e01800870235787102f011c04001e40c202000f8074019c407a02f0152094042fc83b819e0af05682a413a084cbe17006402000fa07103080c005fac0cba1c5070833c1780b005782b415208abe02000fa07402d80f0037c5072035017c09f04e8264109d00e046af0bf035010007f03c81900a804f01f7101fe0f907a036415a0a904c8257941aa0bc05c02c814809de203fc1fa0e505682a413bc08cba5540e285fc0dc05e028013c07c02000f803afc07141fa0cf05780b0050018e283f41f20f4072033c1760b7057eb032e87141fe0fd07083781a00b005682a413bcfcd5e17e07f03c0100070032015009e03e01dff836c17c0bb0590274075ac0cba5540e2844009e030016808002355022005002781140600200088023811ac0cba5540e282000c205002780c0040019008f0235787102c011e04001840a004f010007c0237004001e40e206c02480c0023fe0f807b03c01dc0e407003781800be05d82df5819741c20ad0548274133ac0cba1c507e83841bc0d005802b415209f04eeb032e955038a11002780c0040019008803a000fd070835019e0c504f8277fc19e0c505d828013e09de203fc1fa0e104edd00e2027403c018e203f419a0ad04ef101fe0fc07803901c00d406783001530007f83901a80cf05d82bf58197438a0e106782f813e09dd6065d0e2838419e0b70578274133c08d606870e283fc1fa0f907203500c205d02a0077811abcaa811e02a013c07c02000f806401c004e0465d2aa071429c06e028013c03e01b00bea033c18e0b6050027c13a09804702138a0f9072033c17c0bb05b82bc14c084d6065d08003f41f20e106f033c16e0a98003901c20d4067831413a099042013f880ff07e03901600ad05482781380998003fc1f20e806c02d813c099044021bfc1f20ee07203781760b705480dbfc1f20e106482d81600ae0548292000fd07c83901a80cd05b82a41330006102f014009a03c00e8064019c407f83901c20d0067832411c084d6065d0e2838419e0c804e826410d0007d03081780a002000e8068029d58e0612803c81c40de03701780a79019e0cb05d02c015e0ac054821358197438a0e1067827c13a0990424001f40e806c02680ec03e01d008c001f20e1067831413e099027cd80f205701f00dc06402f003ff839c1c80d4067831c1760b78003fc1f20ee072035015e09f9d02e807803b01b80bc05a01ae046af0e204780c205400f803b5819741b40d4066027c13a0998003fc1c80de06a033c18e0be,0x1c9f1c531bb91b6f1b0c1a991a0c19b5195118b7184617f0179916f2168c161b158114e714911411139e12f7125d11f911621109106f0fe20f7e0f280eeb0eac0e6f0df10d9a0d340cc10c1a0b800af30a7609f8097808fa087c07fe078e071e06ad063d05cc055904e9047604060393032302bf025b01f80194013000ca00640000) else (if page < 20 then (0xc680ae04f00fc06fac0cba5540e285841c006101f00c004001f008f02357955023c06102a013c07c037010007c022004e8070232e955038a08003f81f40c805e02a014007c02000f803b8a0fe07c03901bc0d4068033417c0b805b82c815e084d6065d0e281f40f203001000740320110076b032e87140b004c01c00c004001900a004401dc508003f41c80e106a034016e0af04c8212000fd07083781b80d004ce5e06002e816c03f00fc4009e04d010007402200e004702357955022207d02f015009e03e010007c03a0110027703901c20d4068033c18a0bb04e8264109c80e106e835018a0a90500274132084ff06a02ec1700b7050027413203a01b5d00e283fc15e09f00e00637683e01e00c003b81c00d406401bf4107803000e197818009000855507803000e1c506765e31a83032e03038a04ef006c83001320780380123c0180070011f803801800700304001820be05e02e0141f80f006001f00e1f00f006001e00e1e00c005601c0059e00c0038004fc018007303878030017407001d78030016c07001b7f03c018007e0384001fa0e106f03641a0099e046af0e201e40c201f00e80672f155038817906002440e8038016808003e0058e00ec05a02000f807400b55038807903081780ae02f016808003e01d00a71010006102d816007c02a0100074033c409b01e40ae03e0130067ab1c0caa81c40be83900f202f0148047579550388178072038010007d03c818006002f014809803a011d621c4094839010007d03c81840537c04001f40f406102680b7581974ba01c50b003f413e08003f81e40c20500278080023fa0db05f02ec16409d01d6b00e285801f80f806002000fe0610280083811ac038a16007e03e018008003081780a0020e203f81fa0f80780300138091040018406202f0100043880fd07c830015c031008f101fc0fc0600184062011e203f81fa0c004f027010007f03c818406202f008fe83581a80cf06682ec13fe00c806001840a2011e046af2aa05840c203e01d807c03a011e046af0b00380100061028012404001f00e8047880fd075827c10c084e046af0b00380100079030813404001f008f102f00fd078030013a08003f81e40e00610178047811abc2c008003c81840bc04d0100047f41dc0eb06783341760af,0x1a1019d11937189017c21710168315e9155e150714bb145713a31319129c121f11c61153112110ef10bd10a71082106a10540ffe0fcf0f930f490f0d0ed10e950e660e370dfb0dbf0d830d2c0cc60c2c0bd50b3b0abd0a6609e6091808a5084e078d073706aa0610055e050704b0040b03b5036c02ec02520208017b00d600560000) else (0x1c507f83f41c20d404e82672f155023c10007f83901a80cf060017809e03e010007c03a00e00265e08003fc1c80de06a033c1800af027807c03a019d621c40780207b819e0be05782b4152084d621c407202000fa079038813c060011d625d00e2027813809804001f40f3c407f83901bc0d7068033c19804edc05e028013a091042eb10e205c410007d03c81c7fc1fa0de06d833c19a09acb06282b013808d04265e06002e816c04f00f8074033abcaa811e08e03800a804f01f00ec05a02000f8076e807141c80d4058024403c01c9d02e807c03b01900b403a00be283901a80d006002b012208401880a004201dcbc1c507f83901c20d406002c015e0a9048807c03bc5088030015c050018008002200cba05540960470230098036015c06002d00e80480239781fa0f907083781a00c004f01fc07f8d01c80cf05f024410802e01465e0e283901c20c004882100fe03f0147141c20c00580274122028ba05540880278130090042014009e04501800b6020f90708300023c507f83f41c20d40500277601700b705802a414009904880dfa016e0b00548290111ac438817e0be03c010007f03e81bbfc19e0be05d827c12c08b8003f41e00e407083541980bc0567883032f071018009d03f81e40c202000f8043c813c092037010007c0320110060023e813c09a03b01800bc05a020008eb1357955038808003e81e40c202f00f8076e807102000ff077035003d1c03e813407601f00e8047f81f80e0060024010374038811e070827813005e01f007003400efa04f02680c005a02a010004401d8d015c09e04e02600b004f01f00ec06e0208003f41aa0bb04e824407774813009002480a4013c403f81d80dc05b02780f805401ded60fe07e03e01033c09a03b0178074032011005f083781760b704f8244109fc0bc05c02d813c078037010007c03a0110067142000e4070835013e09904276b07f03f0180081008eb032e87142000e106f02641231c030813407602d010007c03b55016e0b0054824410802d012801b880fe054827c12208e043dd00e2047812205e017808003e00eed60fe07e02040c3fc0fc07c0380180081ed60fe07c02040c3ac0cba1c509d82000fa07901e008003a019d601c507003401800b004f0260122088e046b032e87141c007d03c80740330007f83d81dc0de06002d815c09e,0x1ab11a5a197f18d818a6185017d0175d16ec16a3164a15f415ab1545149e143813d4133c12951224117d10fd109710170fc00f260ee90e920e220dd90d660d100c9f0c8a0c0a0b8e0b1f0a920a3909e20999090c089d081007b9076d06fc06bd065b0605056f050b04bf045903f50382032b02b80279023001f1016400e400710000))) else (if page < 22 then (0x33c1920bf05b82a413e08e044021f701b009e04d01800bc05a02100f8030017c507c038419e0c9060028013e099e10648300138091027008700151c506002c015e07f01f807fa01c08d5e55406a02000fe079032015009e03e010007c0320048003fc1c80d406782dc15f7401fe0e4070835019e0c505d8264108021008f02357955038811c07001e40d606102780e005a026010007c03be40c204f02680ec05a02000f8077811abcaa813703c813c07c037010007c032004e2030012207d038018403c01de201f40f20610100074033c407f03f01f00c003800e004802100f80778812f04001e40d00580100066000fe07c833c1920c706282db8a0ff072030015e09f04081c38a0fe072030013e0810380084023c408003fc1c80e1067f141fa0f906a02ec16e09fe284001fc0e4070830013e021008f6b31a07101fc0f801f00b004001900a004400fc08cba5540e284440dc05e02800f804001f008803b8a0e406002bc15a09f04e82678a0ff07582f81760b7056f141dc0e406002b413c09003800878a16007f83901c00c004001c0041d00e0465d2aa07141c006e03201780a003b01800bc04001f0027141c20d006002440e003b01800bc04001fd5064829012208c042f0835416e0990488217588303fc1fa0f907703901a80af04ffc83c01bc0cf064831415c0ad054827411c084018fc83b81c80de067833418a0bc05802b415208e0427e83e41c80bb05682a4123fe0fd07c83901a80cf06282a413bfe0fd07c83901a80cf0600266e80270120061010f141fe0fd07d03781920b005682a413a09a0470233b01980bc05802b414809c0480212e80260120061010e5e0600270120061010dd00e282b413c061010f803301920c505b02c015c0ad0548274133c507703901bc0c905b82c015c0ad054827813a090d621c404001f40f207103080c005e011eac7030b80390100079038813406002f008f101fe0f907202b815a09f04ce5e0e283901c20c005802b413e0109d02e80f403e01d80bc03a00bff07c83901c20d406782dc13fdc0e406f034019e0c906282dc1600ad0548238109dc0e706f034019e0c905e02c015a0a90470213fc1c80cf05802bc15a09f0427e03e01c80d405d82dc15a0a904e02601095e0ad0548274117c80e106f034019e0cd06282c015e0ad0548274109e80bb05b82b4152094fd07203501a00c505b82c015a0a9048823b8a0ff07c83901c20d40500213e41c80e106a033c18a0b005682a41220848003fc1f20ee07083781ba0cf06683141600ad,0x1cd21c621bd91b681b121afd1aa619d8198118e7181917aa171016ac165515ca15661502149e142d13e3138c131b128111da1176111f10ae103d0f6f0ee40e9b0e520e3a0dd70d330c8f0c390bc90b660b270a820a1209d30987093b08b1080c078c06ff069b062805c4056104bd042603c3033902fd025902100186012200980000) else (if page < 23 then (0x7f83f41c20c004f8270060020e283fc1fa0e1060027c138021e2847818009e04880dc04001de283fc1c80e006a03401760b7054827013208e0427f83f41c20c004f00c004001dff070830013e07d03c80c003bfe0d0060028013e07d03c80c38a100070830013c09904001fc0fbc5080038418009e010c781fe0d006002ec13c09903e80fc06002000e80478a0ff07e03401800bb05b827013008e04001e404001fc0057027806e030016808003bc406000c3880c004001e40c2050027808003a019e203f0180079030813c032011e205841f80f80600187880fc06002b413e08003c8074032011e204001fe0fd06b82f81700a6e2047c1f80f806001878817c06002b413a08003e81e4057c407f83dc1a809f04771018009104001f40c201f00c805b880ff07e838418009fc0038c001fa0f907a03901a80cf064831415209f04e823b7815a0a904f827413208e0424001fa0f907a03b81c00de067833418a09d0477383241600a9043fe833c15209f04e8264109c4072032415a0ab054f101c20cf0548274122085ff072033c16e0af0548244109c407282a413a091042f101aa0a904e824410bc407f83901c00d4067830013b0006102f01600a003e010007c034016ff06002b413a091e283781800b005782b4133fc0f9072030015e0ad008f141fe0e006002c015e09001700b003bc507c83841800ba05802bc138091e284702000f807083001600af05602600bc03e01d808003e01d0077141fa0d006002c015a09100f807403355038a11006000c004001d008803bfc1f20e406a033c17609f04c82138a0ff07c83801800b704f82678a0fd070830015e0ade283501760b705682a413e084e041c509784001fa0f9070030013006102f014005a02000ef141c20c004f8270130091f906f033c1920a9050027c132084e2838418009f04e0264123c507c83781800ad048823b8a0fd07703781800ad048823b8419a0a904f824411c08ce283001760b705782678a0e006002e815e09e04e024407c0300107141fe0d406803341760b70548264109c80d4067831415a0a905002475019e0cd054828013e09d04c8213901a80cf06683141520a004e82441090007e83e41e80e407003781b60d0067833418a0af0427141f20e006683001580a004f8264122080037014003bc20d50548280132091,0x1a831a2019bc195818b3185017ed178a171916cf162a1578151514f21474141013c6134812e4129a122911df116e1124110f106a10070f6f0f330edd0e930e3c0dd90d8f0d450ce10c640c280bd10b7b0afd0a8c09b3093508c2085207ee07a40740067f062805b80561050a04a604500406037b02fd029a022a01ad00fb00490000) else (0x1d00e0465d31a155038a0fe07e03c01c80cf05702000fe07d03801b80c805e02a013c07c030010007c01c004ff07c838418009e04e00c0041c5060027813808003c00870013808003c80c2200c0018008003a0119703fc18009f04c8244061c20c004f827013007f01f80e006002f,0x371021401b1015a011e00d4007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1479 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8038 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x1000000000000000400000000000000000000000000000000000000002000000000100000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000050010010000080000000400000000001a0014010401080004001000180004010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8039 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8039 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8039 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8039 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8039 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8039 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8039 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8039 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8039 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8039 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8039 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8039 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8039 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8039 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8039 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8039 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8039 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8039 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8039 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8039 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8039 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8039 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8039 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 7, refAt (1472+i.val)<8039 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1479) : refAt i<8039 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8039, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1479) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8039, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1479
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6590002c171c000b07350002c188c000b0af70002c0994000b03910002c0e34000b09d50002c0e14000b03810002c0f24000b05310002c2c5c000b05030002c0b74000b04b90002c184c000b083f0002c0afc000b05e70002c0394000b00e30002c0504000b012d0002c14ec000b03ab0002c00140b17057902c5c162c0b7b026f02dec23b40b7b0a5502dec17dc0b7b009302dec2b5c1379058b84e98162e157e058b82ef8162e147e058b85a88162e137e058b83a18162e0716058b81c78162e13a2058b830b8162e0b96058b82e38162e13ae058b83188162e13ba058b82de8162e08fa058b84de8162e093a058b827b82642097309d7025cc2afc097309d3025cc171c09730735025cc176c09730659025cc2c5c097309d1025cc2d4409730a3f025cc272c097305cf025cc2bdc09730183025cc2c6c09730b0302f44127e16a2049f851f8127e1396049f85b38127e13ae049f855f8127e13a6049f82ed8127e0cb2049f82e38127e0e6a049f82ef8127e0bba049f83118127e13a2049f84ee8127e13b2049f81c88127e071a049f84ea8127e070a049f81c08127e0716049f81c78127e0792049f82988127e0e7a049f85648127e01ca049f80718127e01c2049f80748127e025a049f85c28127e13b6049f858b8127e1706049f82818127e0c26049f816e8127e1166049f829d8127e0756049f80028127e0af2049f83b58127e157a049f825c8127e04de049f827f8127e137a049f8418820ea000b00cb0002c0afc000b09d10002c274c000b0abf0002c172c000b038b0002c0e3c000b0a3f0002c2d44000b06310002c145c000b05cf0002c1774000b09d90002c036c000b09190002c127c000b03dd0002c00140b17058b04b9c0fdc12e70973036e4242616ce0909851f8242616a2090984e9824260716090981c78242607920909829882426170e090983408242601d60909858c8242613ae0909855f824260b8e0909839a824260722090981c68242613aa090981c282426070209098307824260bba090984e88242613b20909857b824261156090983d08242613b6090980c2824260a4e0909859482426149a090983098242600620909803482426057e090980e3824260c3e09098306824260c8e0909849682426074a090982f4824261376090980058242609d6090981698242604f2046e80e3c274c038f0abf00e3c2d9c038f05df00e3c1774038f05c700e3c188c038f09d700e3c2744038f0a3f00e3c2d44038f09c100e3c2774038f039100e3c0e34038f09d500e3c0e2c038f038f00e3c0f24038f073d00e3c1d94038f01c70484c2424163b026f058ec26f4163b04ff058ec20c410a90b1984eb82c66157e0b1984e982c660b8e0b19839a82c6607220b1981c682c6613aa0b1981c282c6607020b19830782c660bb60b19831182c6613a20b19814c82c6616a20b19857b82c66147e0b19812f82c660f420b1984e582c660b9e0b19855882c66101e0b19840882c6610b20b19858d82c6609fe0b1982f482c6610620b0283d0c275c0f430abf03d0c274c0f4305c703d0c1cd40f4305db03d0c188c0f43029903d0c0e440f43038d03d0c1e5c0f430a8503d0c1e841633060d058cc276c11570b19058e403ae147e00eb85a8803ae13a600eb81c5803ae071e00eb81e4803ae0a6200eb85c3803ae0d0200eb855f803ae072200eb81c6803ae13aa00eb81c2803ae070200eb8307803ae16ce00eb82ef803ae0bb600eb8311803ae13ae00eb84e8803ae137e00eb83a1803ae0c6200eb857b803ae04ca00eb8308803ae171200eb8455803ae139600eb82e7803ae171a00eb82c0803ae110e00eb830b803ae01ce00eb8070803ae01d60b8f85c282e3e13b60b8f849982e3e04de0b8f804d82952126709d30499c0e2c1267038f0499c2afc126705cb0499c28fc12670b510499c18c4126709d10499c17b4126709d90499c1774126707850499c11e412670933023d42e36157e0b8d81c882e36071a0b8d84ea82e36070a0b8d81c082e360c220b8d84e982e3616ce0b8d82e582e360bb60b8d82e382e360c460b8d84eb82e3613a20b8d85a882e3615ee0b8d851f82e3607160b8d81c782e360e820b8d839e82e3615920b8d807382e3601c20b8d85c282e3613b60b8d85bd82e360a020b8d85a082e36124a0b8d827f82e36137a08398048820e211570b670455c2e1c11570b890455c274c1157038b0455c0e3c11570abf0455c172c11570a3f0455c2d44115706310455c2744115703910455c0e34115709d50455c0e14115703810455c1844115705ed0455c2764115705dd0455c1e14115703c90455c14c4115706810455c183c115705c70455c0eb4115705df0455c176c115706230455c275c115709bf0455c1d0c115709dd0455c2bdc115702650455c1d2411570b8b0455c1604115706170455c295c115709db0455c194c11570b170455c294c115708ab05c6c140c171b061305c6c0b74171b02bf05c6c20d4171b004d05c6c04dc171b084d05c6c2244171b047d05c6c0d6c171b024305c6c26f4171b049d05c6c13cc075d0a5784e98295e157e0a5785b38295e0bbe0a57851f8295e16a20a5784df8295e0e860a5781c58295e071e0a5784e88295e07920a5782988295e0b020a57830b8295e0b8e0a5784eb8295e0e920a5782ed8295e0c460a57814c8295e0f2e0a5782e58295e0c620a5781c88295e071a0a5784ea8295e070a0a5781c08295e0c220a5782f68295e13b20a5782ee8295e0f0a0a5783708295e16520a5783068295e14ae0ad08455c274c11570abf0455c2d9c115705df0455c28fc11570b510455c26fc115707430455c0e2c1157038f0455c2744115703c90455c14c4115705810455c185c115705c70455c275c115707490455c176c115706230455c0a64115707970455c172c115706310455c17b4115709d90455c1774115707850455c1a04115706db0455c277411570af70455c0994115703910455c0e34115709d50455c063c115708ab05c6c2164171b0a5305c6c2e3410ad) (ReplayFast.packedGroup 3 0x9bb0075c2da401d706b50075c191401d709c30075c015401d703a50075c069401d7032b0075c2a4c07610005855f800160722000581c68001613aa000581c2800160702000583078001613a6000585b3800160b96000582ee8001613a20005851f8001616a2000583188001613b2000581c580016071e000581e4800160a62000585c3800160d020005807580016163200058484800161396000582e7800160a2e0005824f800160b0200058002812e613b604b98293812e6165204b98070821e2000b09d30002c2afc000b05df0002c28fc000b0b510002c26fc000b07430002c0e2c000b038f0002c2744000b06170002c172c000b06310002c272c000b05170002c173c000b09d70002c176c000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38b0075c0e3c01d705cb0075c28fc01d70b510075c18c401d709d10075c0e4401d7038d0075c275401d703850075c0e0401d706110075c17b401d709d90075c177401d707850075c183c01d708a90075c277401d702bb0075c2bdc01d706530075c285c01d706130075c0afc01d70a7b0075c13fc01d708310075c2b1401d709bd0075c239c01d7) (ReplayFast.packedGroup 1 0x1d70b670075c275c01d70abf0075c274c01d706230075c1cf401d700050075c0a5401d70b6f0075c171c01d707490075c176c01d702990075c1e5c01d7))))
def a0 : List (Nat × Nat) := [(2,0x600270100030), (117,0x3fc1c20c004f0270122030), (227,0x9704001fe0f9070830013e030), (976,0x7141f20e1060028013e09c), (1052,0xd5e11e070015009e03b017808003e01d), (1109,0x38a0e1060027c138091), (1177,0x1c50a7047818006e02800f804001f), (1323,0xfe07c838418009e018008003a011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39101a8c0e3406a309d501a8c0e1406a3038101a8c184406a309d301a8c2d9c06a305db01a8c188c06a309d701a8c2d4406a30af701a8c099406a30a3f01a8c0e2c06a3038f01a8c0f2406a3053101a8c0d4409730581025cc12e40b17026f02c5c026c14a904b984e9812e6071604b981c7812e6147e04b985a8812e60db604b98002812e601d604b984e5812e606a204b98504812e6141a04b981ad812e6157e04b985b3812e60bbe04b984df812e60e8604b984e8812e6079204b98298812e60b0204b9830b812e613ae04b982ed812e60ca604b981c8812e6071a04b984ea812e6070a04b981c0812e6101a04b98308812e6052a04b982e3812e60c4604b9814c812e615ee04b9825c8162e09fe058b842c8162e0342058b839b8162e161e058b82218162e06f6058b83f38162e0326058b82f48162e13020730825cc2d9c09730abf025cc2744097309d3025cc2d4409730a3f025cc272c097305cf025cc127c0973038b025cc0e3c097305cb025cc18c4097305ed025cc2764097305dd025cc1e14097305df025cc188c097309dd025cc2bdc09730ac7025cc0164097309bd025cc2adc1385049f80368127e0172093281a8c2d9c06a309d701a8c2afc06a309d301a8c176c06a3065301a8c0e4406a3038d01a8c275406a3038501a8c0e0406a30b5101a8c28fc06a300eb01a8c272c06a3080d01a8c0e2c06a3038f01a8c172c06a3063101a8c274406a3061101a8c17b406a309d901a8c177406a3078501a8c001406a3029501a8c183c06a305c701a8c188c06a306db01a8c0f2406a3053101a8c0a4c06a3074101a8c1cf406a301c101a8c1a0406a306d101a8c2c5c06a3026f01a8c140c06a30a7d01a8c01b406a30351024fc13fc093f0831002c40d46157e035184e980d4616ce035182e380d460716035181c780d46147e035185a880d460db6035184eb80d460e820351831180d460e7a0351814980d46000a0351814a80d460722035181c680d4613aa035181c280d4607020351830780d460c220351807580d4613960351840680d4603820351836880d4604de035181e480d460a620351834080d460ebe0b0e80e0c275c03830abf00e0c274c0383062300e0c1cf4038305c700e0c1d04038305db00e0c194c0383029900e0c1e74038309d100e0c173c0383038b00e0c0e3c038305cb00e0c28fc03830b5100e0c18c4038305ed00e0c2764038305dd00e0c1e140383029500e0c0eb4038306db00e0c0e440383038d00e0c0f240383053100e0c0a34038300d100e0c05340383057900e0c21ec0383026f00e0c29f4038300e700e0c1efc0383036900e0c0eac038300d300e0c0ebc038304f700e0c08bc038301e100e0c192c0383043100e0c0d4403f100eb84e9803ae071600eb81c7803ae157e00eb85b3803ae0b9600eb851f803ae16a200eb8318803ae13a200eb81c8803ae071a00eb84ea803ae070a00eb81c0803ae0c2200eb82f6803ae13b200eb82ee803ae0f0a00eb8002803ae052a00eb8307803ae115200eb82ef803ae0bb600eb82e3803ae0c4600eb84eb803ae137e00eb83a1803ae13ba00eb815d803ae15ee00eb8132803ae079200eb8298803ae0e9200eb85b7803ae01d601c1834080706171601c182c08070614ae01c1830b8070613b601c183298070614a601c1858b80706142e01c18281807060c2601c1841a8070600da01c1803c8070600b201c1827f8070614aa01c180d0807060e6e01c18597807060382049f81bd8127e1376049f81318127e0326049f836f8127e0762049f80848178200b309d3002cc2afc00b30b67002cc177400b30a3f002cc2d4400b309d9002cc11c400b307bb002cc01640d8d00eb85b3803ae000a00eb814a803ae16de00eb855f803ae13a600eb82e3803ae13ae00eb83a4803ae0bb600eb8311803ae053200eb83cb803ae071600eb81c7803ae0b9600eb851f803ae16a200eb8318803ae13a200eb81c8803ae071a00eb84ea803ae070a00eb81c0803ae0c2200eb82f6803ae13b200eb82ee803ae0f0a00eb8307803ae0bbe00eb84df803ae0e8600eb836d803ae15ee00eb81e4803ae0a6200eb8146803ae01d6049f82c08127e1446049f830b8127e093e04b984ed812e60dc204b98594812e6009204b98031812e615a204b98468812e604de04b9804d812e60faa04b984de812e609fe04b98191812e6062604b9839b812e60c9e04b9853b812e613ee04b98281812e60bd204b9816e812e6002a07da824fc274c093f0abf024fc2d9c093f05df024fc28fc093f0b51024fc26fc093f0743024fc0e2c093f038f024fc2744093f0617024fc0014093f010d024fc0a34093f05c7024fc275c093f0749024fc172c093f0631024fc17b4093f09d9024fc1774093f0785024fc0a54093f0391024fc0e34093f09d5024fc0e14093f0381024fc183c093f05db024fc188c093f0af7024fc0994093f0a53024fc285c093f0613024fc0afc093f0835024fc0134093f004b024fc01b4093f0079024fc04dc093f0367024fc127c097304ff025cc2954097301a1025cc2c8c09730b2d025cc140c097309bd025cc0b74097301c1025cc1274097309bb025cc144c0d61049f85b38127e13ae049f855f8127e13a6049f82ed8127e0c46049f82e38127e0532049f83cb8127e147e049f85a88127e13b2049f82ee8127e13a2049f83c28127e15ee049f81c88127e071a049f84ea8127e158a049f82488127e08e2049f84de8127e05d6049f83638127e00aa049f83dd8127e0a02049f84198270a01d70b670075c001401d702950075c2dbc01d709d70075c2afc01d709d30075c176c01d706230075c171c01d702990075c1e5c01d7038b0075c0e3c01d705cb0075c28fc01d70b510075c18c401d709d10075c0e4401d7038d0075c275401d703850075c0e0401d706110075c17b401d709d90075c177401d707850075c183c01d70b770075c271c01d700eb024fc276c093f0b29024fc27d4093f0049024fc27a4093f0613024fc09bc093f0b6d024fc195c13d9) (ReplayFast.packedGroup 4 0x3810057c0014015f02950057c03ac015f03510057c272c015f0ab10057c2164015f04ff0057c1704015f08310057c176c015f06590057c1cd4015f080f0057c1e1c015f026f0057c2044015f05030057c0164015f00b90057c0234015f006f0057c183c015f02dd0057c1e74015f08210057c29a4015f024f0057c172c015f038b0057c0e3c015f06310057c145c015f05cf0057c177c015f02970057c1cf4015f08370057c23d4015f01f90057c26f4015f09bb0057c09c4015f06af0057c0b1c015f07c90057c241c015f00b70057c2984015f01250057c201c015f02e50057c02bc01ef0429007bc03dc09250351855f80d4613a6035182ed80d460b8e0351831180d460722035181c680d4613aa035181c280d4607020351845580d461436035182fe8276a01d700050075c0a5401d70abf0075c0e4401d7038d0075c275401d703850075c0e0401d7060f0075c274c01d70b670075c177c01d705cb0075c177401d705c70075c188c01d709d70075c274401d70a3f0075c2d4401d709bf0075c1d0c01d706310075c0e2c01d7038f0075c1b6c01d709d90075c0f2401d705310075c184401d707850075c17b401d700eb01a8c272c06a305cf01a8c203406a3035102c5c276c0b170b2902c5c01240b1704b902c5c16040b170a0902c5c28c40b17061702c5c23440b17061f02c5c2b440b1709bd02c5c026c0b1707d502c5c258c09fd04b9853e812e604de04b9832b812e6108e09ec81a8c2afc06a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa3f0057c2d44015f09d90057c274c015f0abf0057c1774015f03910057c0e34015f09d50057c171c015f02990057c188c015f09d70057c097c015f0af70057c0e14015f) (ReplayFast.packedGroup 0 0x15f0b670057c2744015f))))
def a1 : List (Nat × Nat) := [(44,0x9703000dc03e01800bc05a00e), (87,0xff0600270060021), (117,0x600278138030), (224,0x38a0ff0600244102079030808003e01d), (424,0x7142000e1060027c138021), (591,0xe284bc18006e02800f804001f), (604,0x32f155023c10007f83901a80cf060017809e02000f807401c004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5810092c185c024b05cb0092c18c4024b05170092c03ac024b02950092c2774024b00590092c1e24024b012500e3c270c038f09bd00e3c0d9c038f046900e3c0a2c038f072f021c403de13a600f781c5803de071e00f7851f803de16a200f7836d803de000a00f78059803de139600f78040803de141200f78506803de06b600f7855f803de16ce00f782ef803de137e00f783a1803de13a200f781e4803de0a6200f782c0803de0c2e00f782e5803de0c6200f7828b803de0b9e00f78057803de13ae00f782ed803de01d600f7832c803de0b8e00f7839a803de052a00f781c8803de071a00f784ea803de070a00f781c0803de0c1e00f782ee803de0c4600f7814c803de13b200f7857b803de0f3a00f7858b803de0a0600f78074803de04d600f782e0803de00b200f7858f803de02aa00f780c1803de0f0e00f7858d803de082e00f782f4803de03e200f780f7803de124200f782318115a01d309d70074c2afc01d309d30074c171c01d307350074c176c01d306590074c2c5c01d306230074c0a6401d3079d0074c0d6c01d30af70074c0c9c01d302650074c0e4401d3038d0074c275401d304ff0074c295401d301a10074c071401d301c90074c245401d3074b0074c2b7c01d306d30074c1e7c01d305e90074c1cc401d30667039940206015e008185b38020613ae0081855f8020613a6008182ed8020601d60081832c802060b8e0081839a80206000a0081814a802060722008181c68020613aa008181c280206070200818307802060bbe008182ee802060c46008184e880206147e008185a8802060c62008184ee8020613b2008181c580206071e008181e4802060a620081856e802060e7a0081841b8020611ea0081827f80206137a008184dd802061062008182e08020605b60081816380206011e0081841d8020600d20081803d80206011a008185c28020613b600818074802060d020081858b802060a06008182a5802060d7e0081853080206010200f78172803de07ba00f78147803de0dba00f78029803de005e00f78218803de051605e08074c2afc01d303910074c0e3401d309d50074c0e1401d303810074c183c01d300af0074c274c01d30b670074c177c01d309d10074c03ac01d300050074c2d4401d306230074c2b7401d304ff0074c0e2c01d3038f0074c0f2401d30a3f0074c277401d308310074c275c01d302950074c171c01d308370074c26f401d309d90074c177401d3073d0074c23d401d309bb0074c023c01d3083b0074c01a401d30b850074c276c01d300e9007bc0b1c01ef05c1007bc172c01ef0631007bc02cc01ef09cb007bc145c01ef05cf007bc176c01ef0659007bc1cd401ef03ad007bc14c401ef00d1007bc053401ef0369007bc1efc01ef0579007bc034c01ef03ab007bc2c5401ef03af007bc1afc01ef02590535402ce015e00b385b3802ce13ae00b3855f802ce13a600b382ed802ce01d600b3832c802ce000a00b3814a802ce072200b381c6802ce13aa00b381c2802ce070200b38307802ce0bba00b382e3802ce0c4600b384e8802ce052e00b381c5802ce071e00b3851f802ce16a200b3836d802ce13b200b3857b802ce079200b38298802ce115600b3850d802ce13b600b38309802ce0a4e00b38594802ce057e00b38021802ce006200b38031802ce01ee00b382c0802ce143200b38175802ce138a00b38478802ce05ae00b380e3802ce0a7600b38137802ce170200b3800b802ce09fe00b3839b802ce164600b38260802ce0a0600b38133802ce05ba00b3820e802ce0166046a8175c274c05d7038b0175c0e3c05d70a3f0175c2d4405d706db0175c2afc05d703910175c0e3405d70b670175c03ac05d708ab0175c276c05d700050175c03dc05d70a190175c275405d703850175c0e0405d7060f0175c0a5405d705db0175c171c05d706230175c286c05d706130175c0afc05d709d10175c276405d705dd0175c149c05d700af0175c275c05d707350175c2bdc05d7061f0175c24b405d706470175c26ec05d703a50175c17a405d702d30175c0d8c05d704eb0175c09e413e501c784e98071e071601c781c78071e157e01c785b38071e0b9601c7851f8071e16a201c783188071e13a201c781e48071e0a6201c7807b8071e0b0201c7828c8071e0bbe01c784df8071e0e8601c7830b8071e0db601c781c88071e071a01c780758071e115601c784ed8071e000a01c7850c8071e13aa01c781c28071e070201c783078071e13b201c780578071e0bba01c782938071e165201c780348071e00c601c780988071e006201c780218071e052a01c782ed8071e0b8e01c783118071e143601c783098071e057e01c7814b8071e138201c784788071e021a01c7829d8071e06ce01c7800b8071e024a01c7827f8071e164601c782818071e05ba01c782358071e093a01c780598071e14b206dc8092c274c024b0abf0092c2d9c024b05df0092c1774024b05db0092c171c024b09d10092c28fc024b0b510092c2774024b09d90092c2bdc024b038b0092c0e3c024b03c90092c11c4024b00590092c1244024b083b0092c0bac024b09c30092c26f4024b06c70092c2c84024b005504dd403de157e00f781c8803de071a00f784ea803de070a00f781c0803de0c1e00f7851f803de16a200f784ec803de16ce00f78057803de13a200f784e9803de0bba00f78075803de115600f784ed803de0a4e00f78594803de00d200f78002803de052a00f785bf803de038e00f784e3803de16ea09c48057c2d9c015f09d70057c2afc015f09d30057c176c015f00eb0057c1964015f05c70057c1cd4015f00050057c0a54015f06230057c0a64015f038b0057c0e3c015f0a3f0057c2d44015f06db0057c2bdc015f03910057c0e34015f09d50057c0e14015f03810057c097c015f03510057c272c015f0ab10057c203c015f079d0057c2084015f08590057c1e1c015f00af007bc282401ef0a0d007bc2c6c01ef035b007bc17a401ef01f1007bc07bc01ef0921007bc118c08ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c7800a8071e13ae01c7839b8071e13b201c780578071e13a201c782ee8071e0a4e01c785948071e00c601c780218071e0bb601c780758071e0cb201c782e38071e0e6a01c7857b8071e038a01c783ba8071e098201c782268071e02e601c781338071e084601c7812c816aa024b0abf0092c0e44024b038d0092c2754024b03850092c0e04024b060f0092c28fc024b0b510092c2764024b0b670092c02bc024b09d10092c274c024b05dd0092c03dc024b09db0092c149c024b0b290092c01a4024b01310092c0e2c024b038f0092c1b6c024b00050092c02cc024b09cb0092c0204024b0a090092c2834024b035b0092c2bdc024b03270092c177c024b09bf0092c1d0c024b03c90092c14c4024b) (ReplayFast.packedGroup 2 0x1c7855f8071e072201c781c68071e13aa01c781c28071e070201c783078071e01ee01c784ed8071e13a601c785b38071e0c4601c781c58071e071e01c7851f8071e16a201c7836d8071e000a01c780598071e139601c780408071e141201c780928071e09fe01c785998071e0a06))))
def a2 : List (Nat × Nat) := [(64,0x7f8300138030), (87,0x600270060021), (89,0x708300138030), (116,0x38a10007f03f41f20e0060027c12202e), (123,0xc004e024407c030), (146,0xc004e00f806002f), (227,0xc005d827007c030)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5001ec176c007b05c7001ec188c007b09d7001ec0a64007b0297001ec2bdc007b079d001ec194c007b0811001ec2c1c007b0821001ec2164007b0503001ec0eac007b024f001ec056c007b04ff001ec0164007b03a7001ec02e4007b0afd001ec02ac007b0057001ec02c4007b00f3001ec02dc007b04dd001ec1b1c007b00a1001ec00f40db90015851f8005616a2001584ec8005613a60015855f8005616ce001582ee8005613a2001581c880056071a001584ea80056070a001581c0800560c22001583c2800560b8e001583118005613ae001584e6800560c16001581bf8005615ee001583a080056002a00818040803ae13b600eb8057803ae09fe00eb8074803ae139600eb84fe803ae159200eb814a803ae127a00eb8578803ae137a00eb84dd803ae114a00eb8024803ae129600eb84ad803ae0c2600eb84e1803ae033a0b348074c2afc01d303910074c0e3401d309d50074c02bc01d304ff0074c274c01d3038b0074c0e3c01d30b670074c172c01d30a3f0074c2d4401d306310074c274401d305ed0074c276401d305dd0074c1e1401d300050074c275c01d30af70074c0e1401d303810074c02cc01d305030074c256c01d300490074c11ec01d309350074c095401d306130074c0c9401d303030074c062c01d304670074c20a401d30151048d402ce000a00b385b3802ce13ae00b3857b802ce157e00b384e9802ce151a00b380ce802ce066209748057c274c015f0b670057c2744015f0a3f0057c1b84015f038b0057c0e3c015f0abf0057c172c015f0b510057c18c4015f05ed0057c2764015f05dd0057c1e14015f02970057c09ac015f08310057c2b44015f0a5b0057c1fe412b10081800a8020613a6008181c580206071e0081855f8020616ce008182e580206147e008185a8802060c62008184e8802060722008181c68020613aa008181c280206070200818308802060bda008184ec802060bba008183c280206000a008182ed802060b8e008183118020613ae0081814c8020615ee008183ce80206166e008182818020600520081827f8020610b2008180d0802061682008180c680206031200818502802061376008184e5802060c26008181258020602ae0081836f802060b5a0081806580e92005309d30014c0e2c0053038f0014c2afc00530b670014c172c00530a3f0014c2d44005306310014c2744005305ed0014c2764005305dd0014c1e14005300050014c2bdc005303910014c0e34005309d50014c0e14005303810014c20c4005300590014c01b40053049f0014c11ec005309350014c173c005302550014c184c005309cb0014c0c940053015502334005616ce001584eb80056157e001584e9800560c460015839e800560b8e001583a0800560722001581c68005613aa001581c28005607020015830880056000a001582ed800560532001585a88005615ee0015851f8005604be0015800a800a60db200298336800a6064a00298181800a6139600298414800a60f2e002984f2800a60a2a002982f4800a6123600298101800a602a200298399800a608be002980f0813a2002b025f000ac274c002b038b000ac0e3c002b0abf000ac2d9c002b05cb000ac28fc002b0b51000ac18c4002b09d1000ac17b4002b09d9000ac1774002b0785000ac0014002b05db000ac171c002b0623000ac275c002b0299000ac0a5c002b0af7000ac0e44002b038d000ac2754002b0385000ac1e74002b0b07000ac194c002b0b37000ac2084002b0859000ac0eac002b0503000ac093c002b015b000ac13fc002b03a7000ac20c4002b0afd000ac02ac002b0057000ac0164002b00b1000ac03cc002b00b9000ac1374002b06c7000ac02dc002b003d000ac02840db90005855f8001613a6000585b3800160bb6000582e3800160c46000584eb800160716000581c780016147e000585a8800160db6000584ec8001615ee000581c880016071a000584ea80016070a000581c080016079200058298800160c1e0005800280056052a00158075800560e6a0015832c80056015e0015805980056139600158040800560b020015850480056141a001580148005604de0015807b8005601d2001584ed800561652001580218005600c6001580908005609fe00158599800560e6e00158260800560a060015813380056002a012582d58049604b2012583de804960846012580b98113202430abf0090c274c024305c70090c2d44024303910090c0e34024309d50090c28fc0243026b0090c024c024305f70090c2b5c137900e98137803a616a200e984e9803a6071600e981c7803a6079200e98298803a6147e00e982c0803a6157e00e982ed803a60b8e00e98311803a613ae00e9857b803a6072200e981c6803a613aa00e980748048611da01218049804860bee0121856b826f201ef09d3007bc2afc01ef05dd007bc176c01ef0623007bc275c01ef09d1007bc28fc01ef0b51007bc276401ef0af7007bc099401ef0391007bc0e3401ef09d5007bc149c01ef05c1007bc295413b5002984e9800a60716002981c7800a6147e002985a8800a60db600298002800a60166002984e5800a6010200298506800a61412002981e4800a60a62002982c0800a6157e002985b3800a613a2002982e7800a6015e0029814a800a60722002981c6800a613aa002981c2800a6070200298307800a60b8e002982e5800a6075a002982ee800a60c460029814b800a60c62002984ec800a601ee002984ed800a60a4e00298594800a6008600298018800a6026200298092800a609fe00298599800a60a060029800a800a6038e002984de800a60c720029836e800a6075e00298090800a60c26002982b0800a60b620029841e800a607ba002980148113a0243035b0090c274c02430abf0090c177c02430a3f0090c2d44024309bf0090c1d0c0243038b0090c0e3c024309d10090c185c024308a90090c171c024306230090c277402430af70090c1f9c024305e90090c2484024306670090c26ec024303a90090c04840aa1) (ReplayFast.packedGroup 3 0x3d82e3800f60c46003d84eb800f60532003d81c9800f613ba003d857b800f604be003d801e8020613b60081836c802060cda00818192802060606008184e5802060f2e008183a48020616de008184f28020608260081841480206052a008185268020604f2008182a480206074a0081848d80206138a0081808080206013a008180a88020612de008182338020604aa04da801ec097c007b09d3001ec2afc007b0b67001ec177c007b0a3f001ec2d44007b09bf001ec1d0c007b038b001ec0e3c007b09d1001ec0f24007b0531001ec0054007b0581001ec185c007b05cb001ec18c4007b0391001ec0e34007b09d5001ec0e14007b0381001ec1844007b05ed001ec2764007b05dd001ec1e14007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d82c0800f6157e003d85b3800f60b96003d8318800f613a2003d81c8800f6071a003d84ea800f6070a003d81c0800f60c22003d82f6800f6000a003d82ef800f60bb6) (ReplayFast.packedGroup 0 0x3d85a8800f613a6003d81c5800f6071e003d81e4800f60a62003d851f800f6002a))))
def a3 : List (Nat × Nat) := [(2,0x300138030), (10,0xff060027807c030), (20,0x60024407c03001780b404001f), (30,0xc004f00f8060021), (87,0x30007c030017808003e011), (89,0xe106002bc15a030), (116,0x38418003e018008003e011), (123,0xe2830017c00f), (144,0xe283f41f20c004f81fc07e02f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d81c2800f60f3a003d8365800f602fe003d8585800f61042003d842c800f60756003d8281800f6049e003d80ad800f60f1a003d827f800f6074e003d8418800f60b82003d8055800f600ae003d802c800f609ba003d8037800f60172003d812c800f6083a003d805b800f60812003d8079800f602de003d8363800f6014203b48014c003c00530b670014c275c00530abf0014c274c005305c70014c0054005307350014c0014005305df0014c172c005305dd0014c176c005309d10014c0a6400530a3f0014c2d44005306310014c2774005309d90014c0e440053038d0014c2754005303850014c0e040053038b0014c0e3c005303c90014c14c4005308ad0014c244c005301810014c00f4005309c50014c2094005306130014c1604005309490014c0a540053096f0014c04c4005300290040c276c0103052704a5400a613a6002981c5800a6071e002985a8800a6147e0029800a800a6000a00298456800a6138a0029855f800a616ce002982e5800a60c62002984ee800a60bbe002982e3800a6079200298298800a603020029801e800a60b02002984e8800a613ae0029814c800a60e6a00298412800a612920029814a800a612de0029809d800a6137e002983a1800a60c2e002982ee800a60c46002984ec800a615ee002981c8800a6071a002984ea800a6070a00298585800a610b200298281800a609fe002982e080162001f00150007c0014001f09d30007c2afc001f0b670007c177c001f05cb0007c176c001f05c70007c188c001f09d70007c2744001f0b510007c2bdc001f03910007c0e34001f09d50007c0e14001f03810007c28fc001f038b0007c0e3c001f03c90007c14c4001f025f0007c1edc001f00290007c276c001f00810007c13fc001f01cd0007c0714001f05810007c2b6c001f09bd0007c257c001f01470007c003c015f09cb0057c2aac015f0acf0057c2d1c015f0b090057c140c015f09c70057c0eac015f011904d14003e147e000f85a88003e13a6000f855f8003e16ce000f82ef8003e0b96000f84e88003e002a000f84eb8003e000a000f812f8003e0f6e000f81c88003e071a000f84ea8003e0102000f827f8003e039a000f81c58003e071e000f81e48003e0a62000f83118003e0052000f84ed8003e15b6000f80e28003e137a000f84af8003e027e000f80988003e0392000f84dd8003e058e000f84ec8003e0bba000f82938003e0dc2000f82e38003e0e6a000f82ed8003e070a000f81c08003e115a000f84898003e0166000f856a8003e104a000f83098003e0a06000f81098003e066a000f8007802be104e00af81ec802be049e04808040c2d9c010309d10040c28fc01030b510040c2764010309d30040c2afc010305dd0040c0e440103038d0040c00a4010309db0040c149c0103025f0040c275c010305db0040c0054010306590040c171c010307350040c0014010306310040c2bdc010309d50040c0e14010303810040c20c4010300810057c272c015f0aab0057c2d1c015f0b090057c2d34015f09030057c271c015f05e90057c140c015f027b0057c2c6c015f057f0057c0164015f06dd0057c2714015f09bb0057c044c0d09008185b38020613a6008184e880206147e008184188020604d6008185a88020613b20081855f802060bba008181c880206071a008180148020613b600818293802060dc20081812f8020613ae008182e380206002a0081839a80206000a008182ef802060b96008182ed802060c4600818318802061382008184ee8020613aa008181c2802060702008181c580206071e008181e4802060a6200818456802061226008184e2802060c260081800780206007a008182c08020615b60081856a80206104a008184b78020604260081819a8020602620081809d8020609020081842a80206049e008184de8020602ee03d8801ec2d44007b0a3f001ec0014007b08ad001ec2714007b0b67001ec275c007b0abf001ec274c007b05db001ec188c007b05c7001ec0a64007b0797001ec292c007b0b7304e3400a616ce002984eb800a613a60029855f800a6000a0029800a800a604be002983db800a60bb60029832c800a60b8e0029839a800a60b96002982ee800a60c46002984e8800a605320029851f800a616a200298318800a60726002984ec800a615ee002981c8800a6071a002984ea800a6070a002981c5800a6071e002983ce800a6102200298365800a610420029842c800a60a06002982f4800a60756002981f0800a6049e002980ad800a60f1a0029827f800a6074e0029857f800a61062002982e0800a600b20029802b800a60156002984dd800a600de0029803d800a6083a0029826e800a601e60029812c800a60d8e00298204800a600aa0029812a800a602de002982f0800a6021603b4800ac274c002b0abf000ac2d9c002b05df000ac172c002b05dd000ac275c002b09d1000ac28fc002b0b51000ac26fc002b0743000ac18c4002b09dd000ac2764002b0af7000ac0994002b0391000ac0e34002b09d5000ac0e14002b0381000ac0e2c002b038f000ac0f24002b0531000ac1844002b0785000ac17b4002b00150014c1604005306170014c00f4005300290040c276c010306e10040c02bc010300e90040c2b44010309670040c13fc010309cb0040c252c0103095b0040c1acc0103096502bc400a6007a0029851f800a616a2002984ec800a613a60029855f800a616ce002982ee800a613a2002981c8800a6071a002984ea800a6070a002981c0800a60c22002983c2800a6000a002982e5800a60bb6002982e3800a60c46002984eb800a6053200298318800a615ee00298132800a60716002981c7800a60f3a00298329800a6005200818528802060fbe00818502802061396008183098020602ae008180a780206126a008181d28020606fa0081802580206004a066e8014c00f400530abf0014c0e440053038d0014c2754005303850014c0e04005306110014c2bdc005301a50014c0684005305030014c00a409fd) (ReplayFast.packedGroup 3 0xa3f002bc20c400af026b002bc2d4400af09d9002bc2afc00af05dd002bc0e4400af038d002bc00f400af09db002bc149c00af0029002bc272c00af05cf002bc003c00af0015002bc177c00af05c7002bc188c00af09d7002bc18c400af09c1002bc277400af09d5002bc0e2c00af038f002bc0f2400af0957002bc252c00af0295002bc01a400af0837002bc21541379003d85b3800f613a2003d84e9800f6157e003d82e5800f60716003d81c7800f6147e003d85a8800f60c62003d8014800f61396003d828b800f60b9e003d84eb800f60bb6003d800a800f60cb2003d82e3800f60e6a003d8002800f60bba003d8311800f60532003d81c9800f613b2003d857b800f60722003d81c6800f613aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5784eb8015e13a6005782ed8015e002a0057832c8015e0b8e0057839a8015e000a005784e88015e0532005785a88015e15ee005784ea8015e070a005781c08015e147e005781c58015e00ae006f8309801be02fa006f85a3801be1612006f85a6801be128e006f84e3801be0756006f8281801be147209bc802bc2d9c00af09d3002bc274400af) (ReplayFast.packedGroup 0 0x15e157e005781c88015e071a0057801e8015e13b6005780078015e16ce))))
def a4 : List (Nat × Nat) := [(7,0x6000f8060021), (10,0x60027807c030), (20,0x70830007c030), (30,0x60024407c030), (43,0xff06000f806002f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x582ed80016000a000f80078005604de0015800a800a60052003d839a800f60cb2003d84b8800f61276003d83db800f60c26003d84e5800f602fe003d82e7800f613b6003d84ab800f6052a003d801e8015e0b02005785188015e14120057830f8015e169e005780908015e0bd20057827f8015e0e6e0b4a801ec2afc007b0b67001ec2744007b0a3f001ec2d44007b0631001ec2764007b0391001ec0e34007b09d5001ec0e14007b0381001ec003c007b026f001ec0014007b09d3001ec176c007b0623001ec171c007b0029001ec25c4007b0613001ec275c007b093b001ec272c007b0015001ec173c007b07b7001ec05fc007b09db001ec255c007b0295001ec1cd4007b038b001ec0e3c007b06db001ec0a4c007b073d001ec21ec007b06d1001ec0534138d0029800a800a6001e00298137800a6000a002984e9800a6157e002985b3800a60b96002982ed800a60b8e00298311800a613ae002984e8800a605320029814b800a6147e002985a8800a60c62002984ec800a615ee00298132800a60722002981c6800a613aa002981c2800a60702002981c5800a6071e002981e4800a60a6200298308800a60bda00298014800f60b02003d83ea800f60136003d804c800f6012a003d8191800f609fe003d852a800f6137a003d839b800f60c9e003d8328800f60e9a003d8458800f613b6003d8497800f61622003d8196800f60626003d8281800f60366003d819f800f60dc2003d8527800f610a2003d8399800f601c2003d8453800f6133e003d83cb800f61416003d84cd8272a005300150014c2d9c0053000f0014c09bc005300f70014c2afc005309d30014c176c005305c70014c188c005309d70014c274400530a3f0014c2d44005309dd0014c276400530af70014c0994005303910014c0e34005309d50014c0e14005303810014c0e2c0053038f0014c0f240053073d0014c00a4007b04ff001ec2954007b064f001ec1944007b04c1001ec276c007b0503001ec099c007b095b001ec00c4007b0063001ec029c007b00e1001ec015c007b0295001ec2b24007b0765001ec214c007b003d002cc271400b309c7002cc184c00b302df002cc28b400b3053b002cc23c400b308f9002cc0b3400b3053d02464015e157e005781c88015e071a005784ea8015e00520057827f8015e001e005784e98015e16ce005782e38015e0c46005784eb8015e127a00578578827b2007b0abf001ec0e44007b038d001ec2754007b0029001ec13fc007b0b67001ec275c007b09d3001ec188c007b073d001ec003c007b0005001ec176c007b05c7001ec0a64007b0797001ec24e4007b09e704f6400a6001e00298137800a6000a0029855f800a613a6002985b3800a60b8e00298311800a613ae002985a8800a615ee002981c8800a6071a002984ea800a6147e0029804b800a6012200298280800a6137a00298189800a612ba00298399800a6045a0029846a800a609c20730800ac003c002b026f000ac0014002b025b000ac2afc002b09d3000ac2d9c002b05db000ac171c002b0623000ac275c002b0b51000ac2bdc002b0265000ac0e44002b038d000ac2754002b0385000ac0e04002b0a3f000ac0e2c002b038f000ac0f24002b0531000ac097c002b07b7000ac1ba4002b00150014c1604005307d50014c026c005300950014c13fc00530a550014c26f400530b11036c40056157e001584e98005616ce001582ed800560722001581c68005613aa001581c2800560702001580028005604b6001580078005604de001584eb800560b8e0015812f800560dd2001583db800560c460015814c8005616a20015857b8005604ca0015851f80056002a0029827f800a614aa002984ed800a60db200298336800a613960029849c800a615de09ec800ac2afc002b09d3000ac2d9c002b05db000ac0e44002b038d000ac2754002b0385000ac0e04002b0005000ac096c002b000f000ac09bc002b09d7000ac171c002b025f000ac1ba4002b07b7000ac0a64002b0b51000ac2bdc002b0a3f000ac025c002b0091000ac1404002b09bd000ac0c8c002b09e3000ac0c4c002b0809000ac1b64002b095d000ac2304002b0653000ac2084002b0733000ac1e34002b0195046c4003e000a000f84e98003e157e000f85b38003e0bbe000f82e58003e0bb6000f82e38003e0c46000f84eb8003e13a2000f814c8003e147e000f85a88003e137e000f83a18003e0c62000f81c58003e071e000f836d8003e13ba000f84ec8003e15ee000f81c88003e071a000f84ea8003e070a000f81c08003e0792000f82988003e002a000f839a8003e0cb2000f8007800a60052003d84e5800f60b9e003d801e8015e13b60057802b8016609fe0059839b8016600b2006982c0801a600de0069830b801a60a06006984ad801a6026200698359801a60af2006985a3801a60c26006984ab801a6052a00698504801a60c3e006985a7801a6169605e8802cc2afc00b30391002cc0e3400b309d5002cc015c00b304ff002cc00f400b309db002cc2d9c00b309d1002cc274c00b30b51002cc28fc00b30029002cc272c00b305cf002cc003c00b30015002cc001400b3025b002cc188c00b30631002cc276400b30385002cc0e0400b30add002cc255c13c1005785b38015e13a20057851f8015e16a2005784ec8015e13a60057855f8015e0bba005781c88015e071a0057801e8015e13b6005782938015e001e005784ea8015e070a005784188015e00ae00598037801660a06005984ad8016600d200588037c2afc00df03910037c0e3400df003d0037c276c00df0b670037c274400df09d30037c2d4400df0a3f0037c00a400df09cb0037c173c00df000f0037c275c00df05db0037c005400df06590037c171c00df07350037c001400df06230037c0a6400df06310037c0e2c00df038f0037c1b6c00df09d90037c2bdc00df09d50037c0e1400df03810037c2d3400df06130037c255c00df02950037c28c400df0a090037c187c00df0b4f0037c17d40bd1) (ReplayFast.packedGroup 3 0x1581d280056020e001580168005601920015826f80056021e00158088800561366001582c38005607da08728007c2afc001f03910007c0e34001f09d50007c0e14001f03810007c1844001f00050007c09b4001f0a3f0007c2d44001f06310007c2bdc001f09d30007c0e2c001f038f0007c0f24001f025f0007c1f2c001f07f10007c276c001f09cb0007c07fc001f0b010007c2124001f080b0007c20ac001f06530007c1bac001f014f020c40016147e000585a8800160c62000584e9800160716000581c7800160db6000584ec8001615ee0005855f800160722000581c68001613aa000581c2800160702000581e4800160a62000585b3800160532000584e88001613ae00058311800160b8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x158446800560526001584628005605da001581cc8005605aa0015855f800560722001581c68005613aa001581c28005607020015830880056000a001581368005615ee0015837f8005609fe0015833d80056073a001583188005613b20015813280056057200158380800560f66001580ff800560ca600158281800560ade0015848e8005609f2) (ReplayFast.packedGroup 1 0x5615b20015814a8005613a6001581c580056071e0015851f8005616a20015836d80056001e))))
def a5 : List (Nat × Nat) := [(2,0x180030), (7,0x7101fe0d5067830013c021), (10,0x7101fe0e4070835419e0c004f024410801d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5780a98015e080a005780d78015e0e8e0057811b810ca002b0741000ac12b4002b039f000ac0e6c002b0653000ac21c4002b01f5000ac07dc002b0a71000ac242c002b0733000ac079c0e61000f857b8003e0736000f81918003e07d6000f81cf8003e002a000f81968003e001e0057801e8015e0622096a8007c0054001f000f002bc09dc00af0abf002bc0e4400af038d002bc275400af0385002bc0e0400af0611002bc001400af026d002bc2bdc00af06ff002bc13fc00af0a3f002bc2d4400af0631002bc274c00af038b002bc0e3c00af06db002bc272c00af0057002cc276c00b308bd002cc008c00b307fb002cc235c00b30b5b04824015e147e005785a88015e0c62005784e98015e0716005781c78015e04ee0057855f8015e0722005781c68015e13aa005781c28015e0702005783088015e0f82005784e58015e04b6005780028015e04da0057857b8015e0dfe0057827f8015e0cf6005781cf8015e073a005781cc8015e0792005782988015e0e020057837c8015e167a005783f78015e11ba0057836f8015e0ca6005780668015e00ae005982bc80166145200598431801660aee0059814a801660c9a0059812c801661672005980a78016604ea005982108016602ce0418802bc2afc00af0391002bc0e3400af09d5002bc001400af026d002bc2bdc00af06ff002bc13fc00af0a3f002bc1c0400af08dd002bc053416a9003d81cf800f6065a003d855f800f60722003d81c6800f613aa003d8002800f604da003d857b800f60dfe003d827f800f60736003d8191800f607d6003d81ce800f613a6003d81c5800f6071e003d851f800f616a2003d836d800f6070a003d81c0800f60f6a003d8445800f60036003d84ed800f6117a003d8186800f60b1a003d801e8015e02c60057844e8015e037203d2801ec2afc007b0391001ec0e34007b09d5001ec0e14007b0381001ec1ed4007b061b001ec2bdc007b039b001ec0c8c007b0005001ec09b4007b0a3f001ec1934007b03bf001ec132c007b072d001ec1fdc007b01fd048e4006e000a001b81368006e15ee001b80c68006e1686001b80ff8006e0ca6001b820c8006e029e06ea800ac003c002b0277000ac12b4002b0abf000ac0e44002b038d000ac2754002b0385000ac0e04002b0611000ac0014002b026d000ac2bdc002b06ff000ac13fc002b039f000ac0e6c002b0399000ac28fc002b0b51000ac18c4002b09d9000ac274c002b038b000ac0e3c002b060f000ac005400370361000dc015c003709db000dc158c0037003d000dc272c0037001b002cc091c00b3030b002cc25ec00b306bb002cc0cbc16b5003d8002800f60de2003d810a800f200af0abf002bc0e4400af038d002bc275400af0005002bc09b400af0af7002bc1bfc00af04ff002bc28fc00af0b51002bc276400af0385002bc0e0400af08e1002bc20041179003d857b800f60622003d81a1800f60682003d819c800f6066e003d8002800f604da003d80ff800f60bca003d845d800f606f2003d82df800f603ea003d817f800f60ca6003d81de800f602a6003d80e7800f60616003d80b081102002b0abf000ac0e44002b038d000ac2754002b0385000ac0e04002b060f000ac003c002b0611000ac0014002b026d000ac2bdc002b06ff000ac13fc002b039b000ac0c8c002b0399000ac28fc002b0b51000ac18c4002b09d3000ac0e2c002b038f000ac0054007b09cb001ec00b4007b09db001ec1c04007b0563001ec006c007b08dd001ec0c3c007b0153001ec26d4007b0405001ec180c007b0613001ec06b4007b0205029c400b6157e002d81c8800b6071a002d84ea800b6000a002d8136800b615ee002d837f800b609fe002d84e9800b60716002d81c7800b6147e002d85a8800b60db6002d845e800b611ae0028800dc2d4400370a3f000dc272c00370abf000dc0e440037038d000dc275400370385000dc0e040037060f000dc003c00370277000dc0014003706f1000dc186c00370611000dc09b400370af7000dc1bfc003704ff000dc0e6c00370323000dc0e7c00370399000dc18c4003709d3000dc0e2c0037038f000dc0f2400370531000dc1c0400370653000dc2374003709b5000dc184c00370305000dc05540037001b0016c0a54005b014d0016c15e4005b02310016c0d7c005b04ab0016c10bc005b033b0016c06c40835001b857b8006e157e001b81c88006e071a001b84ea8006e070a001b81c08006e13a6001b81c58006e071e001b851f8006e16a2001b83188006e1396001b83078006e0c22001b80028006e04da001b837f8006e09fe001b83808006e11ba001b84da8006e0c26001b80aa8006e0a06001b81ce8006e0732001b84ec8006e0036002d835d800b6009a002d8088800b612fa002d850a800b6049e002d81d5800b603f603c0800dc2afc00370391000dc0e34003709d5000dc0e1400370381000dc274c0037038b000dc0e3c00370a3f000dc2d4400370631000dc272c003709b5000dc184c003707c1000dc00140037026d000dc2bdc003706ff000dc13fc0037067b000dc0e6c00370323000dc0e74003709d9000dc006c005b02c10016c26c4005b09af0016c0dac005b00e50016c13ec005b02550016c034c005b041b0016c09e4091d0015855f800560722001581c68005613aa001581c28005607020015830780056001e00158149800560c22001580028005604da0015857b800560dfe0015827f800560cf6001581ce8005607360015851f8005616a2001583188005613a6001581c580056071e0015836d8005613b2001581328005605720015844680056118a001584458005615b20015817680056052a001580148005613b600158380800560f660015800a800b60a06002d82b7800b61582002d827c800b60c26002d815f823f200530abf0014c0e440053038d0014c2754005303850014c0e040053060f0014c1844005300050014c09b400530af70014c1bfc005304ff0014c28fc00530b510014c2764005308e10014c24a41179) (ReplayFast.packedGroup 4 0xa615ee0029800a800a60622002981a0800a616a20029851f800a6157e002981c8800a6071a002984ea800a6070a002981c0800a60f6a002984e2800a613a6002981c5800a6071e0029836d800a6052600298462800a605da00298445800a6073a00298308800a60c1e0029801a800a6001e002983a0800a6000a00298378800a60c3600298136800a60dfe0029827f800a60cf6002981cd800a6064600298385800a607d6002981cf800a60732002984ec800a604ca00298380800a60f66002982f2800a603fe0029845d800a60052005781238015e02a6005781f68015e080a005785238015e035e005781a48015e0866005781478015e036e005781ba8015e0b22005780458015e1016086e8014c2afc005303910014c0e34005309d50014c0e1400530af70014c1c04005305030014c0994005307b30014c0014005306f10014c0e7c0053039b0014c1d04005308eb0014c0a540053061b0014c12b40053026d0014c1bfc005304ff0014c19ec0053039d0014c2d4400530a3f0014c274c0053038b0014c194c005308710014c21b4005306fb0014c0a3c0b5d001584e9800560716001581c780056147e001585a8800560db60015844580056001e001583a080056000a00158378800560c360015857b8005607360015819180056073e001581cc8005604da0015855f800560722001581c6800560052001584ed8005603fe0015800a8015e061e))
def a6 : List (Nat × Nat) := [(7,0x3880ff06a833c18009e), (10,0xe203fc1c80e1067830013c09c), (13,0x3880e1067830013a091), (20,0xe203fc1c20cf0600278138091), (22,0xe203fc1c80c004f0270040011), (30,0x7101fe0e4070833c18009d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x618195801860eba006183ec8193200b30029002cc2d4400b30a3f002cc2afc00b30391002cc0e3400b309d5002cc0e1400b30381002cc1ed400b309c5002cc183c00b309d3002cc0e2c00b3038f002cc0f2400b30531002cc003c00b30581002cc184400b303eb002cc0e7c00b30af7002cc099400b30701002cc1ecc00b30015002cc140c00b3032f002cc0d7400b300590030c184c00c3080b002b4016603fe0059857b80166007a005982c88194a00530abf0014c0e440053038d0014c2754005303850014c0e04005307b50014c183c0053000f0014c12b4005306110014c00140053026d0014c2bdc005306ff0014c13fc0053039b0014c0c8c005303eb0014c0e7c005309d30014c0e2c0053038f0014c28fc00530b510014c1b6c005309d90014c099400530029002cc276c00b307ed002cc238400b308bd002cc19f400b308e5002cc0c3400b3032b002cc1c5400b303cd002cc130c00b303c3002cc143400b30749002cc193400b3034d002cc066400b306e3002cc171400b302f700f9400a616a20029851f800a6157e002981c8800a6071a002984ea800a6070a002981c0800a60f6a002984e2800a60c1e002984e9800a60716002981c7800a6079200298298800a6001e002982c0800a6095a00298308800a615ee002981cd800a6064600298002800a604da00298132800a60e02002983d9800a603fe00298281800a6002a002980148016600ae005983098016602aa0059843080166007a0059830180166061e0652802bc0e6400af0103002bc0b5400af039d002bc00d400af0abf002bc0e4400af038d002bc275400af0005002bc09b400af0af7002bc1bfc00af04ff002bc1cac00af0a3f002bc2d4400af0631002bc276400af09d3002bc0e2c00af038f002bc0afc00af08cd002bc16d400af0513002bc26c400af0561002bc1fac07b9003d8002800f604da003d857b800f602aa003d80c781062005301ff0014c00140053026d0014c2bdc00530abf0014c0e440053038d0014c2754005303850014c0e0400530a3f0014c097c0053080b0014c2be4005308b70014c0554005306030014c1054005304190014c0c3c07a10015855f800560722001581c68005613aa001581c28005615ee00158380800560a0600158132800560f66001581cc8005616a20015851f80056138a0015816a80056073a0015801a8005613a6001581c580056071e001581e4800560a62001582c080056000a00158136800560dfe0015827f800560cf60015836d80056138e00158511800560cfa00158571800560232001581768005600c205ae8007c2afc001f03910007c0e34001f09d50007c0014001f026d0007c2bdc001f06ff0007c13fc001f039f0007c0e6c001f0a3f0007c1bc4001f000f000ac1d04002b08eb000ac005400530029001ec2cec007b003d002bc276c00af08bd002bc1fec00af09690225400f615ee003d8188800f60682003d81cf800f6065a003d8002800f60de2003d830d800f6095a003d8136800f60dfe003d81f5800f60736003d851f800f60e02003d82b1800f6167e003d82f2800f61176003d8225800f60c9a003d8118800f602f2003d8219800f6037e003d8116800f609ce003d81bc8197a005300150014c003c005300050014c1bc40053039f0014c0e6c005307410014c23ac005302950014c0a4c00530abf0014c0e440053038d0014c2754005303850014c0e04005306110014c09b400530af70014c1bfc005304ff0014c19ec005303230014c1c2c0053039d0014c0e64005309d30014c0e2c0053038f0014c28fc00530b510014c1b6c005309d90014c0f24005307b50014c1d8c005308c50014c006c0053003d0014c2714005306130014c1b7c005309db0014c1fb4005302810014c0c44005302d50014c0bb4005308bd0014c008c0053058d0014c1bb4005303a50014c002c005300cf0014c18dc0053069f0014c012c0053006b0014c043c00530b590014c11cc005304df0014c01f4005300730014c277c005304970014c0ba40c810015800780056000a0015837880056073e001581cd800560e820015847580056052a0015855f800560722001581c68005613aa001581c2800560702001583088005604da0015857b800560dfe0015827f800560cf6001581ce80056147e001585a8800560c62001584ec8005613a6001581c580056071e0015830780056002a002984e5800a60fe2002980148015e06220057802b8016613b60059847080166131a0059845e80166116a005981d280166131e098a802bc2d4400af0a3f002bc272c00af061b002bc2afc00af0391002bc0e3400af09d5002bc001400af026d002bc2bdc00af06ff002bc13fc00af039b002bc0c8c00af039f002bc0e6400af0631002bc0e1400af0381002bc274c00af038b002bc0e3c00af0701002bc158c00af08dd002bc112c00af09b5002bc08c400af0613002bc10cc00af0155002bc06bc08090029855f800a60722002981c6800a613aa002981c2800a6070200298308800a616a20029851f800a6002a002984e5800a60fe200298307800a6001e002983a0800a6000a00298378800a60c3600298256800a615ee002981cd800a60646002981cf800a6073200298136800a60c62002984e9800a60716002981c7800a6127e00298016800a60eee002984ed800a6138a002984a8800a6136a00298115800a6035e00298309800a602aa00298202800a60d9a00298187800a60ec20402800ac2afc002b0391000ac0e34002b09d5000ac0e14002b0381000ac183c002b000f000ac0014002b06f1000ac0e7c002b039b000ac1d04002b08eb000ac0a54002b0293000ac1844002b026d000ac2bdc002b06ff000ac13fc002b039d000ac274c002b038b000ac0e3c002b0a3f000ac2d44002b06db000ac2764002b07b5000ac2314002b09c5000ac0bb4002b00150014c0c4400530029002bc276c00af08e1002bc22f400af04c3002bc239400af032b002bc193400af0693002bc1f6400af03ab002bc0a1c1221) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x381000dc184400370005000dc09b400370af7000dc1bfc003704ff000dc19ec0037039f000dc0e64003709d3000dc0e2c0037038f000dc28fc00370b51000dc1b6c003709d9000dc1ed400370763000dc006c00c309c50030c184c00c306df0030c276c00c307ed0030c22f400c300230030c19f400c3030d0030c163400c309410030c1c2400c303ab0030c0e9400c300c10030c002c00c306370030c00c400c300770030c120c00c308190030c014c0a65002985a8800a613a6002981c5800a6071e002981e4800a60a620029851f800a6001e002982c0800a6157e002981c8800a6071a002984ea800a6070a002981c0800a60c2200298002800a604da0029857b800a60dfe0029827f800a60db600298014801861396006183f8801860cfa0061802c8018613b6006184cb80186138a006185048264a00b309d3002cc0e2c00b3038f002cc28fc00b30b51002cc1b6c00b3067d002cc2afc00b30391002cc0e3400b309d5002cc001400b3026d002cc2bdc00b306ff002cc13fc00b30251002cc158c00b30a0904cc400a6157e002981c8800a6071a002984ea800a6070a002981c0800a60c1e00298007800a60c2200298002800a604da0029857b800a60dfe0029827f800a6073e002981cd800a613a6002981c5800a6071e0029851f800a616a20029836d800a613b2002983da800a60052005981a08016606220059802c8018613b6006183f68018611c20061845e801860cfa00618472801860986) (ReplayFast.packedGroup 0 0xdc00a40037000f000dc2afc00370391000dc0e34003709d5000dc0e140037))))
def a7 : List (Nat × Nat) := [(7,0x1c407f833c18009e), (10,0xe203f81f80f8060024403e01d), (13,0x1c4070833c18009e), (20,0x1c4067830013c09c), (30,0x1c20d0060026412208e), (43,0x3880c003f81e405a02a010007c03a019), (44,0x7101fc0c004e02440c2020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d84ec800b613a6002d8125800b602ae002d81d2800b6019e002d824c800b6024e002d81dc800b6092a002d8161800b6058a002d8509800b6023a002d82b88154a0053018d0014c186c0053039f0014c0e6c0053031b0014c0c3c0053050f0014c12fc005307330014c19340053022d0014c05c40e39001b855f8006e0722001b81c68006e13aa001b81c28006e15ee001b83808006e0a06001b800a8006e031a001b81328006e0f66001b83b18006e073e001b81968006e04b6001b80028006e04da001b837f8006e09fe001b81c08006e0c22001b84e98006e0716001b80078006e0766001b80108006e0cf6001b83858006e0736001b851f8006e16a2001b83188006e13b2001b81c78006e066e001b813b8006e0416001b81848006e167a001b83ac8006e0bda001b82ae8006e097e001b81278006e04b2001b83268006e145e001b81248006e00ca001b85098122a002b0abf000ac0e44002b038d000ac2754002b0385000ac0e04002b07b5000ac0014002b026d000ac2bdc002b06ff000ac13fc002b0611000ac274c002b038b000ac003c002b03b3000ac0084002b039b000ac0c8c002b039f000ac0e74002b038f000ac28fc002b0b51000ac1b6c002b09d9000ac0f24002b0531000ac183c002b0015000dc276c003707ed000dc2384003708bd000dc23940037030d000dc0cac003704c3000dc193400370693000dc1f64003703ab000dc006c005305810014c19f4005308d10014c1d74005300490014c13140053024b04f54006e157e001b81c88006e071a001b84ea8006e000a001b81368006e15ee001b837f8006e09fe001b851f8006e002a001b84ed8006e117a001b81c28006e0702001b83da8006e0c22001b83078006e16a2001b84ec8006e11c2001b84728006e0736001b81868006e0986001b83268006e073e001b80cc8006e0b8a001b817c8006e0656001b83ec8006e050e001b84e98006e0716001b83498006e0756001b83f68006e138a001b83858006e07d6001b81ce8006e071e001b836d8006e0526001b830d8006e005a001b80df8006e10ca001b81478006e05da001b85198006e01ba001b809481252002b0abf000ac0e44002b038d000ac2754002b0385000ac0e04002b060f000ac2d44002b0a3f000ac1ed4002b09c5000ac1844002b0af7000ac0e6c002b0323000ac0e7c002b0399000ac0014002b026d000ac0994002b09d3000ac0e2c002b038f000ac0f24002b0531000ac1c04002b07b3000ac140c002b001b000ac1604002b00150014c0cbc0053003d0014c05540053018f0014c2c04005305690014c292400530029002bc0d2400af0347002bc080c00af0719002bc08d40e65003d855f800f60722003d81c6800f613aa003d81c2800f60702003d8307800f60c22003d8309800f6101600568014c0e7c0053032f0014c2afc005303910014c0e34005309d50014c0e14005303810014c1ed400530af70014c0e6c005303230014c0e64005300050014c09b400530a3f0014c05540053018f0014c2924005302070014c080c005306030014c1ccc0053031b0014c0c740053030f0014c13cc005302350014c1194005308150014c19340053021d0014c06ac00530621001e4006e073a001b855f8006e0722001b81c68006e13aa001b81c28006e0702001b83088006e0c1e001b801a8006e13a6001b81c58006e001e001b81d98006e000a001b81368006e15ee001b837f8006e09fe001b833d8006e0732001b851f8006e0036002981a0800a6068600298188800a60bca00298229800a6074a002980148018e00c600698309801a6057e06328031c186c00c70af70031c0e6c00c703230031c0e7c00c703990031c001400c7026d0031c055400c7018f0031c2c0400c704050031c292400c707530031c06bc00c702030031c10cc00c702390399400a6000a00298136800a615ee0029837f800a6147e0029800d800a6068600298007800a6068200298229800a606220029830d800a6073600298191800a6073e002981cc800a6157e002981c8800a6071a002984ea800a6070a002981c0800a604be00298405800a61492002980aa800a6160200298101800a6080a002983a9800a60e66002980d7800a604720432800dc2bdc00370701000dc2afc00370391000dc0e34003709d5000dc0994003707b3000dc0e7400370385000dc0e0400370611000dc183c00370035000dc2d4400370a3f000dc1ed4003709c5000dc00140037026d000dc1bfc003704ff000dc274c0037038b000dc003c003703b3000dc00840037067b000dc1c2c00370399000dc18c40037038f000dc006c005300290031c184c00c7085f0031c28ac00c705a90031c022c00c7070d0289400a60c360029855f800a60722002981c6800a613aa002981c2800a60702002983da800a615ee002981cd800a60646002981cf800a6073200298002800a604da0029851f800a602aa002980c7800a61602002982b4800a61492002983a9800a6040e00298101800a60ea2002983fb800a60e660029811c810ca0037061b000dc2afc00370391000dc0e34003709d5000dc0e1400370381000dc1ed400370af7000dc0e6c00370323000dc0e7c00370399000dc00140037026d000dc28fc0037025f000dc202c00370a49000dc055400370b01000dc081c00370203000dc15a400370753000dc1ccc00370751000dc1fdc0037023902194003e157e000f81c88003e071a000f84ea8003e070a000f81c08003e0c22000f80028003e04da000f857b8003e0dfe000f827f8003e147e000f85a88003e0c62000f84e98003e0716000f81c78003e0db6000f81e48003e0a62000f80078006e0b02001b80148006e0036006384e58018e0fe20063833e8018e00c2006384ed8018e117a006384cb8018e1282006384e28018e1412006381d58018e130e0063808a8261200c307f10030c2afc00c303910030c0e3400c309d50030c001400c3026d0030c2bdc00c306ff0030c13fc00c30a3f0030c094400c307010030c28f411b9) (ReplayFast.packedGroup 3 0x5001ec09b4007b0af7001ec22ec007b09d3001ec0e2c007b0abf001ec0e44007b038d001ec2754007b0385001ec1c04007b0503001ec28fc007b0b51001ec0e7c007b032d001ec1c6c007b06fb001ec0634007b09c7001ec0e04007b0763001ec184c007b07b5001ec2714007b0323001ec0fac007b04af001ec0c7c007b0253001ec0c1c007b064d001ec0934007b015b001ec05e4007b03d9001ec09f4007b002d001ec180c007b0201020a400b6157e002d81c8800b6071a002d84ea800b6070a002d857b800b60e02002d8281800b605da002d81cc800b605aa002d8002800b604da002d837f800b609fe002d8395800b60e16002d81ce800b60736002d851f800b616a2002d84e0800b6137e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b80028006e04da001b857b8006e0dfe001b81cd8006e13b2001b83808006e031a001b838d8006e0a06001b837d8006e0036002983a9800a60052002d845d800b6007a002d81a0800b60686002d859f800b608a6002d8326800b611d6002d8126800b602b6002d80bc800b610ea002d81ec800b604fa002d810d800b6005a0414801ec0e6c007b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b81c68006e13aa001b81c28006e0702001b81cc8006e0ec6001b836f8006e0c26001b81cf8006e065a001b83da8006e138a001b84e98006e0716001b80078006e0766) (ReplayFast.packedGroup 0 0x6e16a2001b851f8006e002a001b84a28006e138e001b855f8006e0722))))))
def a8 : List (Nat × Nat) := [(7,0xe2033c18009e), (10,0x1c4070830013c09c), (13,0x3880ff070830013c091), (48,0x71018009d04881fc0c201f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b82ca8006e059e001b837c8006e0dbe001b82fc8006e0496001b82c48006e00c2001b84dc8006e0c36001b81cf8006e0ac6001b85ad8006e0462001b80888006e05a6001b81968006e0736001b81918006e0726001b83668006e0506001b83918006e0912001b814a8006e020e001b83d78006e16ba03b48009c274c0027038b0009c2afc0027000f0009c0ecc00270a3f0009c2d44002706310009c0e440027038d0009c2754002703850009c0e04002706110009c0e3c002702b90009c0054002707a90009c272c002700050009c09b400270af70009c1bfc002704ff0009c00840027067b0009c0e7c0027039d0009c0e6c002709d90009c183c00270013000dc276c003708e1000dc22f4003706ad000dc0c340037032b000dc0eac003704c3000dc19e400370693000dc1c84003708e503264004e157e001381c88004e071a001384ea8004e070a001381c08004e0c22001385a88004e147e0013800a8004e1396001383f88004e000a001381368004e15ee0013837f8004e09fe0013833d8004e13a6001381c58004e001e001381d98004e0c62001381c78004e0572001383d48004e0042001381ce8004e0c1e001382b68004e009a001384ec8004e0b66001381cd8004e0646001381cf8004e0732001384ee8004e04ca001381e48004e0e02001382b18004e0f660013802c8004e0a060013846e8004e16b6001385758004e05aa001384da8004e0462001381d58004e0c26001380aa8004e0026001b82028006e04c6001b823b8006e0512001b807d8006e003600298576800a6050203e6800dc2bdc00370005000dc09b40037039b000dc0c8c00370155000dc1314003708bb000dc158c0037039f000dc28fc00370603000dc1cc400370727000dc08940037064d000dc07940037019b021e4004e157e001384e98004e0716001381c88004e071a001384ea8004e070a001381c08004e0c22001385a88004e147e0013800a8004e1396001383f88004e000a001381368004e15ee0013837f8004e09fe001383808004e11ba001381ce8004e001e001381d98004e0c1e001382818004e15d6001381d58004e00b2001381cf8004e0cf6001383188004e071e0013815c8004e0f52001380108004e0ada001382b18004e16b6001381188004e065e001381cc8004e05aa001380268004e13620013830d8004e006a001383858004e0116001381328004e0f66001381ba8004e0222001380738004e00f2001383958004e139a001384ec8004e063a001381878004e097a0013814a8004e12fa001381278004e0026001b81d38006e07ba001b840d8006e0c42001b80298006e0782001b803a8006e04ea06b6800ac274c002b038b000ac2afc002b000f000ac0ecc002b0391000ac0e34002b09d5000ac0e14002b0381000ac1844002b0005000ac09b4002b0af7000ac1bfc002b04ff000ac19ec002b039f000ac0e64002b038f000ac28fc002b0b51000ac1b6c002b03c9000ac14c4002b07b5000ac2714002b0015000dc1d8c00370613000dc006c005305810014c037c005300290016c276c005b07ed0016c22f4005b06750016c19f4005b030d0016c1634005b070901d2400a616a2002984e9800a60716002981c7800a6079200298298800a6147e0029800d800a60b02002981cf800a6002a00298196800a6157e002981c8800a6071a002984ea800a6070a002981c0800a60f6a002984e2800a6001e002981d9800a6073a002981cd800a6073200298002800a604da0029857b800a6031a0029838d800a60756002981ea800a60af200298108800a614de00298016800a60c9a0029845d800a6062200288016c0cb4005b015b0016c05e40f9d0029800a800a613a6002981c5800a6071e002981e4800a60a62002985a8800a6147e0029855f800a60722002981c6800a613aa002981c2800a60702002983da800a6138a0029800d800a60b02002981cc800a6001e002981d9800a6073a0029857b800a6000a00298136800a6073e00298196800a60e36002981d5800a607aa002982bc800a6042200298380800a6020600298308800a601be002983b1800a604b60029837f800a609fe00298010800a60cf60029818d800a6063a002982ae800a60f560029812c800a6052a00298517800a6026e04f0800dc2afc00370391000dc0e34003709d5000dc0e1400370381000dc0e6400370015000dc1d8c003706df000dc184c0037039f000dc0cb400370b51000dc28fc003707b5000dc2714003702d5000dc274c0037038b000dc003c003703b3000dc184400370005000dc09b400370af7000dc1bfc003704ff000dc19ec0037039b000dc0c8c0037072b000dc1c2c003703eb000dc18c4003709c1000dc09940037038f000dc2514003709c7000dc0bb40037001b0014c276c005307ed0014c01c4005308bd0014c0c340053058d0014c00a4005b03410016c0d0c005b02810016c1bb4005b096b0016c114c005b03a50016c1d4c005b08eb0016c19d4005b000b0016c033c005b02950016c17b4005b06370016c28ec005b08170016c012c005b03b90016c159c005b06a70016c0af4005b05a10016c01cc0aa50029857b800a6157e002981c8800a6071a002984ea800a6000a00298136800a60dfe0029827f800a6147e0029800d800a613b60029845e800a6061a002981cf800a6002a002982c6800a6070a002981c0800a60fda002985a8800a60f6a002984e2800a6128a002984e3800a605da002981cc800a60ec60029836f800a60c260029816a800a613a6002981c5800a6001e002981d9800a60c220029833d800a60e5600298385800a6073600298318800a613b2002981c7800a60052002d81d2800b60cea002d8005800b60bda002d831b800b61476002d813b800b6102e002d8025800b60772002d82b3800b6095e002d815e800b6074e002d818382a2200530af70014c0c340053039f0014c00140053026d0014c16340053039b0014c0c8c005306550014c2d14005304050014c1714005301950014c058c0c99) (ReplayFast.packedGroup 3 0x265000dc1c0400370563000dc1ecc003707ef000dc018400370a0f000dc237400370b5b000dc0334003709b9000dc012c0037006d000dc01e40037008b000dc039c00370231000dc186c00370589000dc006c005302630014c06bc005309ab0014c11dc005304fb0014c0a240053070d0014c10bc0053029502f74006e157e001b81c88006e071a001b84ea8006e070a001b81c08006e0c22001b85a88006e147e001b800a8006e1396001b83f88006e13a6001b81c58006e001e001b81d98006e0c62001b81c78006e0572001b83d48006e000a001b81368006e15ee001b837f8006e09fe001b80108006e141e001b80258006e0732001b80098006e04b6001b83f78006e0e02001b846e8006e019a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13000dc096c00370abf000dc0e440037038d000dc275400370385000dc0e0400370611000dc2d4400370a3f000dc0054003709cb000dc1fc4003709d3000dc0e2c0037000f000dc0ecc00370631000dc0e3c003702b9000dc1ea400370005000dc09b400370af7000dc1bfc003704ff000dc00840037067b000dc0e7c0037039b000dc0e640037) (ReplayFast.packedGroup 0 0x37))))
def a9 : List (Nat × Nat) := [(9,0xe2030013c09c), (10,0xe2038418009e), (13,0xe2030013c091)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b0010c0084005301530014c1314005304050014c06bc005300290016c0d0c005b035d0016c227c005b04530016c0c2c005b073f0219400a60736002981cc800a6000a00298136800a615ee00298191800a602a600298202800a6035e00298262800a6073e002984e9800a60716002981c7800a6079200298298800a616a20029851f800a60026002982bc800a6046200298197800a60ac600298007800a60c3a00298398800a60c0600298014800b6052a002d8205800b6085e002d839f800b606a6002d81af810b20053039b0014c0e64005300050014c09b400530af70014c0c8c005301530014c1014005301af0014c098c00530a470014c0a0c005309d30014c0e2c00530abf0014c0054005303b30014c28fc00530b510014c2764005303910014c0e34005309d50014c1bfc005304ff0014c091c005305c10014c1c04005308dd0014c0e14005303810014c003c005302510014c25fc0053038f0014c0f24005305310014c004c005305790014c2d4c005309cb0014c0334005306f70014c0e7c005302310014c0994005307b30014c18740053067b0014c2d9400530ae10014c02ec005304770014c0eac005302890014c0584005304330014c2b0c0e7d002181cd80086000a002181368008615ee0021800d800861176002184e98008607160021855f800860722002181c68008613aa002181c28008607020021830780086002a002181d980086001e002181288008612fe002185a880086147e002181c780086079200218298800860026002182bc8008616a6002184e5800860dee002181cf80086046200218197800860dfe0021827f800860e020021846e800860ee20021830e8008607d600218302800861312002180df80086004200298398800a606ba002982f2800a6113e002981d2800a609620029819e800a6017a00298255800a6052a0b648010c2afc004303910010c0e34004309d50010c0e14004303810010c003c004302510010c25fc004306f70010c00140043026d0010c2bdc004306ff0010c13fc00430a3f0010c1c04004308dd0010c18740043039b0010c0c8c004309d30010c08ac004304c50010c1c94004306990010c092c004301570010c0954004304330010c10bc004305f90010c0e940043027f0010c0a54004300e302534006e157e001b81c88006e071a001b84ea8006e070a001b81c08006e0c1e001b800a8006e13a6001b81c58006e071e001b81e48006e0a62001b85a88006e147e001b80098006e0af2001b857b8006e0e02001b80078006e0736001b81918006e000a001b81368006e0636001b81878006e0cba001b800d80086068a002184c48008605e6002180a7800860d22002180ca8008602da00218203800860d9a002181168008616ae002181dd8008603b2002180ed8008608420021843b80fea00370af7000dc0c4400370261000dc0c74003709d3000dc0e2c00370abf000dc0054003703b3000dc0e440037038d000dc275400370005000dc09b4003706ff000dc13fc00370a3f000dc1c04003708dd000dc0e1400370381000dc003c00370251000dc25fc00370b51000dc0e3c003703c9000dc14c400370013000dc15e400370b53000dc272c003700cd000dc1bdc003702bf000dc0e64003702d3000dc140c0037061d000dc0e6c00370323000dc1cac0037070b000dc0fac0037039f000dc0e7400370631000dc1cc400370747000dc08ac003701b5000dc09540037046d000dc0114003700e3000dc043c003703b9000dc1a24003708b3000dc0bbc003703ab000dc145c003704fb000dc12f400370107000dc0a5400370425000dc129c00370283000dc0e9400370157047740056157e001581c880056071a001584ea80056000a001581368005615ee0015837f8005609fe0015851f800560e020015846e80056070a001581c080056001e001581288005612fe001585a88005613a6001581c580056071e001581e4800560a6200158009800560af2001585a980056139600158066800560dee001581cf8005604620015815f80056073200158169800560a0600158132800560f660015830e800560cf6001581ce800560736001583188005613b20015815c8005602d20015810c800560de2001583d38005608660015814a800560516001580d88005616ae001584d6800560fd60015824d8005609f20015812c80056094200158022800560ac20015826380f72002703990009c2afc002703910009c0e34002709d50009c0e14002703810009c003c002702510009c25fc002702d30009c00140027026d0009c2bdc002706ff0009c13fc00270a3f0009c1c04002708dd0009c0994002707b30009c18740027025d0009c19ec0027039b0009c0c8c0027039f0009c0e7400270b510009c18c4002709d90009c274c0027038b0009c0e3c00270ae70009c0bb4002709cb0009c21a4002702170009c061c00270a1f0009c0ecc002702470009c0c3c002701530009c170400270a470009c1014002702830009c098c002701af0009c06b4002703650009c06f40027040b0009c10cc002702950009c0a240027056f0009c11dc002705130009c044c090d000f855f8003e0722000f81c68003e13aa000f80028003e04da000f857b8003e0dfe000f827f8003e13a6000f81c58003e071e000f851f8003e16a2000f836d8003e070a000f81c08003e0792000f82988003e0c22000f80078004e07660013800a8004e1396001383f88004e0026001b800d8008613b600218010800a60b020029833e800a601fa002984cb800a6138a00298504800a60fba002980a28261200430b510010c28fc004300150010c272c004309d30010c0e2c00430abf0010c003c004303b30010c0e440043038d0010c006c004309db0010c02fc004309d50010c00140043026d0010c2bdc004306ff0010c13fc004308bd0010c004c004303850010c0e04004306110010c1fc4004306310010c0e3c004306db0010c235c004307fb0010c271c00430b610010c271400430b5b0010c053412a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15855f800560722001581c68005613aa001580028005604da0015857b800560dfe0015827f800560e020015846e80056070a001581c080056001e001581288005612fe00158132800560f66001582b18005604ba0015833d80056073a001581cc800560c620015836d80056138e001585118005615ce00158176800561396001582b78005610d20015828980056104603b28009c2afc002703910009c0e34002709d50009c0e14002703810009c183c0027000f0009c187400270af70009c0e6c002703230009c00140027026d0009c1bfc0027039f0009c0e6400270b510009c28fc002709d30009c0e2c0027038f0009c0f24002705310009c004c002b0579000ac0cbc002b0231000ac00540037) (ReplayFast.packedGroup 2 0x8602060021833280086028a0021826d80086084a00218138800860506043e800dc004c00370abf000dc0e440037038d000dc275400370385000dc0e040037000f000dc09440037097f000dc1bdc00b1001585a88005613a6001581c580056071e001581e4800560a620015851f800560b02))))
def a10 : List (Nat × Nat) := [(7,0x71018009e), (9,0x1c407f8300138091), (10,0x3880fe07e030012201d), (13,0x1c40600270122061), (16,0x1ec0ee073829810007f03c81780b005702780dc05e016)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bd000ac0c34002b0015000dc19f400370997000dc008c0037001b0010c00840053075d0014c1c54005304490014c14bc0053035d0014c06ec0fc90023855f8008e0722002381c68008e13aa002380098008e13b6002384e98008e0716002381c78008e0792002381c28008e07020023851f8008e16a2002383188008e0f960023800a8008e0db6002380028008e04da0023857b8008e0dfe0023827f8008e0cf6002380388008e0c1e0023845e8008e001e0023833e8008e11e6002383098008e057e002384cb8008e15a6002381cc8008e138a0023816a8008e073a002384ec8008e05e2002381eb8008e0e12002383458008e074a002380228008e019e05228010c274c0043038b0010c0e3c00430a3f0010c2d44004306db0010c0f2400430abf0010c0e440043038d0010c2754004303850010c0e04004306310010c004c004309db0010c1f2c004300150010c19f40043039f0010c00140043026d0010c2bdc004306ff0010c13fc004308bd0010c0cac0043030d0010c0e740043001b0010c1d74004307150010c2ab40043052f0010c0d740043020d0010c06ec0e21001b857b8006e157e001b81c88006e071a001b84ea8006e000a001b81368006e0dfe001b827f8006e147e001b80098006e13b6001b845e8006e001e001b84e98006e0716001b81c78006e16a2001b836d8006e0792001b81c28006e0702001b83188006e0f96001b800a8006e0cfa001b84798006e061a001b81cd8006e0646001b81328006e0a1a001b82628006e0dce001b81108006e0d220410800ac0e7c002b0abf000ac0e44002b038d000ac2754002b0005000ac09b4002b0af7000ac1bfc002b04ff000ac28fc002b0013000ac276c002b08bd000ac0cac002b030d000ac008c002b09d3000ac0e2c002b038f000ac0f24002b0385000ac0e04002b0b51000ac18c4002b07cb000ac183c002b000f000ac0e6c002b0323000ac0e64002b06db000ac14c4002b08d7000ac271c002b0015000dc1a040037088d000dc1c840037071f000dc272c00370679000dc1714003703ab000dc22bc0037024f000dc006c004306130010c0b4c004302bf0010c1a34004300430010c0114004304830010c0f6c0043024b0010c0e940043022302e94006e0736001b81148006e073e001b81958006e0646001b81f58006e153a001b81a58006e068e001b83818006e12da0436800ac2d44002b0a3f000ac0014002b09d3000ac0e2c002b038f000ac1b6c002b03c9000ac2afc002b0391000ac0e34002b09d5000ac0e14002b0381000ac18c4002b0013000ac276c002b07cb000ac09b4002b0af7000ac1bfc002b04ff000ac22f4002b08d7000ac271c002b030d000ac183c002b000f000ac0e7c002b039b000ac0a34002b0015000dc272c00370ae5000dc2d840037014d000dc184c003704c3000dc239400370605000dc193400370885000dc1a4c003703b3000dc0eac00370983000dc228c0a2d001580028005613a6001581c580056071e0015851f8005616a20015836d8005607920015855f800560722001581c68005613aa001581c280056070200158318800560026001584ed800560f96001581368005615ee0015837f8005609fe0015845e8005611ae001581cf80056065600158186800560c1e0015800780056073600158191800560ece0015810b800560c26001585af80056052a0015800a8006e0036002183b48008611ce0021836b800860cf20021834c81d520037000f000dc187400370af7000dc0e6c00370323000dc00140037026d000dc1bfc0037039f000dc0e7400370399000dc28fc00370341000dc0d0c00370453000dc103400370629000dc06bc003701bb000dc0f7c0a5d0015800780056042e001581cf8005606560015830e8005604ba0015857b800560736001581918005607d6001581ce8005607320015800280056157e001581c880056071a001584ea80056070a001581c0800560de20015856c80056081a0015831480056146a001583ff800560362001580de8005606160015852181bba00270abf0009c0e440027038d0009c2754002703850009c0e040027060f0009c003c002700050009c09b400270af70009c1bfc002704ff0009c19ec0027039b0009c0c8c002703990009c28fc00270b510009c18c4002709d90009c0994002709d30009c0e2c0027038f0009c0f24002705310009c0944002707010009c1ecc0027097f0009c2374002702d30009c0afc00270013000ac1604002b0103000ac00540037001b0010c272c004308690010c0ecc004300fd0010c2894004305130010c0084005300290015c091c005701530015c170400570a470015c1014005702830015c098c005704770015c01ec005701130015c26ac005704890015c0bbc09f5002981cd800a6000a00298136800a615ee0029845d800a6157e002981c8800a6071a002984ea800a60dfe0029827f800a6147e00298380800a611ba002985a8800a60c62002984e9800a60716002981c7800a6070a002981c0800a6001e00298128800a612fe00298289800a610d2002981d9800a6030e002981cc800a605a60029830e800a60646002981cf800a605720029832e800a6143e00298302800a6103e0029813f800a608ba0029827c800a604aa002980d6800a6080a00298125800a602ae0029824c800a6074a0029804e8136200430abf0010c0e440043038d0010c2754004300050010c09b400430af70010c1bfc004304ff0010c28fc004307010010c237400430b510010c18c4004309d30010c0e2c0043038f0010c0e14004303810010c003c004302510010c25fc004305130010c21a4004305ff0010c0ecc004301870010c0e7c0043032f0010c0f24004305310010c16040043061d0010c0e6c004303990010c0ae4004303110010c0c3c0043065d0010c287c0043081f0010c28440043027f0010c13e4004306050010c26240043064d0010c00ac0043045d0010c1cc4004307470010c06c4004300210014c0a5400530a410014c05741625) (ReplayFast.packedGroup 3 0x11503834005615ee0015855f800560722001581c68005613aa001580028005604da0015837f8005609fe0015851f80056070a001581c080056001e0015812e800560026001583ad80056117a001581868005616a2001583ab800561396001584a180056073e00158196800560736001581918005607d6001584e9800560716001584ca800560ff6001584e2800560896001585b180056076600158378800560ffa001584b5828d200270abf0009c0e440027038d0009c2754002700050009c09b400270af70009c1bfc002704ff0009c0e7c0027039d0009c28fc00270b510009c18c4002709d30009c0e2c0027038f0009c1b6c002703850009c0e04002703c90009c004c002b09db000ac1f2c002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3910007c0e34001f09d50007c0e14001f03810007c0f24001f05310007c0e7c001f06ff0007c13fc001f000f0009c097400270013000ac1d5c002b075b000ac250c002b09cb000ac1f2c002b08bd000ac0c34002b058d000ac0054003708d7000dc250400370997000dc1c2400370581000dc2824003703ab000dc0fcc003709c5000dc26140037) (ReplayFast.packedGroup 1 0x7c0014001f026d0007c28fc001f0b510007c18c4001f09d30007c0e2c001f038f0007c1b6c001f0af70007c2afc001f))))
def a11 : List (Nat × Nat) := [(7,0x3880c0)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29806d800a60b9600298318800a613a2002982f6800a613b2002982ee800a60f0a00298002800a60de200298170800a60bb600298311800a604da00298195800a60052002b82f4800ae0756002b8556800ae0a6e002b800b800ae0802002b8309800ae0d7a002b811b800ae04de06488014c0cac00530af70014c0c34005303270014c003c005309d70014c2afc005309d30014c171c005307410014c0014005306f10014c176c005306230014c0a640053026d0014c1a4c005307550014c2ae40053064d0014c0bd409890023855f8008e13a6002380078008e0bb6002384eb8008e0ca60b168010c2d4400430a3f0010c272c004309d30010c0e2c0043038f0010c2afc0043000f0010c172c004306310010c2744004305ed0010c2764004305dd0010c1e14004309c70010c171c004306230010c275c004303910010c0e340043028d0010c05340043044b0010c2b24004300e7025c4004e13a6001381c58004e071e0013855f8004e001e001382e58004e147e001385a88004e0c62001384e88004e0722001381c68004e13aa001381c28004e0702001383088004e0bda001384ec8004e0bba001383c28004e13ae001382e38004e0e82001380028004e0de2001384e38004e0c1e001382ed8004e0c46001381368004e15ee001381e48004e0a6200138009800860d0200218542800860eca0021811f8008604be0021813780086097200218045800860042002382818008e0036002384ed8008e14ba0023800a8008e09fe002383098008e00be00238011800a60a0200298492800a60c52002984de800a6051e0029801a80fa20043023f0010c003c00430abf0010c274c004305c70010c176c004306230010c2a14004309d70010c0a64004307970010c1d04004300050010c1bc40043026d0010c2bdc0043030d0010c2a0c0043040f0010c14dc0043051b0010c2a040bd1001380078004e13ae0013855f8004e13a6001382ed8004e0c46001382e38004e0532001383cb8004e147e001385a88004e13b2001382ee8004e13a2001381c88004e071a001384ea8004e070a001381c08004e0c22001383c28004e138e001383078004e000a001381368004e0c620013857b8004e04ca001381c58004e071e00138009800860a060021800d8008613b60021852f8008614ba0021832980086002a0021827f800860c260021802f80086057e0021816b80086004600218280800860042002984de800a6012200298350800a60dba0029828981f8a004702bf0011c274c0047038b0011c0e3c00470abf0011c003c004705cb0011c28fc00470b510011c18c4004709d10011c17b4004709d90011c1774004707850011c1894004706450011c013400470597029d40086157e002184e980086001e002182e3800860c46002184eb80086105e0021814a82daa003709d3000dc0e2c0037038f000dc2afc0037000f000dc172c00370a3f000dc2d4400370631000dc2744003705ed000dc2764003705dd000dc1e14003709d7000dc0014003706f1000dc176c00370623000dc09b400370af7000dc0e440037038d000dc27540037004f000dc1b8400370071000dc007c003704ff000dc193c0037074f000dc21040037085b000dc09bc003709bb000dc26f40037087d000dc27a4003702c7000dc00d4003706a9000dc022c0037059b000dc19cc003700dd000dc14a40a75001580078005613ae001580028005604da0015855f8005613a6001580c7819a20027028d0009c274c0027038b0009c0e3c00270abf0009c003c002705cb0009c28fc00270b510009c18c4002709d10009c0e440027038d0009c2754002703850009c0e04002706110009c17b4002709d90009c1774002707850009c271c0027060f0009c176c002706230009c275c002700050009c09b400270013000ac184c002b080b000ac0afc002b02d7000ac0054003709bd000dc299c00370841000dc13fc00370091000dc1e94003700d5000dc1b740037051303f140056157e001581c880056071a001584ea80056070a001581c0800560c1e0015830980056057e0015840580056051a001584e9800560716001581c780056001e001582e580056147e001585a8800560c62001584e8800560c22001582f68005613b2001582ee800560f0a001584e38005605c2001582ed800560b8e001583118005613ae001580028005604da0015857b8005610b6001585478005609fe001584dd800560c4a0015832280056009a00158025800560a76001584018005609c6001583d18144a00270af70009c0c34002709d30009c0e2c0027038f0009c2afc0027000f0009c172c00270a3f0009c2d44002706310009c2744002703910009c0e34002709d50009c0e14002703810009c1844002705ed0009c2764002705dd0009c1e14002709d70009c171c002707410009c0014002706f10009c271c0027060f0009c22a4002705db0009c188c0027026d0009c2774002703250009c2cd4002707170009c13fc002709db0009c2b2c00270013000ac26f4002b0035000ac0244002b0479000ac0134002b008b000ac28cc002b053b000ac0eac002b0273000ac180c002b0151000ac1934002b058f000ac0ea4002b005d000ac047407d10013855f8004e13a6001380078004e0c46001385a88004e13ae001380028004e0de2001381368004e0e2e001385658004e0722001381c68004e13b6001382e38004e0e820013859a8004e15ee001381928004e061a001382ed8004e0532001383cb8004e0716001381c78004e0b960013851f8004e0c62001384e88004e13aa001381c28004e0702001383088004e0bda001384ec8004e0bba001383c28004e138e001383078004e137e001384ee8004e0026001584dd8005613fe0015836080056009a0015844c800560bd200158301800560d26001580a8819320027032b0009c2bdc0027030d0009c2afc002709d30009c003c002705db0009c171c002706230009c00140027026d0009c28fc00270b0d0009c070c00270acd0009c10041559) (ReplayFast.packedGroup 3 0x9bd0015c00d4005700230015c2bdc0057030d0015c272c005700db0015c2034005709d30015c0e2c0057038f0015c003c005705cb0015c18c4005709d10015c17b4005709d90015c1774005707850015c0b84005700050015c09b400570b350015c14dc005704ff0015c0e94005708390015c1e94005700910015c022c005702c90015c18640057007f0015c03140057011f036e400a6157e002981c8800a6071a00298007800a613ae002984e9800a60b8e002983a0800a6147e002985a8800a60716002981c7800a6079200298298800a613aa002981c2800a6070200298307800a60c2200298009800a6139600298406800a6004200298340800a60046002984ed800a615ee00298186800a6138e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298318800a613a2002982f6800a613b2002982ee800a60f0a002984eb800a60b8e002983a0800a60bb600298311800a6000a00298136800a60052002b84de800ae0056002d8309800b6057e002d8533800b60f4a002d8420813fa00570abf0015c0e440057038d0015c2754005703850015c0e04005706110015c183c00570b510015c28fc0057) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2181c880086071a002184ea80086070a002181c0800860c1e00218308800860026002184e580086101a00218010800a60d02002984e3800a601b600298007800a60b96) (ReplayFast.packedGroup 0 0x21851f8008616a2002184e9800860716002181c78008607920021829880086157e))))))
def a12 : List (Nat × Nat) := [(9,0x1fe0fc070830013c09c), (10,0x708300132091), (13,0x3fc18007d016807c03a011), (16,0x1fe0fc06002b413c09c), (17,0xf906f030015a091)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d3000dc171c00370741000dc0e1400370381000dc183c00370b51000dc28fc003709c7000dc0b84003705dd000dc176c003709cd000dc27640037038b000dc0e3c003703c9000dc14c40037001b0016c272c005b00db0016c00a4005b06810016c008c005b09db0016c2ac4005b002d0019c184c0067044d0019c1bd40067084b0019c26ec006709bd0019c0b1c006702d30019c023c006700110019c14fc006706610019c0f740067005303cc400b6157e002d81c8800b6071a002d8007800b613ae002d84e9800b60b8e002d83a0800b60046002d84ed800b616a2002d851f800b61396002d806d800b615ee002d8186800b613a2002d84ec800b60bba002d84ea800b60042002d827f800b60b82002d8418800b60bb6002d832c800b605c2002d8454800b60c46002d814c800b6000a002d8136800b613ba002d8592800b6164e002d829b800b61376002d84de800b60bd2002d8163800b6011e002d8008800b6074e002d81ee800b60eda002d82c7800b600a6002d83dc800b60752002d8133800b60d3a002d8046811da002300110016c00dc005b005b0016c1734005b00890041400a616a20029851f800a6138e002984e5800a601b600298007800a613a2002984e9800a6157e002982e5800a60716002981c7800a60c620029828b800a60b9e002981c8800a6071a002984ea800a600420029827f800a613ae00298002800a60de200298170800a60b8e00298311800a6051a00298225800a6106e0029847a800a6137a002984dd800a6011e0029847f800a60dba0029801c800a6117e0029808f800a6025604ee8010c2afc004309d30010c003c004305db0010c275c004306590010c0014004306f10010c188c0043026d0010c2bdc004301cd03a74006e001e001b84eb8006e157e001b84e98006e0bb6001b83118006e0b8e001b814c8006e0f2e001b84558006e0e82001b80028006e0de2001b84e88006e04da001b85a88006e15ee001b851f8006e0716001b81c78006e0792001b82988006e061a001b85488006e00360021834080086150a002183b280086152e0021811f80086121e002180bd800861246002182f4800860a8600218540800860e62002182288008611260738800dc2d4400370a3f000dc006c004309bd0010c2afc004303910010c0e34004309d50010c274c0043000f0010c188c004305db0010c275c004300050010c09b400430a910010c13fc004302690010c2744004309d90010c1774004308ab0010c276c004305270010c1b84004305c70010c0a64004307970010c1d04004306f10010c0e14004303810010c183c004302e10010c0a34004300210014c00a4005b06130016c0afc005b002b0016c26ec005b002d0019c14ec006700dd0019c2884006708d30019c005c0067053f0019c010c0905002d8163800b605ae002d8176800b613a6002d855f800b6001e002d82ef800b60bba002d84e8800b6147e002d85a8800b6137e002d857b800b604ca002d8478800b6010e002d8054800b60772002d834e800b611f205a28015c2bdc0057030d0015c2afc005709d30015c003c005705db0015c275c005706590015c171c005707410015c0014005706f10015c188c005702990015c09b400570a3f0015c0c8c005701cb0015c2a54005706010015c180c005701970015c1fdc005706e50208400a615ee00298186800a6001e002984eb800a6157e002984e9800a60bb600298311800a60b8e0029814c800a60f2e0029832c800a6000a00298136800a6147e00298192800a6030a0029857d800a60bd200298301800a602a200298326800a603c6002982c7800a603f2002981e181cc200430af70010c0c3400430abf0010c0e440043038d0010c003c004308ab0010c276c004309d70010c274c004305db0010c188c004305c70010c0a64004307970010c1964004300050010c09b4004309d50010c0e14004303810010c28fc0043025f0010c17f400430afb0010c0c94004305e90010c180c004301510010c1934004301e30010c163c004301f90010c0f0c0e61001b857b8006e061a001b855f8006e0722001b81c68006e001e001b84558006e13b6001b84eb8006e13a6001b82ed8006e0c46001b82e38006e0532001b83cb8006e0cb2001b83a08006e000a001b83788006e13aa001b81c28006e0702001b83078006e0b96001b81368006e147e001b85a88006e0c62001b81c98006e0716001b81c78006e1096001b841b8006e0656001b85908006e04be001b80c28006e052a001b85268006e1376001b83098006e138a001b815f8006e05da001b82fd8006e076a001b800d8008607560021855680086050e0662800dc0cac00370af7000dc0c3400370abf000dc274c0037000f000dc188c003709d7000dc0a6400370005000dc09b400370755000dc175c003701d500fc4004e001e001384eb8004e157e001384e98004e0b8e001383a08004e000a001383788004e0722001381c68004e13aa001381c28004e0702001383078004e16a20013851f8004e138e001381708004e0b96001382ee8004e0bb6001383118004e13a20013814c8004e04da001383188004e13b20013857b8004e0716001381c78004e0c22001383c28004e0bda001380098006e1396001b82e78006e101a001b806d8006e0042001b82818006e0036002984ed800a60f3a00298427800a60ca6002981e0800a6088600298127800a614d2002980fc800a60052002b84de800ae006a002b8354800ae0cee002b8137800ae052a09008014c2afc005303910014c0e34005309d50014c0e14005303810014c2d4400530a3f0014c272c0053080d0014c003c005309d10014c274c005305cf0014c0e2c0053038f0014c172c005306310014c1844005305ed0014c2764005305dd0014c1e140053060f0014c176c005305c70014c188c005309d70014c00140053026d0014c2bdc0053085b0014c2de4005304ff0014c26ec005308310014c017c005309ff0014c127c005305b90014c19c4005300330014c014c07b9) (ReplayFast.packedGroup 3 0x1383078004e13a6001380078004e0b96001382ed8004e0b8e001383118004e13ae001384e88004e0532001380028004e04da001383188004e15ee001381c58004e071e001381e48004e0a62001383788004e0e82001380098006e0cb2001b80108006e09fe001b800d800a60a060029845e800a613b600298367800a60f3a00298427800a61156002982f4800a6075600298422800a607c2002980c1800a6139600298014800b6003a002d805d800b614d2002d81fd800b60c26002d828b800b60d02002d82b5800b603f2002d8179800b60446002d814a800b603a6002d8366800b611ea04b2800dc2afc00370391000dc0e34003709d5000dc004c00370021000dc13fc0037000f000dc275c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2982e5800a60bba002982e3800a613a200298318800a613ba002984ec800a6051a002980a4800a6088e002985b7800a616e2002985798184a0037000f000dc00140037026d000dc2afc00370391000dc0e34003709d5000dc026c00370af5027f4004e16a20013851f8004e138e0013855f8004e0722001381c68004e13aa001381c28004e0702) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2981c7800a6079200298298800a6147e002982c0800a6157e002981c8800a6071a002984ea800a6070a002981c0800a60c220029800d800a6138e00298007800a60bbe) (ReplayFast.packedGroup 0 0xa616a2002984e9800a60716))))))
def a13 : List (Nat × Nat) := [(8,0x2e80b803e01e00ec06402f010007402200b), (9,0x7f83f018009c), (13,0x6001fc07e01f), (16,0x7f830015e09f), (20,0x1fc0fc070830013c079), (21,0xff07c03401800b7056827c130090)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x797000cc0e2c0033038f000cc172c00330a3f000cc2d4400330631000cc274400330611000cc17b4003309d9000cc177400330785000cc23a40033082d000cc27bc003303ab000cc276c0033027d000cc1cec003300190011c13dc004707a302dc40076157e001d81c880076071a001d84ea80076070a001d81c0800760c22001d84e980076001e001d82e3800760c1e001d851f8007616a2001d84ec800760716001d81c7800760b96001d83188007613a2001d82f6800760bba001d83c2800760c46001d84eb800760026001d811e8007616de001d825c800760096001d82ed800760532001d83cb80076000a001d81368007615ee001d844180076138a001d800e8008e0c260023815f8008e1656002384ed8008e081e002384788008e0ede03a4800ec004c003b0333000ec2bdc003b030d000ec08f4003b000f000ec275c003b0005000ec1bc4003b0abf000ec274c003b05c7000ec1d24003b05db000ec188c003b0299000ec1e5c003b026d000ec23a4003b082d000ec27bc003b0aad000ec196c0eb90013855f8004e0722001381c68004e13aa001381c28004e0702001383078004e13a6001380078004e0b96001382e38004e0c46001384eb8004e13a20013814c8004e000a001381368004e147e001385a88004e0c620013857b8004e0716001381c78004e0792001382988004e138e001381708004e0026001d82c0800760a32001d8011800760a06001d801680076006e001d84ed800760d9e001d8427800761156001d81d5800760306001d84e5800761172001d800e800f60176003d848f8184a006f09d3001bc2afc006f000f001bc177c006f0a3f001bc2d44006f09bf001bc1d0c006f038b001bc0e3c006f09d1001bc0f24006f0531001bc1604006f0617001bc271c006f05db001bc188c006f09d7001bc0014006f026d001bc0e44006f038d001bc2754006f08bd001bc1834006f04ff001bc2714006f0843001bc1de4006f09bb001bc1ae41379002d84e9800b60716002d81c7800b6157e002d8007800b60b96002d851f800b616a2002d8318800b613a2002d81e4800b60a62002d8009800b60b02002d828c800b6138e002d82ef800b60bba002d84ee800b613b2002d81c8800b6071a002d84ea800b6070a002d81c0800b60c22002d83c2800b60036002d8016800de13960037845c800de0b9e00378406827e2005b0b510016c274c005b038b0016c0e3c005b03c90016c14c4005b0a3f0016c004c005b05810016c2afc005b03910016c0e34005b09d50016c0e14005b03810016c1844005b001b0016c2764005b000f0016c1774005b09d10016c1e14005b00230016c140c005b05df0016c26fc005b07430016c185c005b05cb0016c18c4005b05190016c271c005b060f0016c176c005b05c70016c188c005b09d70016c0a64005b00050016c09b4005b0af70016c0994005b07970016c00a4005b06810016c1834005b09db0016c0054005b0a5f0016c184c005b02bf0016c24d4005b004d0016c012c005b006d0016c04dc005b05970016c2134005b053b0016c0a54005b01230016c18ac005b03670016c1404005b028b0016c00b4006f0033001bc13fc006f08b10597400ce001e003384e8800ce000a0033802f819c2005b09d30016c2afc005b000f0016c22a4005b00050016c09b4005b0a3f0016c2d44005b09dd0016c0aec005b0af70016c098c005b02e70016c0ec4005b021f0016c0dcc0fc1002385a88008e13a6002381c58008e071e002381e48008e0a620023851f8008e0026002382c08008e138e0023855f8008e0722002381c68008e13aa002381c28008e0702002383078008e001e002382e38008e13ae002380168008e0e6a002380198008e006e002383408008e0c1a002380118276a006f0b51001bc28fc006f09cb001bc036c006f0abf001bc003c006f09d1001bc274c006f05cf001bc275c006f05c7001bc1cd4006f05df001bc26fc006f0743001bc0e2c006f038f001bc185c006f05cb001bc18c4006f0519001bc0b84006f05db001bc0014006f026d001bc2bdc006f0391001bc0e34006f09d5001bc0e14006f0381001bc280c006f0613001bc2cd4006f04ff001bc1a94006f09bd001bc2c84006f09bb001bc17dc006f08ff001bc15cc006f0117036e400ce13a60033855f800ce001e003382ef800ce147e003385a8800ce137e003383a1800ce0716003381c7800ce13a2003381e4800ce0a62003382c0800ce0c2e003384e3800ce05c2003382ed800ce0b8e00338311800ce13ae00338002800ce04da00338318800ce0db6003381c8800ce071a003384ea800ce070a003381c0800ce153600338306800ce1432003384e2800ce088e0033856a800ce143600338309800ce057e00338019800de13760037835c800de0bf6003784de800de0dba003783bc800de022e0037806a800de0bee05728019c274c00670abf0019c0b840067000f0019c281c006702d70019c177c00670a3f0019c2d44006709bf0019c1d0c0067038b0019c0e3c006709d10019c185c006705cb0019c18c4006705190019c176c006705c70019c188c006709d70019c00140067026d0019c276400670af70019c0e440067038d0019c275400670b210019c210c006709bd0019c13fc006701190019c14b4006700930019c2a64006701350019c04cc0067053f0447400b613a6002d81c5800b6071e002d855f800b6001e002d82e5800b6147e002d85a8800b60c62002d84e8800b60792002d8298800b60026002d82c0800b60a32002d84e3800b60bbe002d82ee800b613ba002d84ec800b60722002d81c6800b613aa002d81c2800b60702002d8308800b60f0a002d800d800b6005a003384e5800ce1172003382e7800ce101a09f88016c2afc005b09d30016c003c005b05db0016c171c005b06230016c275c005b02990016c0014005b026d0016c2d44005b0af70016c0e44005b038d0016c28fc005b038b0016c0e3c005b03c90016c14c4005b00290016c1a04005b060d0016c2a0c13b5) (ReplayFast.packedGroup 3 0x4b000cc01b400330079000cc022c0033001d000cc140c003300190011c184c004702bf0011c29ec004704ff0011c20c40047005f0011c00cc004700230016c26ec005b0a010016c231c005b08030016c0154005b028b0016c0e94005b02790016c0ec4005b02210016c1fcc11b5002380078008e13ae002380028008e0de20023855f8008e13a6002383118008e16a20023851f8008e11ce002383148008e137a002381478008e006a03e8800cc2afc00330391000cc0e34003309d5000cc0e1400330381000cc183c0033001d000cc140c003302dd000cc274c0033000f000cc171c00330013000cc188c003309d7000cc214c0033026f000cc08f400330b6f000cc1d24003305db000cc0a640033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x299000cc1e5c0033038b000cc0e3c003305cb000cc28fc00330b51000cc18c4003309d1000cc0e440033038d000cc275400330385000cc0e0400330611000cc17b4003309d9000cc177400330785000cc004c0033060f000cc22a400330005000cc2774003302bb000cc2bdc003306f1000cc08f400330853000cc2dbc003304b9000cc09bc0033) (ReplayFast.packedGroup 1 0x33000f000cc275c00330abf000cc274c003305c7000cc1d24003305db000cc188c0033))))
def a14 : List (Nat × Nat) := [(9,0x3f018009c), (12,0xff070830013c09c), (25,0x9703000dc03e01780b404c01f), (27,0x1fc0fc06002b013e011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d0011c276c004708bd0011c13fc004708410011c216c004709bb0011c26f4004706c10011c0b1c00470aeb0011c01240047008b0011c29840047053b0011c14a40b35001d855f800760722001d81c68007613aa001d81c2800760032001d8281800760702001d85a880076147e001d800a800761396001d8406800760c22001d83078007613a6001d8007800760b96001d82ed800760b8e001d83118007613ae001d84e8800760532001d80028007604da001d83188007613b2001d857b800760716001d81c7800760f3a001d8427800760ca6001d80e0800760886001d84508007601ca001d80738007616f6001d8532800760a02001d85bc826f200330abf000cc0e440033038d000cc275400330385000cc0e0400330b51000cc28fc00330015000cc272c0033080d000cc003c003309d1000cc274c003305cf000cc0e2c0033038f000cc172c00330631000cc1844003305ed000cc2764003305dd000cc1e1400330013000cc177c003305c7000cc188c00330005000cc09b4003309bf000cc1d0c003306db000cc277400330af7000cc0f2400330531000cc220c003309c5000cc0064003b0581000ec2824003b0617000ec006c003b096704b7400660026001981998006615ee001981868006604d20019855f800660722001981c68006613aa001981c2800660702001985a880066147e0019800a80066139600198406800660c220019830780066001e001980028006604da0019800c80076003a00238011800b6166204fe8011c2afc004709d30011c003c004705c70011c28fc00470b510011c27640047038b0011c0e3c004705cb0011c18c4004709d10011c17b4004705dd0011c0e440047038d0011c1e14004706230011c275c004700e70011c12e4004707410011c0014004706f10011c272c004705cf0011c176c0047026d0011c2bdc004709d50011c20c40047085d0011c1aec004708390011c09bc004705010011c226c1379001d855f800760722001d81c6800760026001d800c8007613b6001d85a880076147e001d84e98007615ee001d80028007604da001d8007800760c46001d844180076138a001d84ea80076070a001d81c080076002a001d84e580076101a001d84e8800760b9e001d81c580076071e001d82e5800760c62001d8308800760bda001d8307800760b8e001d81d68007610fe001d814a8007601a2001d83df8007606d2001d81d58007604fa001d806980076044e001d81d780076045e03f8800cc003c003309d7000cc2afc003309d3000cc171c00330741000cc0014003306f1000cc176c00330653058a4005613a6001581c580056071e0015855f80056001e001582e580056147e001585a8800560c62001584e8800560722001581c68005613aa001581c280056070200158308800560bda001584ec800560bba001583c280056002600158307800560bbe001582ed800560b8e001583118005613ae0015814c80056000a001584df800560e86001584ee80056079200158298800560f2e0015800c800560b020015830b8005600360015800e800560a060015816e80056004600158016800560c260015800a800f613b6003d8370800f6117a003d800f800f612ce003d827f800f6007a0043814a8010e0486004384b782712007b0abf001ec0e44007b038d001ec2754007b0385001ec0e04007b002d001ec184c007b0015001ec276c007b000f001ec275c007b09d3001ec171c007b0749001ec176c007b0623001ec0a64007b0797001ec0e2c007b038f001ec172c007b0a3f001ec2d44007b0631001ec2744007b05ed001ec004c007b060f001ec27bc007b09f1001ec09f4007b073b001ec26ec007b0a1d027b400b60036002d8007800b613ae002d855f800b613a6002d82e3800b60e92002d851f800b616a2002d84ec800b60bba002d84e8800b60f0a002d8009800b60722002d81c6800b613aa002d81c2800b60702002d8307800b60b96002d8318800b615ee002d81c5800b6071e002d81e4800b60a62002d849a800b60096002d8016800f60d02003d81ad800f60486003d8496800f60c8e003d84dd800f6118e03a48016c28fc005b0b510016c18c4005b09d90016c274c005b0abf0016c003c005b05dd0016c172c005b038b0016c0e3c005b09d10016c1e14005b001b0016c24d4005b01370016c0134005b02bf0016c177c005b09bf0016c1d0c005b06170016c17b4005b05c70016c2774005b0af30016c0b5c005b010d0016c0d9c005b049d0016c1b74005b051303f14008e157e002384e98008e001e002382ed8008e0b8e002383118008e000a0023857b8008e04ca002381c88008e071a002380278008e14be09da800ec2afc003b0391000ec0e34003b09d5000ec0e14003b0381000ec1844003b0b51000ec274c003b038b000ec0e3c003b03c9000ec14c4003b0a3f000ec0064003b0581000ec006c003b000f000ec275c003b05db000ec188c003b05c7000ec0a64003b0797000ec2764003b05dd000ec2744003b0785000ec004c003b060f000ec177c003b05cb000ec0014003b026d000ec18c4003b09dd000ec2bdc003b0883000ec2714003b001d0011c008c005b06130016c0afc005b0b2b0016c2bcc005b09350016c276c005b040f0016c0a54005b004b0016c23c4005b076f01d24008e157e002381c88008e071a002384ea8008e070a002381c08008e0c1e0023800e8008e16a20023851f8008e13a6002380098008e15ee002380028008e04da002380078008e0c46002384418008e138a002381998008e061a0023800d8008e0bbe002384df8008e0e86002381c58008e071e002384e88008e0c2e002384eb8008e0b8e002383a48008e0bb60023814c8008e0f2e002382e58008e0c62002382f68008e13b2002382ee8008e0f0a002384ee8008e0e2e002384ed8008e0dc2002384b38008e12de0023814a8008e136e002384748008e0bd2002385568008e02b20023840281d72003b000f000ec2afc003b0391000ec0e34003b004f000ec204413b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa3f0011c2d44004706310011c003c004709d30011c0054004709cb0011c275c004700130011c171c004706230011c00740047026f0011c1dac004709c50011c0e440047038d0011c2754004703850011c0e040047080d0011c2744004700050011c1bc4004707410011c1a8c004702950011c2284004700e70011c18440047060f0011c172c004705db0011c0a640047026d0011c2bdc004702650011c0e2c0047038f0011c1e740047084f0011c194c00470a550011c2dec004704430011c20e4004705010011c2de41379001d855f800760722001d81c68007613aa001d81c2800760702001d8307800760032001d82818007605ba001d85a880076147e001d800a800761396001d84e9800760716001d81c780076001e001d82e5800760c62001d84e8800760c22001d82f68007613b2001d82ee800760f0a001d8009800760b8e001d83118007613ae001d814c80076000a001d81368007615ee001d81e4800760a62001d800e8008e0d02002385598008e126e002383098008e08860023835e8008e109e0023800f8276a003b0abf000ec0e44003b038d000ec2754003b0385000ec0064003b0503000ec0e04003b0b51000ec28fc003b0015000ec272c003b080d000ec003c003b09d1000ec274c003b05cf000ec0e2c003b038f000ec172c003b0631000ec1844003b05ed000ec2764003b05dd000ec1e14003b060f000ec176c003b0623000ec275c003b0005000ec09b4003b09bf000ec2774003b) (ReplayFast.packedGroup 0 0x11c2afc0047))))
def a15 : List (Nat × Nat) := [(10,0x70830013c09c), (12,0x6002b413c09c), (14,0xff060027813803e), (17,0xff0600278138091)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9db001ec22f4007b0883001ec2714007b003d0021c184c0087044d0021c0334008706f50021c212c008709bb0021c26f4008700430022c0b1c008b00450026c01dc009b068b0026c1a24009b03dd0026c1b74009b008f04864010e05ae0043815f8010e001e004384e88010e147e004385a88010e13b20043855f8010e13a6004384788010e08de0043829d8010e1442053e801ec004c007b0abf001ec0e44007b038d001ec2754007b0015001ec0084007b04ff001ec0014007b0a3f001ec00b4007b09db001ec22f4007b0333001ec2bdc007b030d001ec003c007b09d7001ec1bc4007b09d3001ec176c007b0659001ec171c007b0735001ec0a64007b026d001ec0c94007b0033001ec0dc4007b0159001ec2ab4007b05d3001ec1d74007b01df0549400ce15ee00338192800ce13a60033855f800ce000a00338136800ce001e00338311800ce110600338199800ce061a003382ed800ce147e003382f4800ce0c0600338113800ce0cf2003380a8800ce07fe0033817d81932005b000f0016c2744005b09d30016c2afc005b05cb0016c0e2c005b038f0016c28fc005b0b510016c18c4005b001d0016c272c005b05170016c173c005b00190016c275c005b00050016c1bc4005b05db0016c0054005b06590016c171c005b07350016c004c005b03910016c0e34005b09d50016c0e14005b03810016c183c005b06230016c0a64005b026d0016c0e4c005b0af70016c2c54005b06cf0016c1e74005b084f0016c140c005b05e90016c0eac005b08450016c060c005b00d90016c29a4005b06130016c07e4005b08b30016c0744005b00e50016c0ed4005b00c701b440076157e001d81c880076071a001d84ea80076002a001d80108007609fe001d80078007613ae001d8002800760de2001d84e9800760bb6001d832c800760b8e001d839a800760026001d8311800760532001d81368007615ee001d851f800761156001d83cb80076047a001d84ed80076106e001d845e80076061a001d819980076003a002d82f4800b6155a002d854981d72003b0333000ec2bdc003b030d000ec0014003b026d000ec0834003b0227000ec19e4003b03ff000ec1744003b02fb025a40066002a0019800980066157e001984e980066001e001982e3800660c46001984eb800660532001980028006604da001985a88006615ee001981c880066071a001984ea80066070a001981c080066147e0019812f8006616fa0019842780066156209ca800ac004c002b0abf000ac0e44002b038d000ac2754002b0385000ac0e04002b060f000ac274c002b000f000ac177c002b05cb000ac1774002b09d1000ac0014002b0a3f000ac2d44002b09bf000ac1d0c002b0631000ac2764002b038b000ac0e3c002b03c9000ac14c4002b0611000ac1e14002b05ed000ac0054003309cb000cc173c0033080d000cc0064003b0503000ec0b74003b001d0016c1604005b06170016c006c005b09670016c008c005b06810016c00b4006709db0019c22f40067001f0019c2b44006704ff0019c120c00670033001ec0a54007b0003001ec184c007b02bf001ec24d4007b053f001ec01340b3d0003855f8000e13a6000380078000e0bb6000380028000e04da000384eb8000e0c9e0003857b8000e0c460003839b8000e0e9e000381ad8000e0bba000382e38000e147e000385a88000e13b2000381c88000e0fce000381d28000e0bd200038001800f61242003d81be800f608aa003d80c880dea005b00130016c28fc005b0b510016c274c005b038b0016c0e3c005b03c90016c14c4005b00150016c272c005b001d0016c1604005b0abf0016c0e44005b038d0016c2754005b03850016c0e04005b06110016c006c005b000f0016c2744005b080d0016c172c005b06310016c17b4005b09d90016c1774005b07850016c173c005b05df0016c26fc005b07430016c185c005b09670016c008c005b06810016c0d6c005b05db0016c171c005b06230016c275c005b02990016c0014005b026d0016c2bdc005b02650016c1e74005b084f0016c194c005b03c10016c110c005b002d001ec13fc007b0a55001ec00cc007b0295001ec1f9c007b05e9001ec2484007b01f1001ec07bc007b0463022a400ce147e003385a8800ce13a6003381c5800ce071e003381e4800ce0a620033800a800ce13960033800e800ce0b020033855f800ce0722003381c6800ce13aa003381c2800ce070200338308800ce003600338007800ce13a200338406800ce0b9600338318800ce0bda003384ec800ce0bba003383c2800ce0b9e003382ef800ce137e003383a1800ce0c2e003384b3800ce004600338340800ce002600338307800ce0bb600338311800ce13ae0033844a800ce12be00338280800ce112e09bc8016c2bdc005b00150016c003c005b09d70016c0a64005b0abf0016c274c005b05c70016c0014005b026d0016c188c005b084f0016c110c005b03250016c176c005b06530016c0e44005b038d0016c2754005b03850016c0e04005b0b510016c28fc005b09cb0016c2034005b079d0016c0f04005b016b0016c0e2c005b038f0016c0f24005b05310016c0074005b05810016c1844005b001b0016c2744005b05cb0016c18c4005b05ed0016c2764005b05dd0016c1e14005b05cf0016c177c005b09bf0016c1d0c005b06170016c259c005b00230016c1a04005b049f0016c0064005b05030016c004c005b060f0016c00cc005b085d0016c098c005b08870016c1014005b06cd0016c0a54005b03190016c088c005b072f0016c17a4005b01ef031f4008e13a60023855f8008e001e002382ef8008e0b96002382e38008e13a20023851f8008e16a2002383188008e13ba002381c58008e071e002380a5825ba003b0019000ec2afc003b09d3000ec003c003b05db000ec188c003b09d7000ec0014003b026d000ec2bdc003b0391000ec0e34003b09d5000ec28fc003b06f1000ec00740047026f0011c008c005b09db0016c22f4005b04ff0016c193c0e9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5cb000ec28fc003b0b51000ec18c4003b09d1000ec0f24003b0531000ec0064003b0581000ec1464003b0015000ec004c003b0391000ec0e34003b09d5000ec0e14003b0381000ec183c003b05c7000ec188c003b09d7000ec0a64003b0005000ec09b4003b06db000ec2bdc003b06cf000ec213c003b08ab000ec17a4003b03ab000ec097c003b0183000ec272c003b00d9000ec02ec003b0613000ec0074005b05030016c179c005b08b30016c0a54005b0a090016c0394005b035b0016c0da4005b0279026740076001e001d84e88007616a2001d851f80076002a001d8455800761396001d855f8007613a6001d81c580076000a001d8367800760756001d805d8007613ae001d814c800760b8e001d8136800760c46001d857b80076109e001d812f800760bb6001d83ce80076071e001d82e5800760c62001d81e4800760a62001d800c800760b02001d828c800760cb2001d839a800760026001d81c880076071a001d84ea80076070a001d81c0800760c1e001d836d800761106001d858a80076150e001d84e2800761412001d83d6800760e6e001d82fb8007602820022800cc005400330013000cc2afc00330391000cc0e34003309d5000cc0e1400330381000cc183c003309d3000cc003c003305dd000cc176c003305c7000cc188c003309d7000cc00140033026d000cc28fc00330b51000cc18c4003309d9000cc2bdc00330021000cc13fc00330019000ec0074005b09cb0016c00b4007b) (ReplayFast.packedGroup 0 0xec274c003b038b000ec0e3c003b0abf000ec003c003b))))
def a16 : List (Nat × Nat) := [(1,0x2000fe07e83e41800af04f0264022009), (10,0x30013c09c), (12,0x3fc18009c), (14,0x300138091), (17,0x2fc0c003f81e40c203e), (25,0xfd064030015a099)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5810019c185c006705cb0019c18c4006705190019c0e14006703810019c183c006709dd0019c21e4006701410448400be157e002f81c8800be071a002f800e800be16a2002f851f800be005a002f84e5800be1552002f84e9800be001e002f82ed800be000a002f8136800be13ae002f800a800be0cb2002f857b800be0c46002f84ea800be13b6002f800b800be117a002f827f800be0e6e002f83a7800be04de002f81c5800be071e002f81e4800be0a62002f800c800be0b02002f84e8800be0c62002f80a5800be0046002f80a082282005b00050016c09b4005b0abf0016c274c005b000f0016c188c005b03910016c0e34005b09d50016c0074005b09db0016c28fc005b00170016c22f4005b04ff0016c275c005b0af70016c176c005b00150016c1de4005b09150016c1cdc005b00130016c171c005b02990016c2d44005b038b0016c0e3c005b03c90016c14c4005b07970016c190c005b002d0017c1a04005f03270017c0d6c005f02430017c1e7c005f05c30017c191c005f07330017c1cc4005f066702f4400b6157e002d81c8800b6071a002d84ea800b6070a002d81c0800b60c1e002d8017800b60c26002d815f800b6005a00338007800ce13ae00338002800ce04da003384e9800ce0c460033800e800ce13b60033851f800ce002e0033845e800ce09fe0033857b800ce0bb60033800a800ce0ef20033848a800ce0e6e003382e3800ce0532003383cb800ce0c8600338281800ce13a2003385a8800ce13b2003382ee800ce0a4e00338370800ce0e6a00338009800ce00660043814a8010e007a004381d28010e03a2004380eb8010e0e760450801ec002c007b08f1001ec00c40b3500338146800ce16a20033851f800ce002a00338002800ce04da0033855f800ce13a600338007800ce0c46003382ed800ce13ae003381c8800ce071a003384ea800ce003a003384ed800ce002e0033845e800ce09fe00338421800ce1376003381c2800ce070200338309800ce05a6003383bc800ce137a00338163800ce0cb20033857b800ce0e6e003383a7800ce04de003382ef800ce137e003383a1800ce0716003381c7800ce13a2003381e4800ce0a620033800c800ce0b020033830b800ce0b9600338318800ce0a3200338307800ce0bba003382e3800ce139a0033836d800ce13ba003384b7800ce0f160033809a800ce0d1606608017c003c005f09d70017c2afc005f09d30017c176c005f06230017c171c005f02990017c1e5c005f0b510017c28fc005f00150017c0014005f026d0017c0e44005f038d0017c2754005f001d0017c276c005f00170017c22f4005f04ff0017c210c005f09bb0017c1de4005f09bd0017c0b1c005f06590017c2bdc005f07370017c1d3c005f026f0017c0e14005f05030017c177c005f09bf0017c1d0c005f038b0017c0e3c005f09d10017c0f24005f05310017c0064005f05810017c185c005f05cb0017c18c4005f05190017c1cd4005f00130017c0a44005f03810017c183c005f05dd0017c0e4c005f06db0017c2774005f09d90017c0614005f0a1b0017c1e84005f08570017c1444005f02950017c0b54005f05490017c25bc005f078b0017c04fc005f002f0019c298407b9002d8007800b613ae002d855f800b613a6002d82ed800b60c46002d82e3800b60532002d83cb800b616a2002d851f800b6002a002d8002800b604da002d81c8800b6071a002d84ea800b6003a002d84ed800b6002e002d845e800b609fe002d8421800b61376002d83bc800b6137a002d8163800b60cb2002d857b800b60e6e002d83a7800b604de002d81c2800b60a06002d81c5800b6071e002d81e4800b60a62002d800c800b60b02002d839a800b60026002d8148800b60702002d8307800b60bbe002d82e5800b60bba002d84e8800b60c62002d836d800b613ba002d84ec800b604be002d856d800b610ae002d84b7800b605aa002d8081800b6027a002d809f800b609da002d853080f72002f0b51000bc274c002f038b000bc0e3c002f03c9000bc14c4002f0a3f000bc0064002f0581000bc0054002f0013000bc2afc002f000f000bc176c002f05c7000bc188c002f09d7000bc2744002f0005000bc09b4002f0631000bc1b6c002f0af7000bc0e44002f038d000bc2754002f0883000bc2714002f002d000bc005c006709cb0019c2824006708a10019c0504006700230019c09bc006708810019c13fc006705f70019c024c00670b2104de4005e16a20017851f8005e13a6001780098005e15ee0017855f8005e000a001781368005e001e001783118005e1106001784e28005e0666001781868005e13a2001784ec8005e0bba001781c88005e071a0017800e8005e13b6001782938005e0dc2001782ed8005e13ae0017800a8005e0cb2001782e38005e0e6a001784ea8005e070a001781c08005e0c1e0017814c8005e0f2e001780198005e0c260017816b8005e007a001781398005e06e20017829d8005e155a0017800b8010e0eba004385498010e1692004381a78010e06fa004383178010e0002004381918010e0dfa00438013826ea007b0abf001ec0e44007b038d001ec2754007b0385001ec0e04007b060f001ec0afc007b002d001ec2d44007b0a3f001ec274c007b0013001ec2bdc007b0005001ec09b4007b000f001ec188c007b0883001ec2714007b0333001ec0c34007b09d1001ec2764007b05dd001ec0074007b09db001ec149c007b06e1001ec0e94007b05e9001ec002c007b08f1001ec089c007b0031001ec0ffc007b024f0241400ce001e003384eb800ce157e003384e9800ce0bb600338311800ce0b8e0033814c800ce0f2e0033800a800ce0e6a00338009800ce0d8a00328016c274c005b00130016c2bdc005b0abf0016c0014005b026d0016c003c005b06230016c220c005b03910016c0e34005b001d0016c276c005b00150016c275c005b0b510016c2754005b03850016c0e04005b0a3f0016c097c005b0ab10016c17f4005b09cb0016c2bec0065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5db001cc005400730005001cc09b400730391001cc0e34007309d5001cc0074007309db001cc005c007308bd001cc13fc00730779001cc26f400730843001cc26ec00730659001cc2bdc00730737001cc1d3c0073026f001cc0e1400730503001cc177c007309bf001cc1d0c0073038b001cc0e3c007309d1001cc0f2400730531001cc006400730581001cc185c007305cb001cc18c400730519001cc0e040073060f001cc0d9c00730551001cc0424007306dd001cc1b1c007300390022c034c008b077f0022c02b409a9004380198010e052a004380098010e147e004385a88010e13a6004381c58010e071e004381e48010e0a62004380178010e0d02004381ad8010e15ee004381938010e005a004380028010e04da0043855f8010e001e004383118010e0722004381c68010e13aa0043800e8010e13b60043800b8010e117a0043827f8010e13ae004382ed8010e002a004383bc8010e122a004382e38010e0e6a0043814c8010e0e96004385828010e0f3e07328019c2afc006703910019c0e340067001d0019c2d4400670a3f0019c00b4006709cb0019c2aa4006709d30019c003c006706230019c275c006705db0019c0054006700050019c09b4006709d50019c276c006700170019c22f4006704ff0019c1de4006709bd0019c196400670af70019c1cdc0067074f0019c09bc006709d10019c1b84006705df0019c26fc006707430019c0e2c0067038f0019c0f24006705310019c00640067) (ReplayFast.packedGroup 1 0x1cc2d4400730a3f001cc00b4007309cb001cc2afc007309d3001cc003c00730623001cc275c0073))))
def a17 : List (Nat × Nat) := [(11,0x30015a09c), (22,0x38418009c), (23,0x300138079), (25,0x300138080), (28,0xbf030013807a), (30,0x79028012405a02000c805002200e), (33,0x68033418009c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x265000ac0e44002b038d000ac2754002b0a3f000ac2944002b0797000ac1d24002b09db000ac005c002b0015000cc1964003308ad000cc060400330825000cc1bc400330021000cc1bd4003304ff000cc24c4003308bd000cc07e40033030d000cc0cc4003306e3000cc175c0033064d000cc17a400330b49000cc1cc400330355000cc0d6407f90015855f800560722001581c680056001e0015857b8005604ca001580028005604da001580098005614a2001584ed8005616a20015851f8005613a6001581c580056071e001581e4800560a620015800a8006600520019830681a02002b09d3000ac0e2c002b038f000ac2afc002b000f000ac172c002b0a3f000ac2d44002b0631000ac2744002b0391000ac0e34002b09d5000ac0e14002b0381000ac1844002b05ed000ac005c002b0613000ac0054003309d9000cc177400330af7000cc099400330005000cc09b400330013000cc2944003309db000cc149c003306e1000cc176c00330623000cc275c003306f1000cc0064005b05030016c22f4005b04ff0016c193c005b074f0016c2104005b085b0016c09bc005b09bb0016c26f4005b09350016c1b7c005b02c70016c022c005b052b0016c14fc005b003b033940066001e001984eb80066000a0019837880066002e0019800a80066157e001984e9800660b8e001983a48006615ee001981328006604da001980098006614a2001983118006616a20019851f800660716001981c78006607920019829880066061a0019800c800b6005a002f8019800be1546002f8017800e6124606808019c004c006703310019c003c006709d70019c00140067026d0019c2bdc00670abf0019c274c00670a8d04ba400be157e002f81c8800be071a002f84ea800be070a002f81c0800be0c22002f8309800be0026002f84e9800be001e002f82ee800be0c46002f84e8800be000a002f8136800be147e002f85a8800be0c62002f84ec800be15ee002f81c5800be071e002f827f800be1546002f84dd800be13fe002f8574800be0dbe001c8016c004c005b03310016c2bdc005b030d0016c003c005b09d70016c2afc005b09d30016c171c005b07490016c176c005b06230016c0a64005b07970016c22a4005b00050016c09b4005b0a3f0016c2d44005b09dd0016c0aec005b06c70016c0ec4005b02850016c2a4c005b0b490016c13d4005b02fd03264007600aa001d80828178200330013000cc0cc400330af7000cc0c3400330abf000cc0e440033038d000cc275400330385000cc0e0400330611000cc005c00330613000cc00540033000f000cc274400330a3f000cc2d44003309d9000cc274c003305dd000cc099400330005000cc09b400330a51000cc276c00330527000cc275c003305c7000cc1d24003305db000cc188c00330299000cc1e5c003309c7000cc22a4003309dd000cc0e94003305e9000cc002c0033020f000cc2a2c00330165000cc19e4003305d7000cc13fc0033043b000cc099c00330357000cc20c400330287000cc1d14003303a9000cc150c003309c5000cc12bc003300cf000cc0064003b026f000ec27fc003b0091000ec1404003b09bd000ec0c8c003b050d000ec2a24003b06d503014006613a6001981c580066071e0019855f80066001e001982e580066147e001985a8800660c62001984e8800660bda001982ee8006613b20019849a800660fa60019836e80066015a0019808d81342002f0abf000bc0e44002f038d000bc003c002f0af7000bc0994002f0005000bc09b4002f0013000bc2944002f09db000bc275c002f09d3000bc171c002f0749000bc176c002f0623000bc0a64002f0797000bc2754002f0a3f000bc0c94002f0303000bc253c002f018b000bc2794002f0829000bc22f4002f0377000bc246c002f04ff000bc1bc4002f0151000bc216c002f0465000bc245409d10015855f800560722001581c680056001e0015857b8005604ca001580028005604da001580098005614a2001584ed8005613ae001584e9800560b8e001583a4800560bb600158311800560532001583cb8005613aa0015851f8005604be0015800a8005e0db20017832c8005e115a001784128005e0de2001780108005e0dea0017827f8005e12620017845e8005e03f2001781868005e0662001783718005e0bae001783268005e0bd2001785a48005e0e62001781aa8005e06b203fc800ac097c002b0abf000ac0e44002b038d000ac003c002b0af7000ac0994002b0005000ac09b4002b0013000ac2944002b09db000ac275c002b09d3000ac171c002b0749000ac176c002b0623000ac0a64002b0797000ac2754002b0385000ac0e04002b0a3f000ac0c94002b0303000ac253c002b09e5000ac20a4002b08bd000ac0ddc002b091b000ac13fc002b06f1000ac2bbc002b0151000ac2454002b04e902324004e157e001384e98004e001e001382ed8004e0b8e001383118004e13ae0013814c8004e000a001381368004e16a20013857b8004e0722001381c68004e13aa0013851f8004e0716001381c78004e0792001382988004e00260015800a8005e0e6a0017800c8005e003a001784ed8005e002e002d845e800b609fe002d8421800b60ef2002d848a800b6005e002d8340800b606b6002d8019800b6052a002d8016800e615be00398267800e603ba074a8016c00cc005b02950016c2afc005b03910016c0e34005b001d0016c2d44005b0a3f0016c00b4007309cb001cc2aa400730015001cc00140073026d001cc274c0073000f001cc188c007305db001cc275c007309d5001cc276c00730017001cc22f4007304ff001cc210c007309bb001cc1de4007309bd001cc0b1c00730659001cc2bdc00730737001cc1d3c0073026f001cc0e1400730503001cc007c007309d1001cc1b8400730013001cc0e040073060f001cc177400730299001cc2764007303a5001cc17a400730043001cc07ac007301e9001cc0fe40073028f001cc00e4008b01310022c04fc008b03f50022c29840a51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1781868005e154e0017800b800a60bd20029829b800a6003200298504800a60b020029800d827e200330abf000cc274c0033000f000cc005c003305e9000cc004c003305c7000cc188c003309d7000cc0a6400330005000cc09b400330af7000cc28fc003306f1000cc1d0400330b37000cc2cd400330aa305524005e0026001781988005e15ee001781868005e0606001781928005e157e001784e98005e001e001782ed8005e0532001780028005e04da001780b28005e0cf2001781ff8005e0e8a001780f68005e098a0017834b8005e02a20017818081932002b0013000ac2afc002b09d3000ac003c002b05db000ac171c002b0623000ac275c002b0299000ac0014002b026d000ac2bdc002b) (ReplayFast.packedGroup 2 0x17851f8005e16a2001784ec8005e13a60017855f8005e001e001782ee8005e13a2001781c88005e071a001784ea8005e070a001781c08005e0c22001783c28005e0b96001781c58005e071e001783188005e002a001784e58005e0a2e001782e78005e138e001782ef8005e000a001781368005e0db6001784ee8005e15ee001781e48005e0a62))))
def a18 : List (Nat × Nat) := [(9,0x18009c), (10,0x3f01c20c0), (11,0xfc06002b413c099), (12,0xff06002b413c099), (14,0x9b02d80f206701f00dc05e016)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2185318008615ee002182ed8008613ae0021832c800860e6a0021801480086169a00218555800860c26002184e8800860b96002181c580086071e00218318800860a2e002182e780086138e002182ef800860532002181e4800860de200218010800de1576003784e2800de089600378176800de029a0037816b800de114200378066800de106e0037847a800de095200378096800de137a003784dd800de11ee09de8019c2d4400670a3f0019c0054006709cb0019c2afc006709d30019c003c006705c70019c188c006703910019c0e34006709d50019c0e14006703810019c004c0067025b0019c00140067026d0019c005c0067025d0019c298c00670af70019c176c006709d70019c1964006707350019c00a400670b4d0019c2aac006706130019c0cc40067030d0019c276c006709d10019c172c0067038b0019c0e3c006706310019c145c006709c70019c0e94006705e90019c032c0067000b0019c05940067063d0019c0ffc006700e30019c0454006702870019c1d140067044f0019c0fdc006705430019c27140067014d0019c0b5c006708f10019c1294006702cb0019c1ec40e250029855f800a60722002981c6800a613a600298007800a60b8e00298311800a613aa002981c2800a6070200298009800a604b600298002800a604da0029800b800a604ba00298531800a613b60029851f800a6006e0029845e800a6004204fe800bc003c002f09d1000bc274c002f0abf000bc172c002f038b000bc0e3c002f0a3f000bc2d44002f0631000bc0054002f09cb000bc145c002f09c7000bc0014002f0391000bc0e34002f09d5000bc0e14002f03c9000bc14c4002f0029000bc005c00670033001dc140c0077003b0022c0e94008b053b0022c18d4008b00d70022c03d4008b06810022c010c008b09db0022c22f4008b04ff0022c1834008b00050022c007c008b0abf0022c0e44008b038d0022c2754008b03850022c0e04008b06130022c00a4008b0a3f0022c2d44008b09d90022c274c008b000f0022c1774008b09d10022c1844008b07850022c172c008b038b0022c0e3c008b06310022c145c008b05cf0022c176c008b06230022c275c008b026d0022c2104008b085b0022c26ec008b09ed0022c1b7c008b09fb0022c14ac008b00b50022c14fc008b00ab02424010e157e004384e98010e001e004382ed8010e0b8e004383118010e13ae0043814c8010e000a004381368010e15ee004383ce8010e02ae0a04801dc2afc00770391001dc0e34007709d5001dc0e1400770033001dc140c00770381001dc005c00770613001dc2d4400770a3f001dc0054007709cb001dc00a4007709d9001dc274c0077000f001dc1774007709d1001dc184400770785001dc173c007709c7001dc238c007700cb001dc038c007700e1001dc00e4007709db001dc002c0b350039855f800e60722003981c6800e613aa003981c2800e6070200398309800e616a20039851f800e6139600398014800e60c22003984e9800e6001e003982ee800e60bb6003982e3800e60c46003984eb800e6053200398002800e604da003984ec800e615ee003983ce800e6140a00398125800e6029e00398227800e6004a037c8019c2afc006703910019c0e34006709d50019c0e14006703810019c005c006706130019c2d4400670a3f0019c0054006709cb0019c00a4006709d90019c274c0067000f0019c1774006709d10019c1844006707850019c271c006700130019c172c006705db0019c171c006706230019c275c006700050019c09b4006706310019c0e2c0067038f0019c1b6c00670af70019c0f24006705310019c00bc006709350019c00cc007300e7001cc0a4c007306f1001cc1d0400730b37001cc2b24007308e3001cc0a540073014d001cc0e9400730681001cc1b44007308fb001cc25e400730aa3022c400be0026002f8198800be15ee002f8186800be157e002f81c8800be071a002f84ea800be070a002f81c0800be0c22002f84e9800be001e002f82ed800be0b8e002f8311800be13ae002f8002800be04da002f85a8800be147e002f8137800be0036002f8440800be1372002f827f800be13fe002f8378800be0e82002f8048800be0a02002f84de800be11360656800bc2d44002f0a3f000bc0054002f09cb000bc00a4002f0abf000bc0e44002f038d000bc2754002f0385000bc0e04002f0611000bc003c002f09d1000bc274c002f05cf000bc271c002f0013000bc172c002f05dd000bc176c002f0623000bc275c002f0005000bc09b4002f0631000bc2764002f0af7000bc0e2c002f038f000bc0f24002f0531000bc005c005f05030017c00b4005f09db0017c22f4005f001f0017c13fc005f07370017c193c005f074f0017c09bc005f00330017c2104005f09bb0017c27ec005f00490017c039c005f002f001cc0fd400730ac9001cc0e940073024b001cc0a540073014d001cc1a04007309cf001cc088c007308c9001cc1bcc124d003385a8800ce147e0033800a800ce139600338014800ce13b2003384e9800ce157e00338007800ce0bba003384e8800ce0722003381c6800ce13aa003381c2800ce070200338308800ce0f0a003382e5800ce0716003381c7800ce0c620033828b800ce0b9e003384e3800ce0bbe0033836d800ce13ba003381e4800ce0a62003382c0800ce141a09f88017c0014005f001f0017c003c005f09d10017c274c005f0abf0017c172c005f038b0017c0e3c005f0a3f0017c2d44005f06310017c0054005f09cb0017c145c005f05cf0017c271c005f05dd0017c176c005f02970017c2764005f00490017c039c005f03f50017c02940c79002d8009800b6157e002d84e9800b6001e002d82e3800b60c46002d84eb800b60532002d8002800b604da002d857b800b60312084e8014c2afc005309d30014c003c005305c70014c188c005309d70014c0a64005300050014c09b400530af70014c0e440053038d0014c2754005303850014c0e040053025f0014c213c0cd9) (ReplayFast.packedGroup 3 0xb51000ac1b6c002b0af7000ac0e44002b038d000ac2754002b0385000ac0e04002b03c9000ac14c4002b09c7000ac0054002f09cb000bc173c002f00170010c0974004307350010c196400430a630010c276c004300290010c2d34004306130010c2aac004300330010c09cc0043053b0010c035c00430021001bc1604006f0a0d001bc1834006f099d001bc2714006f0115001bc04b4006f00cd001bc1a1c006f066b001bc1404006f0b2104de40086001e0021855f8008613a6002180198008604e60021829d8008616a20021851f80086002a002184e5800860b8e00218311800860722002181c68008613aa002181c2800860702002180098008604b6002180028008604da0021800b8008604ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17851f8005e04be001783368005e1396001784a78005e14fe001784148005e117a0017848d8005e09fe001780c88005e0b0a001781f78005e0e6e001783a78005e06f60454800ac004c002b025b000ac2afc002b09d3000ac003c002b05db000ac171c002b0623000ac275c002b09d1000ac0014002b026d000ac0e2c002b038f000ac28fc002b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1781818005e15ee001781928005e002a001784e98005e001e001782ed8005e0b8e001783118005e13ae001780028005e04da001785a88005e13aa001781c28005e0702) (ReplayFast.packedGroup 0 0x17855f8005e0722001781c68005e005a001784ed8005e0026))))))
def a19 : List (Nat × Nat) := [(10,0x1f80c0), (11,0x600278132021), (22,0x300132091), (23,0xe006002b413c03f), (28,0x4601c00c004f0260122058), (33,0x1c00c90600278130091)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1784988005e122a06428001c274c00070abf0001c003c000705cb0001c1774000705db0001c188c000709d70001c2744000702990001c00140007026d0001c28fc00070b510001c18c40007038b0001c0e3c000706db0001c276400070af70001c0e440007038d0001c2754000703850001c0e04000703c90001c1844000707850001c000c002f0613000bc005c00330019000dc272c003705cf000dc006c004305030010c0094004309db0010c22f4004304ff0010c1cdc0043064f0010c1d3c004300210014c09bc005309350014c0124005300e70014c166c0053086b0014c002c005300010014c0a5400530a090014c0e940053037d0014c233c00530b490014c1a3c005301a90014c0cfc096d002585a880096147e0025800c8009613960025800b80096157e002581c880096071a002584ea80096070a002581c0800960006002583098009613a6002581c580096071e00258007800960b96002583188009613a200258308800960bda002584ec800960bba002583c2800960bb6002582e3800960c46002584eb800960532002580028009604da0025857b8009604ca002583ce80096140a00258021800960496002580a780096074a002581be80096019600258012800a6013e0029801c800a60b5a0029826b800a604de002980338295200370abf000dc003c003709d1000dc274c00370b51000dc28fc00370019000dc272c003705cf000dc005c00370391000dc0e34003709d5000dc0e1400370381000dc000c00370613000dc0e2c0037038f000dc172c00370631000dc1844003705ed000dc2764003705dd000dc1e1400370015000dc176c00370623000dc0a5c00370005000dc09b400370af7000dc0c3400370883000dc00bc003709c5000dc24d4003700cd000dc012c003700e7000dc16ec00370369000dc00e400370295000dc09f4003709db000dc1114003704cd000dc0df40037001b0014c17a400530b490014c1d74005305d103984006e002a001b80098006e0be60460800cc005c00330abf000cc0e440033038d000cc275400330385000cc0e0400330003000cc184c00330a3f000cc2d44003309d9000cc274c0033000f000cc1774003309d1000cc184400330785000cc004c003305cb000cc176c003305c7000cc188c003309d7000cc0a6400330005000cc09b400330631000cc2bdc00330265000cc0e2c0033038f000cc294400330797000cc1d24003309db000cc1b8400330019000dc140c003708bd000dc13fc00370737000dc193c0037074f000dc09bc00370935000dc01240037059b000dc002c00370001000dc0e940037037d000dc1a3c00370191000dc13a40037037b000dc1e6c083d001984e980066001e001984e880066147e0019855f800660722001981c68006615ee0019813280066000a00198136800660026001985288006613b6001983708006613ae001982e3800660e92001982ed800660c460019814c800660f2e0019800a8006604220019800b8006613aa001981c280066070200198001800660c26001981c580066071e001982e58006616a200198318800660c22001982f68006613b2001982ee800660f0a0019819a800660bbe001984ee8006607920019829880066061a00198441800661646001984b080066138a0019827f800660b0200198418800660136001984b380066126a001985798006600960019814a80066021a0019833f8006606ce0019813c80066051e00198266800660856001981fc8006606fa0019818b80066044e001983ae80066099600198110817a2002f0003000bc2afc002f09d3000bc003c002f05c7000bc188c002f09d7000bc0a64002f0005000bc09b4002f0af7000bc0e44002f038d000bc097c002f084f036c4000e13a6000381c58000e071e0003855f8000e001e000382e58000e147e000385a88000e0c62000384e88000e0722000381c68000e13aa000381c28000e0702000383088000e0bda000384ec8000e0bba000383c28000e002a000382ef8000e0bb6000383118000e13ae000380028000e04da000384df8000e0e860003857b8000e0792000382988000e005a000384ed8000e0dc20003800b8000e0036000384e58000e0032000382818000e117a0003827f8000e0e6e000383278000e0e9e000381378000e0042000382c08000e0c2e000385688000e12ce000382cd8000e0046000383408000e00060029814a800a612be0029823f800a608fa002984de800a6112e0029835b800a6137600298073827ea00430abf0010c274c0043000f0010c176c004300050010c09b4004309d70010c193c00430af70010c188c004307370010c1d3c0043026f0010c2d4400430a3f0010c272c004309d10010c1b840043038b0010c0e3c004305cb0010c18c4004305ed0010c0054004300130010c1774004305c70010c0a64004309d90010c2ad4004308410010c216c004309c50010c26ec004309bd0010c27ec004302d90010c0b1c004300790010c022c004300e70010c237c00430ac90010c1b74004300d10010c00fc004303690010c0b8c00fd001985a880066147e0019855f800660722001981c68006613aa001981c28006607020019830880066002e0019800d8006613960019800a8006613a600198007800660c46001984e880066000a00198136800660c62001981c580066071e0019836d8006615ee001981e4800660a620019844180066005e0019800c80086138a002182c0800861412002184508008602820022800dc274c0037000f000dc274400370a3f000dc2afc00370391000dc0e340037002d000dc276c003706e1000dc0e2c0037038f000dc172c00370b51000dc18c4003705ed000dc2764003705dd000dc1e1400370015000dc0a4400370013000dc177c003705db000dc171c00370623000dc275c00370299000dc26fc00370743000dc1b6c003709dd000dc0f2400370531000dc1e5c00370749000dc29fc0037018b000dc24ac00370857000dc160400370295000dc185c0037001b0010c259c12dd) (ReplayFast.packedGroup 3 0x25b000cc00140033026d000cc000c0033025d000cc298c003309db000cc2bdc003305db000cc275c00330015000cc2d1c00330659000cc1cd400330299000cc28fc00330797000cc06040033094d000cc22f4003304ff000cc1cdc00330843000cc1de400330931000cc24540c850017855f8005e0722001781c68005e13a6001780078005e0b8e001783118005e13aa001781c28005e0702001780098005e04b6001780028005e04da001780018005e04ba001785318005e13b60017857b8005e0bb6001784eb8005e002a001785a38005e0cb20017839a8005e0532001785a88005e147e0017812f8005e1556001784e58005e0f2e001784a68005e117a0017827f8005e0e6e001784218005e0ef2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30010c097400430a630010c176c004309d70010c2d1c004302990010c0c8c004305d500154006e15ee001b81868006e0026001b800a8006e066a001b80078006e0532001b80028006e04da001b82ec8006e0bae06c8800cc2afc00330391000cc0e34003309d3000cc003c003305c7000cc188c003309d5000cc0e1400330381000cc004c0033) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5e90010c005400430af70010c00140043026d0010c188c004308830010c0c34004305c70010c0e440043038d0010c2754004303850010c0e04004300130010c096c0043) (ReplayFast.packedGroup 0 0x430abf0010c274c0043000f0010c006c0043))))))
def a20 : List (Nat × Nat) := [(1,0x18009e), (11,0x180021), (12,0x1c20c0), (13,0x3341800ad), (16,0x7f830016e0ad)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf81f88003e0aae000f85368003e04d2000f81368003e0a8a000f83c98003e0f1e000f856c8003e14e6000f83c88003e0e0a000f81c48003e01de000f81c68003e094605048001c0004000707c50001c069c0007055f0001c156c000703e50001c29e4000703990001c1e540007051d0001c15540007070f0001c0bb4000703f10001c155c00070a6d0001c0b540007077d0001c068c0007026d0001c000c001f07cd0007c1514001f05990007c2a84001f02a90007c03bc001f09a50007c245c08e9000380008000e0f8a000380d38000e0abe0003853c8000e07ca0003828e8000e0aaa000383878000e14da000381768000e0ab6000383be8000e04da000380018003e0a8a000f83c98003e0f1e000f856c8003e001e0013853a8004e153e07c68007c0004001f05450007c1e3c001f07c50007c09b4001f07950007c003c002704e50009c189c0539000f80008003e0a8a000f83c78003e0f2a000f83858003e053e000f844480a6a000700010001c0e64000702d50001c0bb4000707c50001c069c00070a790001c157c0007077d0001c09b4000707950001c1664000700030007c2a84001f029f0007c15f4001f0783051b4002e0002000b81f28002e0a3a000b82ac8002e0efa000b83e28002e0346000b80d38002e033e000b81cf8002e0652000b81cd8002e0642000b83ca8002e079e000b812f8002e1392000b83c98002e0fe2000b80058003e0a12000f81578003e0546000f81598003e0706000f80288003e0976000f83bd8003e0c0e000f81f18003e000a03a08005c0004001707c50005c069c0017039f0005c0ca4001703cf0005c0e6c001703210005c097c001709c90005c1e4c001707f10005c0f940017051d0005c29e40017055f0005c15640017077d0005c09b4001700030005c15f40017077b0005c181c00170aa10005c0e84001700050005c014407c500058000800160efa000583e2800160346000581cd8001606060005846181f42000700010001c0f940007051d0001c1f14000701a70001c29e40007055f0001c156c000701a30001c09b4000707950001c0e74000703830001c142c000703870001c0e24000705070001c25dc000704bb0001c050c0007012f0001c1c3c0007054f05224000613a60001851f80006157e000181c880006071a000184ea80006070a000181c08000615ee000185a88000613b2000184ee800060576000180028000604da00018007800060532000184e88000613ae00018311800060b8e000182ed800060bba000184548000600260001812d80006002a000180018000604ba0001839a800060cb2000185a38000614c6000183098000613b600018370800060a4e0001800b8000600360001828180006117a0001800f8000609fe0001839b800061086000183bc8000613760001848a800060016000181d2800060032000180fc800060f8600018131800060326000180c8800060762000181be800060002002180138008601460021826980fd2003309d3000cc2afc00330391000cc002c003303a5000cc00140033026d000cc003c00330623000cc0e34003309d5000cc171c00330385000cc0e0400330013000cc096c00330003000cc097400330a63000cc276c00330a3f000cc006c003308bd000cc13fc003309d7000cc2bdc003305db000cc1de400330915000cc1cd400330015000cc1f5c003301d1000cc074c00330733000cc1cc400330209000cc08cc0869000b85a88002e147e000b80018002e000a000b81368002e157e000b84e98002e001e000b83118002e0bb6000b84eb8002e0722000b81c68002e13aa000b82e38002e070a000b81c08002e0026000b812d8002e04ba000b85318002e13b6000b800d8002e117a000b827f8002e1086000b84dd8002e0ef2000b84de8002e058e000b832c8002e15ee000b839b8002e0e9e000b81378002e0a06000b800f8002e0032000b84e58002e002e000b84e88002e0dc2000b800a8002e168e000b83098002e0bba000b83188002e13b2000b81c58002e071e000b80658002e0016002181fa80086006200218042800860b4e0021827e8008600820672800dc005400370013000dc2afc003709d3000dc003c003705db000dc188c00370005000dc09b400370af7000dc0c340037001b0010c17a4004300210011c2a34004706950011c193400470b4903984008616a20021851f8008613a60021800a8008615ee0021855f80086000a0021813680086001e00218311800861106002184e2800860032002184e580086002e002184e8800860722002181c6800860b8e002184ea80086070a002181c08008600260021812d8008600060021812e8008614c6002184ed800860dc2002182ed800860716002181c7800860db6002181e4800860a620021827f800860042002382c08008e1412002384d08008e028200238011800960126002582fb80096164209bc8010c2bdc0043030d0010c005400430abf0010c274c0043000f0010c188c004300050010c09b400430b510010c28fc004300210012c26ec004b00290012c1c54004b00250015c023c137900298007800a613ae00298002800a60de20029855f800a613a60029800d800a60bd20029857b800a6061a002982ed800a600060029832c800a60b8e0029839a800a600260029800a800a6066a0029814c800a604da00298549800a61692002982ea800a60c9a0029818a800a602ea002980af800a608b600298557800a6047603fe8012c2d44004b0a3f0012c26ec004b000f0012c274c004b09d10012c20c4004b0abf0012c0e44004b038d0012c2754004b03850012c0e04004b0af70012c176c004b09d70012c0054004b00130012c000c004b0b470012c184c004b00050012c09b4004b06230012c220c004b09c50012c0b5c004b030d0012c171c004b025b0012c0974004b0a630012c276c004b03350012c22a4004b09dd0012c0aec004b075d0012c0ec4004b07150012c0ff4004b01050012c0154004b09bd0012c099c004b05e30012c01ec0c81) (ReplayFast.packedGroup 3 0x17829a8005e023e001783558005e0aea0780800ac0004002b077d000ac1f14002b01a3000ac067c002b026d000ac1e54002b0399000ac232c002b02a5000ac0ab4002b07f5000ac1854002b02b5000ac0ac4002b054d04d34000e0002000383be8000e0f8a000380d18000e034e000380cf8000e0f2a000381cc8000e07ca000382ad8000e0abe0003853c8000e0a3a000381ca8000e00160003833e8000e0aaa000383878000e05da0003816a8000e14da000381f88000e0aae00038001800560026001582a2800560f9a000e8009c1664002702b70009c1a6c0555000f80008003e0f8a000f80cf8003e0a12000f80d38003e0abe000f82ad8003e07ca000f853c8003e0732000f83ca8003e05da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1781cd8005e06420017812f8005e13920017814a8005e0f8a001780d18005e033e001781348005e0792001782988005e04da001783ca8005e0e16001781ce8005e07320017816a8005e10ce001780768005e002a001781208005e0fda001781c08005e0e0a001782a68005e0b4a001783168005e072e001782f58005e0aca0017828e8005e09f6) (ReplayFast.packedGroup 1 0x1780008005e070e001781c18005e0efa0017831d8005e04ae001783bd8005e073e001781948005e079e))))
def a21 : List (Nat × Nat) := [(0,0xc0), (1,0x6b135787101f80e406402b413c084), (2,0xe203e41900ad0500274132084), (5,0x35887101900ad04f02100fa021), (7,0x1ac43880ff07202b413c09c03e81e40c002e), (9,0x1780b8032015c0a804801e40e8071036018407002e), (10,0x1abcc6c1c407e03901c00ad04f0270100079038818005e018), (11,0x6af31b07101f80e40568278138079038812405e021)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x981cf800260652000981e7800260736000981908002604be000984e480026070e000981c1800260efa000983e280026034e000981e4800260a62000983ca800260732000983bd800260012000d8318800360af2000d81db800360482000d8122800360b02000d82c181a02001300010004c0e1c001303830004c1df40013063b0004c095c0013077b0004c0e7c001303290004c0f3c0013039b0004c0c840013025f0004c2724001302950004c1f14001301a30004c067c0013026d0004c0e64001300170004c001c001308cb0004c0a940013036f0004c1fd4001302b50004c0ac40013000d0004c030c001300f90004c1534001300f102f84001e00020007812f8001e070e000781c18001e0efa000783bd8001e00320007833d8001e073e000781948001e079e000781cd8001e0642000784e48001e052a000783e28001e0346000780cf8001e04d2000781e48001e0a62000783948001e04da000783858001e073a000781cc8001e048a000783f68001e0742000783418001e0746000783828001e0a9a0007828e8001e0a420007807c8001e0232000781688001e0a3e000783048001e0b26000782ba8001e0542000781538001e0d860007801a8001e0b6e000781e28001e0a4a0007802d8001e0a8e0007800380026001203dc800cc00040033039f000cc0ca4003303cf000cc0e6c00330321000cc272400330295000cc1f14003301a7000cc067c0033026d000cc1dcc003305c9000cc1fa406d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1781e78005e0736001781908005e04be001784e48005e052a001781c38005e0706001783be8005e0f8a001780d18005e033e001781348005e0792001782988005e04da001783ca8005e073a001781cc8005e01da001780068005e0482001783b18005e0fda001783828005e0a9a001785138005e0b4a001782138005e0c5a001781cb8005e01fe001781e38005e0aca001782bd8005e0a6a09528006c0004001b07950006c0e64001b02d50006c03b4001b04c90006c1d0c001b077d0006c1f14001b01a30006c09b4001b070b0006c0e74001b03b70006c232c001b02a50006c1854001b02b50006c0ac4001b059d0006c030c001b09a90006c1594001b00ff0006c1504001b0557040e400260002) (ReplayFast.packedGroup 2 0xdc068c0037019f000dc09a400370729000dc09b40037039d000dc0e6400370245000dc1d8c003707ed000dc0e8c00370683000dc1c140037054d000dc03e4003700f1000dc289c00370593000dc204c00370427000dc0a9c00370047000dc04e40795001780008005e0012001781cf8005e0652))))
def a22 : List (Nat × Nat) := [(3,0x6af31b07101f80e10568278138078038812405e021), (4,0x1abcc6c1c407e039015a09e04e012405e021), (6,0x6ed0e203f01c80e00568278100079038818009202f), (11,0x6af31b07101f80e405682780f2071030012405e021), (12,0x7101fe0ad05002780f0060), (13,0xe7e6362fd174838810107f03f01c20c105882b413c09d04802000f007102480f805e021)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1480 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1480 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1480 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1480 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1480 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1480 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1480 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1480 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1480 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1480 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1480 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1480 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1480 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1480 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1480 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1480 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1480 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1480 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1480 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1480 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1480 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1480 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1480 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1480 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1480 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1480 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1480 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1480 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1480 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1480 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1480 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1480 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1480 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1480 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1480 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1480 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1480 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1480 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1480 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1480 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1480 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1480 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1480 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1480 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1480 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1480 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1480 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1480 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1480 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1480 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1480 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1480 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1480 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1480 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1480 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1480 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1480 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1480 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1480 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1480 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1480 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1480 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1480 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1480 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1480 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1480 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1480 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1480 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1480 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1480 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1480 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1480 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1480 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1480 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1480 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1480 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1480 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1480 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1480 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1480 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1480 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1480 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1480 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1480 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1480 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1480 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1480 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1480 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1480 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1480 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1480 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1480 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1480 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1480 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1480 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1480 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1480 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1480 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1480 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1480 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1480 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1480 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1480 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1480 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1480 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1480 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1480 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1480 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1480 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1480 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1480 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1480 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1480 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1480 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1480 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1480 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1480 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1480 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1480 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 45, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1480 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<7661) : outRef i%2≠0 → outRef i/2<1480 ∧ newAt (outRef i/2)=i := by
  by_cases he0_60 : i<3840
  · by_cases he0_30 : i<1920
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
      · by_cases he15_22 : i<1408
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
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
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
        · by_cases he22_26 : i<1664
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
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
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
    · by_cases he30_45 : i<2880
      · by_cases he30_37 : i<2368
        · by_cases he30_33 : i<2112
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
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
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
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
      · by_cases he45_52 : i<3328
        · by_cases he45_48 : i<3072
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
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
        · by_cases he52_56 : i<3584
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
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
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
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
  · by_cases he60_90 : i<5760
    · by_cases he60_75 : i<4800
      · by_cases he60_67 : i<4288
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
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
        · by_cases he67_71 : i<4544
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
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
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
      · by_cases he75_82 : i<5248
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
        · by_cases he82_86 : i<5504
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
    · by_cases he90_105 : i<6720
      · by_cases he90_97 : i<6208
        · by_cases he90_93 : i<5952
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
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
      · by_cases he105_112 : i<7168
        · by_cases he105_108 : i<6912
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
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
        · by_cases he112_116 : i<7424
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
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<7661 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<7661 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<7661 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<7661 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<7661 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<7661 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<7661 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<7661 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<7661 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<7661 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<7661 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<7661 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<7661 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<7661 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<7661 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<7661 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<7661 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<7661 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<7661 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<7661 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<7661 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<7661 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<7661 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 8, newAt (1472+i.val)<7661 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1480) : newAt i<7661 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
