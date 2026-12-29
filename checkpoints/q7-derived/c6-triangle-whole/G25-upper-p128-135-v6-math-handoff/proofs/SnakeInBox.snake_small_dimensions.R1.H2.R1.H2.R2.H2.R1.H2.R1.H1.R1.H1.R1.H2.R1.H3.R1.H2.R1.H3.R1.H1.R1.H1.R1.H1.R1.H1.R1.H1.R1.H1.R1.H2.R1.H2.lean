import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x43aca213e84a1b8c4e2f91f68e3920ace6620922a58bde2df8b4a2a40b40f993e542cd3e482cc3e44256398018b0624e558a8a2a10b04a150af8a11283ca0e0aec81f05f880f05ec23208d435708bc449110844105782980a5c3620d8035b0d680db036828e0a28289090423a033c14e else (if page < 2 then 0x5ee23328b9d6a830d4c363124c3731156625990b372d0cb362725589271467019a066b19a866d19b164e19946698c5d66911d847559a8474595164d8b5d5ea0de151e54682db0b5c25c545152004523268c7e3158c2a2fb8b8e2d68b062a831b0c6d31bd3c54f00c2a43ecc1849a0c20 else 0x6689cc9667db0a6c25a3f6889a34660d4bf53014c753054c953314ca53354d08cda31c5d1e3358c453744e013735c997d68cd127749fd2825efa3708cce3198c3e2e88b6a2ad443d10c4489677443512459e510e449912359e1056412105557c90545f44f5e3da1591563179e3d9558e)) else (if page < 4 then 0x53d94f853f14ed53d54f77839faf780e0207825fa98205e0d7eba01f75c132d4c8531d4e2538d7621cbb489d21b4a2128b7c51ef97151fa670c5f047da1c437bbdebb7af5f497d09aa76a95f4366e99b77acdbda6fb5bc66fedbcc6f95cfd6c5dc9f6c49c9e7609a956a4dd7b68adc99 else (if page < 5 then 0x5c596b6564d4214f452d344b105a3ea0f6a39c0e1e3134b4428989cc20c47b819d84780df02dc09881968442114889e22b844611588b211888b626489ce21f8925fc77f19fce7e25f957cadf2a788de2a7889dd07579c7271b5c7486a562458956265a61b276c99a4384a612166f94ef else 0x2b7cadc2b68ad52b2cac32aeca8a29eca6d2974a4d28f09182458914243090623f08f323108b2229489522008531cdc7361cd07301cac7231c146fc1b586c81ae056f15b856c159455d155450513d84e413444bc12294aa847550b6165857614584060718125fd17e15f2d7855d29735))) else (if page < 9 then (if page < 7 then 0x5d9175e584560f58255fe57515d357455ca570d5b4482d20a482120447f91f447b10ca43210c642f50b6427106b4051012404100b4010ffc3fd0fcb3ef0eff3bf4efb3bb8ee43b74eb03a88e893730dca3718dbf36d0d953628d702fb8bec2fa8be32f6cbc62e6cb8e2df8b6c2d60ad9 else (if page < 8 then 0x5f40e6d54a4dc23704dc02890a235c756f51ed15245b6c7261c913c42cbd03e4d012c93d3523e1ed8e1d1eb13cf3860e1738591c24700e120424e0c3630d71358cd621ea40f403cc7a11aec6ab1aa829f0a4028d0a2015f05500e3036010803640c18f0583560c5806600d8005dad768 else 0x48653206d75c408375d4427b1b5e8698c831f189de436e15c1f20cdd33693f545c5366802a267899a265895224588e620c87ca1dd63e607d7701f7781f1d4f7c7601c7521f16806dc90728de977a5a0667a31c9b6a5da7569c99a66691990661598266216e45e918233e90fa65f50fa5)) else (if page < 10 then 0x4b35de82ff5da1699da66003800c005478748bd0cd4064f035de56c15bd16442b8c91b5ed9799575d7cc60357cf013183260ee0ec58dd3378065235615584e8f023b18ec23af8eb63ac8eae3aa8ea63a88e9e3a68e963a4611c03367952cf55dda584c91323781e15580c80ff1811d45 else (if page < 11 then 0x42b5f59405dde72fcdb188371d4c6fd9dec5e500791498e8859d16e730ea26c8435c695f753ca7b3dd9973a540b83edf9c5974bf47d85a60447131430f5f5a7b5e26a5a4102d63192283e4d0c54584f6d0018d8b275932e44a50236b3d76a002000a724807a33a5def83698c94880c4c else 0x6cf19f479be1536bbdaea6b9d88161f98807d8e1b883420338261aee01c527e05b4deb4a485164e482e070c9f961045c5d57b94186400f0c2b9491d659da7c8355b5c76416e6410d05b6135c2b00c1de4825a0e106a5786743584c310610b7d8a1a589ae0b72cfcb04589dea25b89e72)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x4ec440f336cce13364dd637b433308302090ced2b40d4d3f00f243d00f9040845e117345d03c8101c41c07141a10b981dd07642fe1d89fb9828605067899e66d01b9a83b5cec83b9f9e67ddba66c02058837a0b685459e0084dd9b8605b3f6719b5a0d15a106715fea7fb1b9e836db44 else (if page < 14 then 0xe0dac953fa0c80b107d5745980838c137e69500f073ec0ea24a12ac0b9027d09e8767059816c66d94d96a358487e64d7e73ba08e6d899b24885d986f85bbb04e5ddf83f608c76e9fbe695d9e965c98e3632169b1f04c7d3138926173c5e21cfc82c4ac5e1e4ac016a05d42cb0c253ba else 0x8ee81d81a40a2817f5b4b662c22d01d02fa48940261b71b6a79fd6c601c9b470aa80e605c23bd7cd0c6e162961b5e1cc505ae46295aec3740fcc7d41f2c3e5671dbbe81582a325717ac873c3e841b55d9406cf0559196d95c71231433d7170b585c230149db256430e42a841b4a9c07f)) else (if page < 16 then 0x3b82ad37cdea44a046056b4ddbf48755002b9cfd859f98ad595d2225e441bb15da2685051bb901cd3cc03a1c78752dbfe03f00d78139fb338d022e4ea5b3a0f1cce567edac13c34e6939a022a3e89d0e15c97eb08b2060022c094177022b39e155c5574c00185c2081a101311ae4940 else (if page < 17 then 0x27752ab1d2d37166d5be64cc1d2e709cc4066c5a9d7a949683dbce2b24d9f5849b984612f5cff13484a621c1d3e6010ef642fe19d37480441ef468710691370f84a1c07503fd103440e1d781ec1729a8c114057f4d542ae17d03ba04a43f030504280fd83a92feccae1db83ce083428c else 0x6b8c39041303b30ea1eec32211500819417388ce713c2de2b5e285f51890211172c5cd0ed0dd70e80e2718fd0d502302663d490d20190dd92514f510c6831c0408641187902b180062c1d5cf76110d4cf2c30f7238a91442be461365e8f39178c6260ab06203de03250a991720f5127c))) else (if page < 21 then (if page < 19 then 0x19fcd603584b49619928338dd9b471e916f72501e10e243da0ebc39e1b699cd173039d2ce03c22bc94bc19bd16a3c8cc6925a8e2c31587df071d7aa19b811d4c794121e994105058c2b4ad9e7779b9ee9198c68a0e3c3225ba4b2911ddc932568f401dd440310bc40b6a7e0c16a4411f else (if page < 20 then 0x3cf5e9c0eb94dd16d525804c074a0e90b240ec461424b45e6014403d7edc3a5023921601f81d503a5cbe6d058fe168cae86a20bcf2c254b90c1ddc319e867d41e45f048e85ee82ed23943443a700060eb784c3b50e186d91b603fb333e0c468b8c7603bda78503540c15d091e2fd8ae6 else 0x6355809012804f628887124350ac6299867629c6a911e98a9629186067b0e3c52c1ea962a07f332293ab8360412803c1c4070c41701661d44d8c601387c76518757b24298400440c0b7107c0fa6d81d73070525d32092a94f51df005b832817a45fe1774c62499180c0469bb0680812f)) else (if page < 23 then (if page < 22 then 0x208f693c04ae1263058e163c2a7171c5c416e90181869743186494a5ab87cf312d9ae6a781504424d3a26a1d0f777115253710375879dff8301bf959add015fcd12d5351981112c57063656805978a974c950571490c1d3071683776d776771ddc444d93225bc4e2f63058e262d58dc else 0x30e5f7f7e8da5113b55da7021f08324198970b19de538ded17b498e67b9df3330c92707cd5cbf4c6d2ba4a81d977d95f7a654983a89b54c87ed0738673980a5c2a22559b88b52204f3e3d0499d26a499e44f4f021a386ba7ec87d03cc02b902e5f0226adc520288b5943312a5012cd3c) else (if page < 24 then 0xef867815d406e78494b353493e64ca02eb5ebd6ec531505915c412738511014aecf353ce964360e54be490dc3b41edc2f5404c12041d1044f54c0f1ce626903dc75114613fb0419aad306d4d8305c3fa700167a422568243e018f44194cb4c9911546c9ca24e7e0c67d6d6ad5b1c321 else 0x8f0857758015ff19817844ce149d0eedf1a5a111127e6005533cc05248445e4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x768a34f8d3e34f43505ec6c1cf3e8d3df2a8d3ca7b2b117f465f8bd60ec995d756a34f196938b0ec412a05986395f903f369185bd8d3e34f8d3e34f0cf87ac51cc80b026e34f18f40002eeca1d00ac3de769c5ba14c50d52c5825c14c94ae51bcc1152002b12334b15195d47051c5f2d else (if page < 2 then 0x105634f8d3e34f8d3e34f8d3e34f2f5d4838d3e34f8d3e34f8d3e34f8d3e34f8d3d4858d3e34f8d3e34f8d3e34f179e34f8d3e34f473634f197234f485634f473a34f8d3e34f8d3e34f037d25519ba34f8d3e34f8d3e34f8d3e34f8d3e34f8d3cded37b0ed917adeef10619664859872 else 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f51e234f8d3e34f8d3e34f8d3c6068d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f684e34f8d3e34f)) else (if page < 4 then 0x8d3e34f8d3c3f28d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3c6568d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else (if page < 5 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f5c8a34f8d3e34f8d3e34f8d3e34f496a34f8d3e34f else 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3d7f88d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f))) else (if page < 9 then (if page < 7 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else (if page < 8 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f764e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f)) else (if page < 10 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else (if page < 11 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else (if page < 14 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f)) else (if page < 16 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else (if page < 17 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f))) else (if page < 21 then (if page < 19 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else (if page < 20 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f)) else (if page < 23 then (if page < 22 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f3cb634f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f) else (if page < 24 then 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f else 0x8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f8d3e34f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x2080fc06e02fbb03d80ec0377607b01d80aeec07602b00dcdc25f37094cd80ec03e01c00dc06402600b4d816c07601f00e006e0320135b81dc06e017b703b80dc04f6e037013805e5e1119684a65a11f9684765a111d602f015802f580ec05e02bd603b01680afb01680ac017ac05e02d015de02d015802fb01780b4057a4052027004e701b80bc04fb80bc04e007dc052027003ee02f014809e3e1118e8446d80ec03600bb603b00f806fb00f806c0176c07601d00ddb00f8074037d807c03a01bf807403600bae03700f805f700f805c00fb807c032017f806402e007a201100680268804401e009a20110078036200f0068026780bc02200f9e01f008803ef00f804401f3c02200f003de011007802fe011007802e8813402200d9a02d00880366807402200db403a011006da0110068017a0110068016d00e80340176804401a00be804401a00b920290088026900c80440139008802400b48044012007,0xafa0acc0a9d0a6e0a3f0a290a1309af094b091c08ed08be08a80892087c08660850082207f407c60799076b073e071106e306b50688065b062e0618060205d405a60579054b051d04f004c404960469043c041003e203b40386035a032c02fe02d102a30276024a021c01ee01c001930166013a010d00e000b400860059002d0000) else (if page < 2 then (0x7903881a40cf610a0d8423f840be05d028df02b813c03f7c0b604f00fff030817c03f840be04f00fe102f815c03f840be057027e102f816c09ff40ba04d00efd030817403b840ba04d00ef90308164033e40c2059024f902c815c033c40c2051008f10288124023c40a204d008e10288134023c40a204f008e1028813c023c40c2051027d102781240234409e04d008d3c25ffc0de05f027e781bc09e00fcf02f813c01f9e06f02f813f7817c09e00fcf037814409f9e05f028813e9a11dfa06d02e81376813408a00dda051026811688134096045d604f025802e7813409600bd20490228026c8144092045c502a813408b8a04902280168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101e00e0060020c1040810407b8204101f80f7f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f,0xaf30ac50aaf0a990a6b0a3d0a0f09e109b309850957092908fb08cd089f08710843081507e707b9078b075d072f070106d306a5067706610633060405d505a605780549051a050404d604a8047a044c041e03f003c20394036503360320030a02f402de02c802b2029c02860270020c01a80144011500e600b8008a005c002e0000) else (0x2dc13e097043db827c1320979f04c825c10f9a09d0488236b413a091046f48324152089a104c8244113920a904c8226a4132089043c081c40c20418103c8184083020790388106040fa061020c081f40e20418103e81e40830207f0388106040fe079020c081fc0fa041bf8506fe12ffe07b03b817efa141be84b7f81ec0b603bfe07b03580efe81ec0b603bfe07d03d816ff81f40f606bbc8507c81dc0ae037f207703380dff81e40ee037fe07903b819ee2161b88506e212fb884b6e211fb88476e2111fe06f02780bf7819c09e02ffe06f03380bff81bc0ce04fde06b02780bff81bc0d602ffe06f035813f881bc09e02ffe07103780bf881bc0d602fe206f035813fe81c40da02dda06b02680b7e81b40d602dfa06d0358137881b40d602dfa07103681af881a4092029f207103480a7c81c40d2049e20690328127c81c40d2065f206903380a7881a40ce049,0xa720a430a1409e509b609870958092908fa08cb089c086d083e080f07e007b1078207530724070e06f806ca06b4069e06700642061405e605b805a205740546051804ea04d404be04a80492047c04660450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x80830416204180830417204180830417e041c105f8284083820bf05881070417e0b9020ff82fc17609fff05f82ec15f7e0bb057827ffc17e0bb05bdf82ec16e09fbf05d82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ff40be05e02ec1640aa04d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f01760b20550268075760ab04d80eef41760ab01dde82ec15609bf605f02e016e0b2053025bd817c0b805b82c814c036f605f02e016e0b204b00dae416e09701bdc82dc14e037f106082c4153820b105682a7c41620af048f883041620afb105782a4123820b105782a7c41620af056d882bc15a091b105782b4153de0af055829fbc1620af053f782c415e0abb105782b4157760af055822eec15a0ab045dd82bc15a0abb7057829c10f5e0a9053821edc15e0a9053f08284132091e105082741234209d04c82478414209f048d0827c132091a104f82741234209f04e82677413a09b046ee82741360959d04d825411b4209d04d8256fc17609f04ddd827c13608bbb04e826c1177609f04e826e6412e095044d0826412e095,0xcd40ca40c740c440c150be60bb70b880b590b2a0afb0acc0a9d0a6e0a3f0a1009e1098b093508df0889085a082b07fc07a6075006fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x6c8167440a392049bf01fde80f6e40735e02fad016d580aea40534e027a5012cf807e7403b3601b9900ccb805e5402b220118f007c680362c0171200987003c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9070c041fe0e1060c041fe0f1060c041fe0f9070c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc041fe0ef06fc041e20ed074ff83bc19e0aff1077833c15ffe0f107782bff41da0cd056fe83c41da0adf90748324153e20e906482a7fc1be0cf04fff83841be09fe106f833c13ffa0dd0668277e41b20c904cf0834419a091d10668324123c20d10678247c41c20d1067ef034019e0ca063023809ddc0d0067832818c08e02777037819e0ca063023809dbe0d1067813fb419a0c5046ee833418a08de90648314113d20d90648317a41920c7062e7832418e087808304142041,0x9d309be09a90994097f096a09550940092b0916090108ec08d708c208ad08980883086e08590844082f081a080507f007db07ab077b074b071b06eb06bb068b065b062b05fb05cb059b056b053c050d04de04af04800451042203f303c4039503660337030802d902aa027b022501cf0179014a011b00ec00bd008e005f00300000) else (0x7f03cc13807e00e7e03cc13807c00e7c03cc13807800e7983c013807000e79838013806000e79833813804e00e79833013804c00e7982d813803600e7982b813802e00e7982b013802c00e7982a013802800e79827004601cf304f027003c01cfe07982600fc018fc07982600f8018f807982600f0018f307802600e0018f307002600c0018f3067026009c018f30660260098018f305b026006c018f3057026005c018f30560260058018f30540260050018f304c008c031e609c04c0070031fc0f303f004ff01e607c009fc03cc0f0013f307801c0027e60e0030004fcc19c04e009f982d806c013f305700b8027e609e00f004fcc13801c009f98260030013fe07982400fc010fc07982400f8010f807982400f0010f307802400e0010f307002400c0010f3067024009c010f30560240058010f30540240050010f3048008c021e609e0480078021e609c0480070021e609000980433c18a0c10278114083c506271408901040ff81fff40fbf2079f3039f881c7bc0dfda06de9034f081877c0bfba05d,0xc2b0bef0bb30b770b3b0aff0ac30a870a4b0a0f09d309970968092c08f008b40878083c080007c40788074c071006d406980669062d05fe05cf05a005710542051304e404b504860457042803ec03b00374033802fc02c002840248021901dd01a101720129011300fd00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0xf807983800f0060f307803800e0060fc07983380f804ef807983380f004ef307803380e004ef307003380c004efe07983300fc04cfc07983300f804cf807983300f004cf307803300e004cf307003300c004cf3067033009c04cfe07982d80fc036fc07982d80f8036f807982d80f0036f307802d80e0036f307002d80c0036f306702d809c036f306602d8098036fe07982b80fc02efc07982b80f802ef807982b80f002ef307802b80e002ef307002b80c002ef306602b809802ef305b02b806c02efe07982b00fc02cfc07982b00f802cf807982b00f002cf307802b00e002cf307002b00c002cf306702b009c02cf306602b009802cf305b02b006c02cf305702b005c02cfe07982a00fc028fc07982a00f8028f807982a00f0028f307002a00c0028f306702a009c028f306602a0098028f305b02a006c028f305702a005c028f305602a0058028fe07981f8047f00f303c008fcc1e0070011f983800c0023f30660130047e60b601b008fcc15c02e011f982a0050023fe07982780fc01efc07982780f801ef807982780f001ef307802780e001ef307002780c001ef3066027809801ef305b027806c01ef3057027805c01ef3056027805801ef3054027805001ef304f008c03dfc0f804e01f80f001c,0xe980e5c0e200de40da80d6c0d300cf40cb80c7c0c400c040bc80b8c0b500b140ad80a9c0a600a2409e809ac0970093408f808bc08800844080807cc07900754071806dc06a00664062805ec05b00574053804fc04c004840448041903ea03bb038c035d032e02ff02d002940258021c01e001a40168012c00f000b4007800490000) else (if page < 8 then (0x6f03681af4819c04fb40ca045d6023ce023ca023be05b00ddd02d806ef81740b77c0b2057b205500ad902a8116e81640ab6c02754027f408203d8203d00ec101e80b6080f4077e408203982039014c101c80dfa8057a8096500af501efa025e404b98097d019f6037019e5016809690128016d01480973011d60239c0472808ea807402bd00a80172015002f4032015d804ee013a804eb007802eb006802f600d005f80340177007801e7004801e2803400b140120058c00b6005e005ed4757fe07c03cc0fc078fc07c03cc0f8078fe07983c00fc070fc07983c00f8070f807983c00f0070fe07983800fc060fc07983800f8060,0x79f077e075d073c07280714070006df06be069d067c065b063a0619060505f105d005af058e056d054c052b050a04f604e204cf04bb04a804950482046f044f042e040e03ee03db03c803b503a203810362034303240312030002ee02ce02ae028f027102520232021101f001dd01cc01bc01a40168012c00f000b40078003c0000) else (0x7982e016e0af04b00dbcc1780bb0578268075dc0bb05802bc14c08ef106782f815e0aa048c001fe0f307702fbc41c20c105f02f01600999d01e807c03c01d80a8035dc0be05802bc14c08efe07803bc1d40e606750018008002080f80600208f013c07c02000f806802d1e02c815c07c02000f806ae008003881b00c204f01800bf8a0cd064c780bc03e010007c034016b002000c205e02e01400416003c81c40c205e02c01400417e04001fc0f407602f00fae008003881b00d00500186082ec08203bf3059fd83cfdc1e7ea0f3f3075f9839fcc1cbe60dbf306bf98357901a80cc0640314109fa0bd05dde82ec13b7a0bb056e082f4177820b904ce082e4153f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094a504ade8296e414b7a0b9ad054829674132095ab04d822eac11a08b9b046822f1c12e087a704b821e5c11e087a7044821e5c1120878b043f903a8157c81d40cbf40f2075d604b015ef03580afd81bc0d7b40d602b,0xb770b2e0ae50a9c0a530a1609c00969092008d70880082907d2076e074b06f4069d063905e2058b055c05470532051d050804f304de04c904b4049f048a0441041f03fd03db03b90397037503530331030f02ed02a4028f027a02650250022e020c01ea01c801a6018401620140011e00fc00e700c600a500840063004200210000))) else (if page < 10 then (0x1f00f304c01040730007f83cc1c00be04f50018008002080f006e02000ffe03801ba0da06a0273a81b40ce065822ba81b40cc065822b901a80cc06401100480140060027202d01580a8022009002800c00493808802400a00300128207401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801470237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031cb0e2e0e603371637683900c9ac0d0e0cc02672d07803a80e006aeac74107801c3ab1cb41d406aaa808a0420028009da41f80f803e01e3b583e00f1c506703038a0c0027710075c405b71006ddac1fc07eed60fc03e7683a0eb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8dd02d4da82c0da62bff6907f03f00fc07caa808604200180097009f04e826412c088f807982d8082039f30640123cc13c09c04d822bcc17c0bb04f8274075e60be05e02ec13c09c01d7f83cc19e0af04ffc03cc1e00e90647c83cc1d00d805bc7008a03c0100074034005a002000e204101f00f0070020008c001c20c105f02f0160099,0xd090ccd0c830c1f0bd60b9a0b5e0aef0a800a3609df09ad097b0949091708e5089908670835080307d1079f076d073b06fc06ca06980659061a05f505d205af05990583056d05480523050b04f304db04c304ab0493047b0463044b0433041b040303eb03d303940355030c02d002ae0272022901d30197015b011f00c800570000) else (if page < 11 then (0x7141e60ae02a80ba000ff07e83cc1e00bb05679833817c0bb04f00b3cc1dc0ce05f027bcc19c09e00f79833415a09e04d8237fc1e60ee07082fa000f9079838416e099f307402f816e0af0548278123fc0f3067027b8183cc0fe0710378192e903cc120084027807c01e004f306082bc15a03a0085f8079830417009401600a38183cc0fe06f032013f8a0fe07981f80abc08d860f302f813c03fd58e060f3ff07983b81bc0c1f30608247cc1980ac03e81c40dbf80f304e010407bc5079830417c0b705702a3fc1fa0f30700304139c507f83cc1820b704f0263f81e60ae04f010407ffa0f30708334183e60f0077833815dabc1e607f02f815009f7401e609e00f7983c01da0cc0567982b81580ab04570307981fc0de064017f982f017608d04580eb5783cc0c205f02a007e000fd07983c018a0bc0564001f20f307802e0151c08d5e0f3f306782f81780bb05702b009f7004001c40dc04f02680c005be60d10678314122084f305f02e016e0ae05400dbcc1780bb04f80bc05a02bf806d03581a80ae03c00bae008003881b80d004d0184b00e206501e00c005a02a9c02e011004802000f00500180092e03700f806002f011f1026c11e02b80e004c02000f806bcc17c0bc05d82a8075d58e2e0ea07301c40de02f9601c40ca03b01780b70413a09a04c8232000f307002f813c07e0307903901a80d202901100480140060027203881b40cc02d01100480140060027982f01700a404a554042013c03e00f0027003401800b004f027012208e0460083f81e60e006f827bfc1e60f106f02fbcc13809804a8213cc17c0b805b8278130036e046c307981840be01f,0x12eb12ae1257120e11d211a3115a111e10d4107110420ff60f900f470eee0ea20e650e190df40db80d960d4d0d110cba0c710c1a0bd10b950b590b0d0adb0a9f0a630a1709ce0982092b08e108bc085907f507ac0756070006aa065305fc058d054304d20489043003e603aa035302d7025b021f01d30156011a00de00a2004c0000) else (0x17c0a004f826812c08eb805802a414c0a40447402e01600a90530293e01e00e90730390191d80bc05802b415408cec05e02c015a0a40467602f015a0aa05202333015809c04682281095809c0480234114084cc056024011a08a0427e03c01da0ea07202b3fc1e60f1070833e000ff079833c17df20f3078836016ffa0f30788370177d80c105682a411955003e0110078012f008003c81d00e206701bc7807c037010007c034011003cb009a03c01800b4054024e282dc06f6c09001b00438a0bb01dc400e2061020807c02200e00677033c17c0b705782a41230007e83cc1e20ad9700f806e03001780a805200e8003c41dc0e807082bc123c503281378804101ff883901a80d106783141092e03700f806e03001780a805369813801cb4c09800c6b02781300970435d82dc1600af0530238117fe0f3077037817ddc0be05782a814c08ef3066032c137c507c03cc0f0055f807982f4102041016f101e60bd016da707e03cc0f99e0be05b82bc1540a9048d540050018009e60f106702f815e09efd07983b01b80bbe203cc19c0bfe2013c0820300100044018008f307801c00d40660327982f016e0a404e8267b584001e60cd05d81f35783cc0fe05f02a007ff41e60ec06e0307f01e60ed06602b3f81c00df06d035819dac41e7fa0f30760384179abc1e607d02e815803b1c030815407601f00ef7037819e0cd063023809d9e0be05802bc1540a6e283cc1e007002af983a01700b605802b81520a4,0x10f510ac1063101a0fd10f880f3f0ef60ead0e640e1b0dd20d960d590d1d0ce10ca50c660c0f0bab0b540b310b020adf0a7b0a2509e80984092d090a08e70891082d080807e307a70751071506cc069d0660061705e705b5055f052d04e404a80478041403cb0382033602ea02ae02720229021101d50189013f00e900a000630000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2f808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197803c81d80e806802c00e29806c02e014009a04a0065f810007f03b01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03001780a804c00eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a002230038010006402c01400447007802000e806802800c8e017007802000e80680290007f83cc19e0c1057c001fa0fa07a03b01770007c83d81e80c905c7082e013209604a0222dc14009d04c8258111c20be04f826812c08ee006002841380980484041f80f80780380181f00c005c82d81500988083f81f00f00700303f81e00ef075039815dd00b80548298148088f006002c41580a80487603701a00cd0650233e41ec0f407403601710007f83e81ec0ee05f4001fa0fa07a0370179f00e006c83581a80c8b8050026412c0940444a00d00300148098011c00dd06d035019809cfc07003741b40d40666f02f813e09a04b023b4016009104702301117c0b005782a814c08e9601b006002d0150033a01b00d00648310111a00a004882381180888003c41d80e806802c2000f107703a01a00b0e0060028413c09c0484001fe0fa07b037817dbc0be050027c12c08e,0x13fe13a7135012f912a2124b11f4119d114610ef109810410fea0f930f3c0ee50e8e0e370de00d890d320cdb0c840c2d0bd60b7f0b280ad10a7a0a2309cc0975092b08e10897084e080507bc0773072906e00696064d060405bb0572052904df0495044c040303b90370032702de0295024c020201b90170012600dc009300490000) else (if page < 14 then (0x11e01f00dc03e01a00c804401dc20bc04e826812808ce20304083fe0fa07b03b81c20c105f504076030016808003a00b8f01fc0b603b010007c02dc408083cc1c20b804e8267880f3078037019c09e0384b809e03e01800bc054026be02000fa07403881ac077e60be05e02dc1520990454b007803001680a8022005f306c030416c09e04e82663803c0100074034011002c7809e04101b807c034019bc02000f207603a01240711002480c004001100700325a04a015006801c00c005c4409402a00d003801800b8e017007602000f80740292803400c005200f003c600b001f00c804400fd00b805802a4148087fe07e03e01c0081020dd82c015a0a4048822fb583cc19a0ad04e81f2000ff07983c017c0ae9601b0078030016808e000f907983801700988003f41f40f906682efb817c0af05502a411de60be05b82a413e087f305f02dc13e09901b4001fa0f307002ec139c20cd05e0274134091e106482e0132096048c980cc02e014009c00dc4079833815a09efd07983c419a0c18003f41e60cd05df8833415a0a904eff83cc1e20c1057ef827813809b0456082741320960447302d815c0a70437202b01500a50426a027013009504271019e04fc004001e40ec05802080f807802000c805b0010006102f01700a004101f00c00418006c02080ec07002f01680900411e02f00f806e02000f80680331e03f813c07c02000f80680232c02080b405402400e80463004901c008003201600a5e010007903a015c070017bc02000f207402f815c0710007f83cc1e00de067027ef008003c81d80ba05501c46006e02000c805002200797010406e02f015004400f2e03700f806002f013002e3807d030808003a0140065f010007d03d01d00d803c,0x13f1138d1344132112cb1274121d11c6116f111810c1106b10140fbe0f670f100eb90e620e0b0db40d5d0d130cc90c800c370bee0ba20b580b0e0ac40a7a0a3109e8099f0955090c08c30879083c080007c30787074b070f06d30697065b061f05fc057204f50485042103bd0366030f02b80261020a01b3015c010500ae00570000) else (0x1cf8ddb1801c00800320130047803901800b405902b0150090012f305f02a007402800f0072aa04400a004d01780a4040011e106f02f813e09d04d023b880e104f827411c087aa8049008802801355009e0110078012aa04400a004f02280c00400110067b02ec1700b7053027c06da807402e01580480140060024d816c03e01c00dc04c013e203c419e0af056823bc41d80bb05782b4149abc1b40d606a01fc0c205f02a554017804401e004be05b827c13a09a04c823a2005002780c005a020008802e20050018008002200e002c400a004f01800a4040011003f6a381c001f20f307882a6800c003f810407803801800823c05e02780f804001f00b0047b81bc0d0067832810e04ee060e403901a80cc064a082000c205e02a80f00700320120083b501c80d406603201680ac054aa812e09402b80ca03e01d80e006e03001780a4023c081e605a02b0152f808003e81d009a04501e00363c06102d80f807602000f803a3c06102d80f807602000f805a3c05e01f00ec04001f00e805a3c07f03080f804001f00d003b841600910470230111c20cf05f027c12c091fd07c83d81c20d805c47007802000e8068028011005f1023c07f02d808003e019d5c1c5032eec06d03581a9abc23c0f302f015007c03700f807403600ec6c0b605700d805dab819804cbf00ac0165f805400a357033809db081a8054db60da02d63405b00db1a02b805db641c00da030016a7406b02d80f807803b005f1025011802c0104052019008f102fc11e04001fc0ae02000fc780c205701f00dc04001f00d4600b005501b808003e0198e00f004001d00d0064019ac019c0ae02700ba5c07f03580f806002f015003af008003c81d80aa04501c55408f00f806e01f00d0064022004,0x141513fd13b3134412ee1288123211e811a9116a10f710a1103f0fe80f9e0f550eef0eb00e5a0df60d9f0d3b0d230ce60c820c1e0bc80b7c0afe0a9809f109b2094e08ea0886082207be0775072c06e3067f0628060305d10544050504e004bb04960471044c0427040203dd039e034702e3027f021b01c4016d012e00ca00730000))) else (if page < 16 then (0x25003801800a404c011002cb0076030016809002200b9601c40d603b01800b4049e20ee05f02ec15e0ad0535e010007f03c81d00d0037a001f40e204101f00e0040011dc060827413208c8003841820be05c02c013b8d01ec0be05c02c812c036e283e41e6041e283f41e60cc06402e0039fc0f305b02b008203f01675638b83a81cc071037813f701980bc056028013a09404802138103cc0c205f02a013ffc1e60b704f826406dc0c1f80f303881b40cc064dc05001f00c005e026010004401c008e283cc1c20cf06603201600af0087160e283cff81e60b6057010407fc20cd05e0274128091f3057013c02200f0027e03cc15804101ec6007002000c8058022005e203e4123fa0f9079838416e099e203cc1780af056827c1232808e00f0070030014809804001d00d00165803c01800b4054009002fe83e41d00e106482e3fc1f20f307882f815f2e03881ac07c03b01800bc04d5500520190050026f808003e81e80c205501e5f02dc15e0aa054824411df00c005e02a013008003e01a00b003b8807f03e8083e41920b705782a4148088bb05782b41480910464b80e206e01f00dc05e02a014e3405702a006e027c6c5d105702a006e027aa802700680280138d015c0ac01d80af880f305202741335f81e609000875638b83cc0fe071037d540148044014009f907983a01c20b8aa814e08802100dc05e027813408a0300100044009c80c805a02b0150098048022804800955022004f02480c004001d008d5400c8044014009c6c5d107602ec05c02c0146b032e8714098048d5c1c502601238817e08f02000fe05b01f008003f2c036013407803001680900232801c00c005202300472030017c0b405602a013803c012aa804d008803400d1802c00e0040019009c700fa05b01d808003a019,0x148a143313dc1385132f12d81274123811e111881158110110ab10520fe20f960f4d0ef40e780e070de20d990d500d070ccb0c740c510c080bb10b260acf0a860a3d09d9099a094308ed0872084207ec07a3073f070006b40675063605f905c7057b053c0500045903dd0377033802df02a0026e01fd0199014f00e000a100570000) else (if page < 17 then (0x8f01fc0ae037010007c0357803c81d00e206102480e23005801b808003e01900a5f010007d03a01840b603bf305f02dc1600a9052021f880be057827c13a091f305f02ec15e0ad01d7101e60e1067827c133e20cf05d82bc14c091d5e0e003f817c0a801fe202c015e0a004f821eec1600ad0520274117fe0f105d82bc15a0a68c01840aa03700f80665807d03280c005a02a9401e40ca030014809a3005801b807c03a019fd07983701980bb0565e00fe07d03c812406fcfc1fc0fc03f01f2e9027012001c0086482dc13e09d04cdd204f024003c010ba4098048006002174813c09800f0063c41920ad05482679f83f01e007c03874107802a00e0028e820f005701c005dfa0f3078838419bc0c0472e039019009e03e01b80c005e02a011004801c00a0025f823c0fe05d81fc0e206e03080f807601f00c805afc0fe04001fc0fa06e03201780a803e01b808802580080037010407c03c01c00c005e02a0076002000e206e036014008203e01e00e00612e08f02dc0dc03701800bc04001f00d003af812c05d82000fa07101d80c005a01baa8110042014009e0450180080022008c004001b808203e01800bc04c0200074001c40dc06802680f806002f013003a000e206e036014007c030017809801d0007f02e010406e030010007403401494046016e06801b80c005202000c80225811c01800b405402000e8068023e60d005f02f01760b005002441177e05b82000fe07a01b807c02e00f8002080f807002d00e8068028011bf02000fe07603701ac07c03b9700f8076030017809802200be204b80d603e01780a403e0119701b808203e01780a802200ee405a02b0088032015005001b8814103d80c005e02000f803b880e004001c40c0030017807e5c07103580f8076030017803a5c06e01b80c005e02900f803a2004f02480c0052020008803a80080038810406e02d010007fe81d00e206102f01340780208e01840b603b01000740291e02f00ec04001f00b003a5007902480c005202400447807c02000f805801a00b,0x175416fd16a6164f15f815a21558150f14c5147c143013e6139d1354130a12c01276122c11e31199115a111b10df10a0106110220fe60fa70f680f290eed0ed50e230d7e0cd90c4f0bc50b3a0abc0a3c09bf094208c5084807ca075906e90678060805a4054004dc0478041603b2034e02ea0286022201be015c010500ae00570000) else (0xbb05802b41540a40466002400b004f024810407c030010006402200ed5e0fc03881b40cc064016e702000dc06102f013c092045018008002200ea082000c2050027813408a030010007c02200ee807303041700b605702b41537f04001c40dc06102f013408a0300105c0100071032814008a03080034010407c03c01800a404c02000463405b02b808203f94019408a03801800a404d8d016c0ae054009e5807d03880f006002d01500a6000c105f02e015a0a905070307503981c806a03301930016e09e02f010407803701780a803e011aa814103400f007603801b80b40520119b04a016c07601f00dc0600290130022000fa074038817005a02000e80680232c08e02b008203c01680a803a01a008d04100071037012408a030010004401d80080034010407c03c01800a404c024aa81100420140092030010007402200ebc04a010007903b01c4070030014809aaa071025c12c032810405e02d008f102fc12e04001fc0ce03e01800beaa04b807c03701780a805201100255409400e0060029013009002200ae205e0150079038816008203e014db82000fe06b02080ec06e030017d5409701b807c02f01680a401c0048003c81d80e806801800a404c024c003a010407c032018009003a019c003c81c40dc05002080f80780299c03a80c005a02a010007403400c96047006002d015008003a01a00671025811c01800b404001d002c4410007d030813406002d008d540e200f806002f01680a40237c09602000fa06b01d80c005b55022004f02480c005a020008cb80dc04f01f00dc05e029008c6013005f02b80dc04001900a4b80e206701f00dc06002f015554088013c08a030010004401ffa0cd06082f015a09d03e0106f811c04001f40b603b0100076f812c03e81e80e204101680abe010007903b01940600290137d03a01c40dc06102680f0061c40a0815408202400f80765007102480e0052024008e7832416e0af04b022010f7004001c40ce05001780a65806c01800b404801d008cb00d804d01e00b40520119600f005e02d0120044017c40a080f805e02d01480465c07f03380dc06002f0154700b803b010007c03a00c8e00ec04001d00c80440177003e81c40dc06802800c38811e020807c0340190075e010007f03c81d00b0037,0x1a0c19c3192c18d3183c17a4174116c3166c15ef15b01559151a14b6145f1406137c12fc127e120111831105108810080f8a0f170ea60e330dc00d4f0cdf0c6c0bfc0b8c0b1c0aac0a3b09d70973090d08a9084307df077b071706b1064e05ea0586052304c1046a041303bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 21 then (if page < 19 then (0x3f81f80f90600046e8169c045748b52022ba45a704f008803d7609f04d8218109c20bb05b82bc14e09f047021006f7e02500a804c02400f2071018009b8a0fe07c035817c0bb05c02dc13e087d8060828013209604a5c010007103701940a0030f406082e01640ad054825230079030808003201600479030817807c037014807c0320110076e02f00f806e03001780a404001f00c803a2006102680c005a020008803a2005002080b404001d008803a3c05e01f008003e013d006782bc15a09104602223807d03080b404001d00d0047e813c09a030016808003a0110075f010007d03a01b009a01d8f00f804001f009803b5707142c008003e818409e02000f8076f808003e81e40d805b020eae0e2814409e011d5c1c50b802b010007d03881b809e030d5c1c50a082000fa07901e00e006002d014d0018004101f00f006e0300106ae08c01840aa01f00cde025008003c81d80ce030014809be81e40e204d022810407c03801480826c0b603b00f806e02600b44009e04d01800b402200e0046b032e87140cbac0cba1c5028813c023ac0cba1c5002fd02f81760aa04d00eb7c16c0ae02080fe5803c01800b405401d00d8057fc1be0d405b02b808203fc6c5f905b02b808203fc6c0b6057010407e01fbc02000fa0790340160071a20c906282e01600a90526483141700b0054829814900078832418a0c105c02d81600ae05682a6c008003c81840bc04902080478185f82f817807201fc0fa07903901900bc05402080f80440128801c40a0029010006402200e8e017004001d00d003358197438a055a002000c204101f00e006001de283000a200ff405e02dc1640ad05482523007902a80dc04001f00cf1018008003c8194082030014f1018007f03c819408202000a6801f00dc06002f01500a404800ee2030015c07f03c813c082030017803a5c03e01d80c005e02d013003b880f3056827c1177e03880f305ef101f40bc0578268117ab838a005,0x166a162e160915e415a5156914f91486140813bf1368131212bb123f11b6115210ee10a4104e0fea0f7b0f240eda0e5a0e030dc40d440cb70c530c070b960b1a0ac30a5f0a2d09e109af0966092a08c60870082407d80781072b06d5064a05e6051804b4046a043803d403a4034e02f70293022f01c0014200de00a1006f00250000) else (if page < 20 then (0x28208003c81c40ce03701800a72418a0b805802b41520a688014009a030016808002200eed60fe07e0204083ab8aa81c5088013c06002000c804757071428208003f81f40f407901e00deaa011403a011006801a3004901b808003e01900a440092041016807402200ed5c1c50a082000fa07903b00e006002d01500770010006102f014009204502080f0070030010004401d2c03600f005a02a01200463805c01d808003e01d00ccb008202d01500a403a011aa812e037010407c030017806c02e0110070012aa05040bc050027811407c030010007c02200900271017e0afd6065d2aa071422004f02080c003a0110075d02aa071017e04101800bc022004f605f02dc14c09601b5d02aa047817609d04d80f80400160088013581974aa81c5088013c06002000880225011805b80dc0600290100064022005e203d817c0af054825b880de04f826812c08ee203901a80cc06282125011804c00dc060029013007c032011e203cc17a01ce203e817c0bc047822fcc1e009e04801840a201ee20504100079030815407803801000770017e06102a81063805c020808003a0140067f03f41f40f807a038019a0c005e0277e41ec0f407883241800b8008c041f20f106000472e02fc13e03a0175b8178082037017808003e011bc02000fe0790308154070037e204b823c07701f00c005e02000f8047880bf05ede010007f03c81600aa03801be002ec16e08003f81b80bc04101f00ec06e030017d540e205040a003e01800bc04001f008803b880bf04ff101fe0bfff07983b819e0be04fc001c40dc05d028013408a030010004401d5006802800c005202400f806402200ec0040013c08203e01e00e004001f009e0013c08203e01e00e006002000f804f0008203e01e00e006002f011808001dac0cba1c50b002000c205e02c013c041fe0fc07d03e01ec0e006f033c1800bed604f026012e089a001e40c204101f00f00600209600f005e02d015004400bc405782a414c091047022f1a02d813c04101fe34057027808203fba00900085d004c0062e8027803d74013801c,0x17d2176e171816b4167516021582153614df148813ee133d12e6128f1238119e10f710d410470fd40f8b0efe0e7e0e000db60d6c0d220ca40c740c2a0bd40b560b1a0ac30a4609e309a60967090408a0082207ff079b06f7066a0647062405db055104d4045703da035d02dd0260022401c00169011200d30094006f004a00250000) else (0xde06783041760a004f8264109abc1e00da06b03500e1740130037011005c014004b0009003881b809a03701800bc05202000f804802200c0027101dc0b005782381097401820a100f0062e915541e00980380062b813c07f030817c0a802eaf04f823c109c405802bc14c09f04302133c13e08f04257e2aa804ac015541200120086782bc11e084af048823c109140860426c02801320960445e026c0b604001e40e805701f00e006e026be02000fa074038818409a041e283d817c0b805b82c814d820b005682a411e084bc04d816c08003c81d80d003e01c00dc02d0007903881b80c205e0280124060020bf05f010007f03e81e40ec06e02d80f3fc1f40f9077037817d2e03700f805e02a014803a000ff07d03e01bc0d605f02db0010005002080f80600200088038011800800280104078038018008002200e0044b80ce04f01f00c005e0290075d006002f417607202f015008203e01b80c004402000f804801c004d841c506a5d008e027813809802e0104077fc0fc07c83c00820300100046fd17441580a8012c7009a03b010007c03a0149701b807c02f0150098023c0c1f80f303e81c40da066ff07c03cc1de07802700ba5c03e01800bc04600ee0617007f03c00d806802080bee8155023c0bb04d822c10c08402080dc05e004c6812e06082ec13409601f00e806c030017803a3003801b80a404001f00c8016f816e0af05682a815208ee203e815e0ad04d6001840a004101f00ec070030010004401c008bf02000fe07a03c813c07c037c004001fc0ec06e02f010407c0300105e010007903b019408a038bf01fc0f407903b01b808203ee203fc1fa0f904f71023c03e010007c03a011003c700c205b01d808003a00cd6065d2aa071418008002080e006001d008eb032e955038a11002780c0052020008d5408e81b00c204d018008003a011fa079030817809e04d0168082000fe07903a01b80d005e01f00df8183c00e1c502680178a0f0070034419c090c105c02b41520a604455409601b007803b01800b4018006,0x175816f516a91650158f1545150614ba1464143513de13af138a134b131c12ed12cb128f120411a01149110010750ff80f7a0f310eda0e760df90d6f0d0b0c300c0b0ba50b420b030aac0a5509fc09a6095c08f6085c07c2075e070806cb063405d0055304fc0498045b03f703a003130293022001be014e0129010600bc00730000))) else (if page < 23 then (if page < 22 then (0x38814107983c41c20c005401e408202900e8064022004fe07c03cc1e007e03480a7880fe07e03cc150028e203f81f80f304e00738817808c02000f20680308080033c4060010404001f00e8064023c408f0470180041018007c03a019008f1023c02000f806402200be204a02300fc07c03cc1c00a803e0104032011aaa1c407c03cc1e00c005400f8060019008f9830015003e01d808c032011aaa0f305600b2aa071025812801680a404c011cba1c507983000c205faa812c09400ec07002d0148098023abc23811807982700c205901d80dc03a019d6065d0e283000c2051ed611e079833c17c0af03080f807601f00e805bb587101e60f106781840be01ff305f02dc14c099043f101f40bc0578274117e60f105c02c01520a6008802400fc0c1e606f032013c05fe6021d6065d0e281f40f207103701840a003c0180067cc15a0a904e8267fc1fa0f307082772e87142e00f307802000de04f02400c3f01f00f30780204083c0c2820f305d81f40f207102080ec06e02df306f034019e0a004f0270136099048823809dfe0f3070833817c0ae04fdd10e203cc17bc4079838419e0a004f82478a0f307001fc0be04ff8079838016e09f04e82671a07141fc0f305882440fe06fc003f81e40dc05e02080f807803801b80c3e01e60bc04e82040fe041f306c83141780ac04c8250112087e283cc17e0ae04f813c074011007f101e60bd0480043880fa07082bc13e09d04275638b83cc0fe06f027f0207981fc0be054027e5c079830413e03a00e79830417609f04e80eb4383f41e60bc04e81c40da02df305f027c13a09001d00431a83cc18007f03c81900a804f02080f807803000ff6a07983000fe079038810407c03c01d80dc06001fe283f81e60f0037813ff41e60f107082775783cc1c00608003f41e60e105e0277f41e60e106082f013bc0c2fc1780b803cc0fe07903b01c40d803e01d80e0061e60c105f02ec13403adb41c506b03500ca0569401c40ca04101c00a404de20ee06802f815e0a00488213880ee05802bc13e084bb05b82741320910426f033c17c0bb05b828013e084,0x18161764170e16c4167a160915a5152714d0143813ab1348131612b0126411f111641118107e10180fcf0f850f150ec90eb40e1a0dde0da20d220cd90c4c0bb50b5f0b2d0ad60a8c0a3609d0094608f00880080f07d2077b072f06e30697064e05e8059204eb044403fa03be038c034202f9024501fc01b0015900f600ac00630000) else (0xd860fe079817c09e01ffd07983c41820ade203f81e60ee05802bffc1e60ee06782c015e0ac0548244115c5079838019e0af03c81840ba05902600a002197438a160079838010007902f014009e04df306783141600ad05002478a0f305f02dc15e0a9c004001fc0f206e02f01040780370107883a819e0b005782b0152091047021ff81f00f3078830017c0b005782b0152091f3078833c1980b005782b015009104465d07f03cc1e20cf06603001600af05602a0122041e283cc1e20ec06683001600af0547f03f41e60f106683001600af05478833c17c0b00578298109e60f106783301600af05602a7fc1f20f307882a75783cc0be054027807f5783cc1c008003c81d00c205e02d01500a0037fd07c83d81e20a9e283cc17c0b7054825bcc1760b005682a814809e04a80eb5787102f00f307882000f206102f80e35783cc1e20e106002f015c0ad032015009e04101f00e3f41e60f106602ec15a09cff07983c41c20c005702b7f41e60f107082f015be6085ba055507c03cc0f1d001e7dace061c407983c01c20ce05f02780f2071020ff83f41e60f105f02bf5783cc027e20cf0578244118088ba055507983c00e1abc1e60e003c81680b3c407f83f41e60f0070f0307981c40de064027eaf0e203cc1800ac054026008203000c7030e203cc1e20c004c02000f204101800b405202400c5e025008003c819c06e030014f030e203cc18008003e81e40e204101800a7880f307002b0150079038810406002900cf101fe0f807983c01c00ac05401e40e20410180066aa07101e60e005401e40e204101800a403369c3880ff07c03cc1e00ac05401e40e204101c00c2d383cc150028aaa1c407f83e01e60f005602a00f207102080e00600128c03e01e60e001c0064027fe0f3070833c17c0afba055509d04780b603e01e00ec04001f00b7030e205041e6079038810406002f014eaf0e203e01e60f0054010406002900c802f1a155038814107982b813c03e01e00c0009c407882b4153c407982f412203000cf101e60f105c82c015e091e203cc18009c03c818408202d0110074032004ba05a70e204b81e607101f00c005e02600f5a707982b805d7803c81d80e206502080e3cc0d406401b80bc04e00a00255507982a0050022,0x19cc1980194418fa187d17e51758170216b8163b15be153414b71410139f132f12d91276123a11ee1154111810ce105e0fde0f2a0ed40e7e0e350e200de10dc90d2f0ce60cc10c780c390bed0ba30b570ad70a2309bf093208a70802077506ce069c05e80591054804bb043b03ae032102f102a7025001b8012b00f900a2003f0000)) else (if page < 24 then (0x55408f83cc0dc05001f00bc02200efd07c83cc1e20e006002ec16e011f305d82b8021c0caa812e07981b80c803e01b80bc01c004ff07983c419e0bb04ff141e60e006002000fa07903081780a0041cba1c5079838018007d020e5d0e285f81fc0f304001fc0fa04f01f7983041780bb05702b013e03a9683cc1780bb037017007c03a017807401c00ccba1c507981a80cdc507981a80cc05a02b7020e285f81e60c005702000fe07903581078814107f03cc1c008003e81e405bc407f03f01e60900085d0016809402400a0036340e203e01e60e005702b015209802080bc04bc407982000fe07903681840b805402080bef008003c81d80da06501c5e025c12808003f41f00f3078830017607f036010407603701780a7880fc079830015007f03c80bc053c407f03f01e60ce0277101fc0fc07c03cc0f1dace041c407e03e01e606102f01071a83cc1c00c004001f40f205e01f00ec06ffa0f307883801ba0bc05682a81232c08e03f41e60f107082f01760ae05600f007602ee203cc17c0ad05482478814007981067406b02d80f807803b015007f8817e09704781e60f006001fc0f2070017807c00bc0c38814107f03e01e607102080befc87101fe0f807983c01c20cf06002f810004101f71026c07902b80f807002600ff02079804f579740aaa0f3ba01c407982f8122015002eaf0e204782300f3030815003e01900a7102820f304f024010006102f01540780380085f90e204041fe0f307803841800ae03700fb5787101e60c005d81fc0e2041017807c00bc407983b81bc0cf05f02f017608be283cc1e00c005f82ec13a041017807fe01e60f005e0274102041e284781e60f006002ec13a07002080f805e01fe284781e60bf05d82dc1540a6027807c01dc507c03cc1c20be05d827c12397438a17007982000f2071037013f8817e0bc05c01e60ae03f81e40e20410177141e60f006782ec13e06f027e5d0e283cc18007102080f805fc409701b809e030017801ee016007e83cc17808003881840bc04f017fc03cc1e00be05702040e2041f305e02ec16e0a904f80eb880f304f81c40de06603200bfcc063e60c1050827c12b97438a0f307001f40f206c030817809e04801e7f83cc1e20cf06082fbf41e60f007083141820acd6065d0e281c40c2051e040f303f81840be0548003081780b8050010007403400c,0x1adb1a6819f819c9193c18f31868180f178f172c16941655160b157e150d14c3147713dd135212fb122211b11167111d10aa101d0fad0f080ebe0e8e0e2a0d850d120c6b0c070be20bb00b570ad70a3f09b2092508b4083607e0074806bd065905e6055b04f70491043a03af034c02f60292027d024101a7015e010800bc00700000) else (0xd5c6342fc1740b501c40b0050425c12c07e83e81f00f407983c41c00cf06002f01760b7057027c10806102f017008203e01e00ec06e03001780800238d03880f305702b00d804100900475787101e60bc05d82b80c204ec6a1c407982f01760ae030813b1a84041fe0f307883801800be01f00ec06e011d5e1c408083fc1e60f005d82b8158061d5e1700b004e81fe0fd07982f817608003c81c40c205f02800f807803bf305d82b8081abc2200f304c014009e049016804401dc407983b81bc0cf05f02f01760b8054e5d0e285c01e607f03c81c409f97438a17007981fc0f207102780bffc1e60f0070830417c0aeba05540e204b823c0f305681b805e0110070013b587101fc0fc01055407982f81780bb0370140074037017807402200e00263407982f817008701b63409602b815803b018009003a011,0x9c807e90776071006aa0610059004a8047903f9037b031502a2024c01b2017300bf00730000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1554 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9154 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000001000000000000001000000000100000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000001000000020000500000000000251a000100008001188040008000001000000002500000025881800100020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9155 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9155 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9155 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9155 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9155 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9155 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9155 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9155 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9155 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9155 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9155 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9155 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9155 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9155 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9155 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9155 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9155 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9155 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9155 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9155 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9155 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9155 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9155 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9155 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 18, refAt (1536+i.val)<9155 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1554) : refAt i<9155 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9155, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1554) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9155, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1554
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x111812a804461152011184c7804460a32011185c8804460cae0111851b8044602220b028077c129c01df04a30077c1c5c01df02850077c2f1c01df0b8f0077c2d0c01df0ad10077c03bc0da30c070368c28f40da30bd30368c1b44102b038f040ac0f8c102b04cf040ac0374102b07bb040ac0b24102b07bf040ac2f94102b0545040ac1c8c102b09a7047041eee094e07bb825181eee0e2e07bb85e381eee0b8a07bb840d81eee0f76081582a282056134e08e083ddc2e3c0f770ad103ddc0084135100ef8253803be094600ef838b803be178e00ef80aa803be013600ef804a803be098200ef81ed803be0b8a00ef825f803be097a00ef85c7803be15a200ef8224803be088a00ef8223803be0e5600ef83bf803be134a00ef8365803be052e00ef81f1803be112a00ef840d803be11c200ef84c1803be162600ef8010803be136a00ef807781eee102a07bb839f81eee0eb207bb806e81eee141207bb842581eee0f7607428470c12fc11c30b470470c1b0411c3090705304206e0e2e081b82538206e178e081b80508206e013e081b82608206e07b6081b825e8206e0f4e081b83918206e0d0e081b84c78206a112b09a5044ac128c112b0bc7044ac04ec112b04bf044ac2e3c112b0b47044ac0b24112b0b39044ac0374112b07bf044ac1514112b09a3044ac1b04112b028b044ac2984112b0657044ac241c112b0119039141efe178e07bf804d81efe098207bf81ed81efe097a07bf81ea81efe0b8a07bf837d81efe171e07bf856881efe004207bf84cc81efe12aa07bf84be81efe093a0a6881f1c129c07c704a301f1c1c5c07c70bc701f1c04ec07c700a101f1c027407c704c101f1c0f6c07c704bd01f1c0f5407c705c501f1c2e3c07c7044f01f1c113407c7044b01f1c1eb407c7072101f1c1ffc07c7081d01f1c223407c7072301f1c1d1407c70b3901f1c037407c707bf01f1c225407c70a8901f1c238c07c70bbb01f1c29a407c7049d01f1c25f407c70b0901f1c00841461005d860a801760df6005d85fd8017607c6005d802e82386137208e184bf82386134a05e6802ec129c00bb04a3002ec1c5c00bb0285002ec305400bb0bc7002ec028400bb009f002ec130400bb03db002ec1bec00bb04bf002ec12f400bb0bfb002ec2d0c00bb04b7002ec115400bb0453002ec017411c307210470c2c4411c307a70470c1c8c11c306870470c263c11c301670470c206c11c30b450470c0b2411c30be50470c269411c30bf70470c265411c309830470c0a0c11c102c982d580b26059209b3824e829a2103704a7040dc128c10370717040dc1304103703db040dc2f1c103705c5040dc12fc10370b8f040dc2d1c10370499040dc276c103706c105894059e02ce081b80b58132200bb04a7002ec128c00bb0717002ec305400bb0bc7002ec051c00bb00a1002ec027400bb04c1002ec0f6c00bb04bd002ec0f5400bb05c5002ec1bec00bb0bfb002ec2e3c00bb026d002ec012400bb088d002ec1ffc00bb081d002ec1c8c00bb0745002ec2d1400bb016b002ec2f5c00bb0911002ec2cb400bb0adb002ec26cc00bb081b002ec0174137b054504dec2fdc059509b38227826ce089a09b38225826ce11c609b38266826ce071e09b385e8826ce097609b38141826ce134a050683a2c2e3c0e8b0b4703a2c132c0e8b0907058940f8e094e03e3825180f8e0e2e03e3814280f8e182a03e385e380f8e02b603e380a380f8e014203e3804e80f8e012e03e3804c80f8e098203e381ed80f8e097a03e381ea80f8e0b8a03e3837d80f8e097e03e385fd80f8e171e03e3822480f8e088a03e3822380f8e0e5603e3822780f8e089a03e3822580f8e0bc603e385fe80f8e050203e3861180f8e07c6074584de81d161842074582e681d1616220745814b81d16047a074583d681d160e42074583ff81d161572074584d981d16071e0745802e81d16099a0745856d81d16071a074585a281d16119a074583a282c7609ae04d4856dc2f1c15b70147056dc027415b706fb056dc12f415b70b8f056dc112415b70445056dc111c15b7072b056dc113415b7044b056dc244415b70b2d056dc135c09a9005d81fc8017600ba0adb84be82b6e11960adb824e829a2136704c704d9c12ec136709b305c142ae6178e0ab980a382ae6013a0ab9837d82ae609820ab9825f82ae6097a0ab985c782ae6089e0ab9822682ae608960ab983aa82ae6098e0ab9825d82ae612220ab9859682ae6118a08e284dec0a14137b04bf04dec2b44137b03a704dec0eac137b0bbb04dec2c74137b02b704dec190c137b075504dec0ae4137b0adb04dec2ae40a8903e382f180f8e050203e385fd80f8e050a03e3860a80f8e0df603e3825f80f8e17fa03e3838b80f8e08aa03e3822880f8e051203e3831f80f8e052e03e3811e80f8e137a03e381f182f7605960bdd85ee80b1a137b04a704dec128c137b071704dec0a14137b0bc704dec0284137b009d04dec1304137b03db04dec12f4137b03d504dec1714137b0b8f04dec2d1c137b09bd05efc2c4417bf07ad05efc1c8417bf07ff05efc207417bf0bdf0600c132c18030907058942f7e178e0bdf80a382f7e097a0bdf81ea82f7e14d20bdf85a282f7e093a0bdf84be82f7e064e0bdf84d982f72137b04a704dec128c137b071704dec2f1c137b00a104dec027c137b04c104dec0f6c137b05c504dec1bec137b04bf04dec12f4137b0b8f04dec2b44137b07a704dec1c8c137b068704dec2234137b072104dec26f417bf026905efc2f8417bf0bdf0600c1bdc1803059b04c0426f6094e09bd8391826f60f4e09bd8251826f6171e09bd822a826f608a209bd82ec826f6180209bd8392826f6137a09808611c178c184702810611c2fec184702850611c3054184706fb0611c12fc18470bfd0611c129c184704a30611c1284184707170611c2f1c184700fd0611c02841847009f0611c1304184703db0611c1714184704bd0611c2e3c18470b470611c2b44184704550611c1144184709b50611c308c0a89) (ReplayFast.packedGroup 3 0x4a3002ec307c00bb071f002ec017401df00ef007cc0a4c01f30111007cc05b401f3081b007cc1eec01f303e3007cc245401f300dd007cc035c01f30983007cc097401f304cf007cc1c9401f309b5007cc0e3c01f306cd007cc03e40a3306d9017c40f8e134e08e080b6c1c5c02db04a700b6c028402db009d00b6c130402db04bd00b6c2e3c02db07ad00b6c1c8402db07ff00b6c207402db088d00b6c1d140e45011182538044609460111838b80446178e0111809d8044601420111804f804460982011181ed804460b8a0111825f80446097a011185c780446168e0111859c804460f7e0111806e8044602da011182a28044607c6011184d3804460d82011184708044614c2011183d3804460e46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef84d7803be087a00ef8482803be088200ef81a0803be069200ef8253803be0f6a00ef8255803be069600ef8257803be0bce00ef8259803be18360c18802ec305400bb0bc7002ec026400bb04c1002ec0f6c00bb04bd002ec0f5400bb05c5002ec12fc00bb0bfb002ec2d0c00bb0ad1002ec115c00bb0451002ec307400bb04a7002ec1c5c00bb) (ReplayFast.packedGroup 1 0x5d860a801760b8a005d837d801760982005d825e8017617f6005d856880176050a005d802e803be0b5a))))
def a0 : List (Nat × Nat) := [(46,0x3880f305d82b80c204e), (179,0xed20fc07c02040c2041), (182,0x18d0aa81c40a083cc15c0a801f00f0070011), (356,0x2aa83f01e607c), (497,0x1c407982b415209f), (989,0x6342aa07101e60ae0548140082011), (991,0x2e815543880f302080bc03e011), (1037,0x6342aa07101e60ae05602a4082011), (1389,0x1cb03880f304001e4082029)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb430088c12dc022304490088c1114022304470088c1cac0223044f0088c11340223044b0088c0084022309b10088c2a6c022308110088c2c140223049b0088c1334022304d50088c1024022305dd026b4041e01de010782538041e09460107838b8041e182a010785e38041e01420107804d8041e0982010781ed8041e097a010781ea8041e0b8a0107825f8041e17f6010785c78041e15a2010784d28041e020e0111859c8044606fa011180b6804460ae60111840d804460516011181f18044613060111801080446106e0111803c81942020f09a50083c179c020f02970083c129c020f04a30083c1c5c020f0c150083c2f1c020f00a10083c026c020f04c10083c0f6c020f04bd0083c0f54020f05c50083c12fc020f0bfb0083c2e3c020f0ad10083c041c022305730088c04140223028b0088c2eec022305210088c25f40223049d0088c29a40223016d0088c206c022303e30088c260c022300210088c20dc0223007903284041e094e010782518041e0e2e010782608041e07b60107825e8041e07aa010785e38041e0b8a010785c78041e0642010781618041e1026010784be8041e061e0107824e8041e14d2010780b68041e07c6081a8077c129c01df04a30077c1c5c01df0c150077c2f1c01df0bfb0077c2e3c01df04490077c111401df04470077c1cac01df00ef0083c2694020f05e70083c2cd4020f02970083c08ec020f03210083c138c020f02c30083c0df4020f08130083c0dfc020f097d0083c0c3c020f0b170083c1274020f03330083c29a4020f03e3040d403be01de010782538041e120a010782518041e0e2e0107860a8041e0982010781ed8041e097a010781ea8041e178e010782e28041e0df60107825f8041e17f6010785c78041e0892010782228041e088e010783958041e089e010782268041e0c5a0107808380446064201118271804460586011181be804460706011184be804461782011180b080446023e0111824e80446086a011184098044613560111853480446061e011181418044602da011184d383042020f04a70083c2414020f04a30083c1c5c020f04c10083c0f6c020f04bd0083c0f54020f0bc70083c1714020f06fb0083c2e3c020f0b430083c1634020f02890083c041c02230bbb0088c30840223022f0088c1c94022301710088c0e3c022304cf0088c036402230111010bc0c9c042f097d010bc1274042f0a69010bc1eec02d901718253805c6120a017182c6805c605120171838b805c6020e017185dd805c6184201718251805c6178e017180ad805c601420171804d805c6013201718260805c607b60171825e805c607aa017182e2805c60df60171825f805c6171e01718568805c608ae01718228805c6097601718088805c61672017180b6805c6122a017181f1805c604ba017184c1805c616260171851c805c617860171817c805c6098e0171812482a4a022301610088c047c022300d9041c4041e178e0107809d8041e097e010785048041e1782010785178041e086a0107814381e7201df04a70077c128c01df07170077c305401df04c10077c0f6c01df04bd0077c0f5401df0bc70077c171401df06fb0077c2fec01df0b8f0077c112401df04470077c111401df05350077c2a5401df0bb90077c29f401df07550077c03bc020f016d0083c0414020f03e30083c2cd4020f09830083c2c4c020f0baf025d403e600ba00f9860a803e6178e00f980ad803e6028e00f9809d803e6097e00f985fd803e6171e00f982c7803e6089200f98223803e6088a00f98259803e609ba00f9829a803e6152a00f983aa803e601de00f9821e803e601f20107853e8041e020a0107859a8041e0b1a0107825d8041e0512010781178041e02c2010782698041e01b20107832b8041e08b60107808f8041e0ad6010781438041e020e011185cf8044609260111826380446086a07c28082c1d54020b0bc70082c0554020b01470082c04ec020b04c10082c12f4020b0b8f0082c2b44020b044f0082c1134020b044b0082c301c020b04b90082c2694020b05e70082c15cc020b01650082c090c020b028b0082c131c020b04090082c1bb4020b05dd0082c238c020b0a350082c04140cb500f98568803e60bd200f985a48301a01df05350077c1d5401df0c150077c2f1c01df009f0077c026401df04c10077c0f6c01df04bf0077c2d1c01df0ad10077c115c01df04530077c114401df04450077c112c01df00ef007cc17a401f30217007cc301c01f304bb007cc110401f3058d007cc2f2c01f3024b007cc211401f30a97007cc0a2401f309cd007cc03e4022307cb0088c2d5c022304350088c1414022306a50216403e60eaa00f985e3803e602b600f980a3803e6014200f9804e803e6097a00f981ea803e60b8a00f9837d803e6098200f9825f803e6171e00f98568803e6089e00f98226803e6089600f98263803e617b200f980af803e6028200f98466803e6118a00f98471803e6081600f98487803e60fee00f98440803e60dc200f981e7803e6050e00f9813f803e6092600f9834d803e60c1a00f98176803e6065200f980b8803e6075a02d28077c14d401df07550077c305401df0bc70077c130401df04bd0077c2b4401df04490077c111c01df04450077c29f401df00ef007cc03e4022307230088c044405270c070149c12e4052709a50149c179c05270ac50149c090c098d011183aa80446182a011185e38044602b6011180a38044602760111822480446088e0111822280446166a011182c6804460976011182a1804460d6201118124804461782011185cf814a201f30c15007cc1d5401f300ef007cc2f1c01f305c5007cc1bec01f30ad1007cc163c01f304b5007cc12c401f304ad007cc115401f304e9007cc03e402230c070088c2f040223058d0088c0924022306c502a1403e6134a00f982f3803e60ae600f9814582ec201df05c50077c1bec01df0ad10077c16b401df09af0077c241401df04410077c0d2401df0c070077c059401df05e70077c090c177d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xef85fd803be01de010782d08041e0e3e010782a48041e1772010782bc8041e02da010781f18206a01df04a70077c241401df04a30077c1c5c01df0c150077c2f1c01df009d0077c12f401df0bfb0077c096c01df0b8f0077c2d0c01df0ad10077c112401df04450077c111c01df072b0077c113c01df044d0077c03bc020f01070088c301c02230a3d0088c18b40223038f0088c1d5402230ac70088c2f4c022304cf0088c138c02230111010bc1514042f09a7010bc21c4042f0223010bc05c4042f07ad04b9405c6097e017182188304202230ad10088c301c0223038f0088c2f1c022301470088c02840223009b0088c1304022303db0088c12f4022303d50088c1714022306fb0088c2e3c0223) (ReplayFast.packedGroup 2 0x20f09a70083c129c020f09050083c128c020f04c10083c0f6c020f04bd0083c0f54020f0bc70083c1714020f071f0083c0dd4020f0ac10083c2ee4020f0bd50083c05b4020f0b49040d403be01f200ef8257803be095600ef8253803be094600ef802e803be182a00ef8260803be07b600ef825e803be07aa00ef85e3803be0b8a))))
def a1 : List (Nat × Nat) := [(119,0x3880f307802ec15c04e), (124,0xd0e1c407982ec15c04e), (130,0x38187101f80f3070833c0e2041), (131,0x18d03880f3078833815c09f0300138082011), (184,0x1c407983b81bc0cf05f02f01760a9)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa782228029e088e00a783958029e0efe00a780f38029e014e01ab84c0806ae156601ab825d806ae071a01ab83aa806ae02d601ab80b1806ae09c601ab854882162014f0b470053c112c014f02970053c03bc014f005d0053c130c014f01e70053c15b4014f029b0053c1114014f0c150053c1fb4014f043b0053c0634014f00f90053c170c014f01e10053c1c64014f01f70053c129c014f07230053c1c5c014f0bfb0053c128c014f09830053c0084014f04370053c174c014f0b8f0053c004c014f00a700d5c124c0357046500d5c08a40357060900d5c181c0357028900d5c16040357059300d5c0a2c0357026900d5c178c0357089300d5c0a0417d900f9814b803e60a720ac68053c129c014f018d0053c1c8c014f07170053c2fec014f04a30053c0a5c014f00ef0053c260c014f00210053c0174014f04c30053c10ec014f05d30053c0a6c014f02990053c3054014f0b470053c115c014f04550053c029c01f309ef007cc011c01f30069007cc03e403570a6100d5c126403570a2d00d5c1a1c0357026f00ec406360e2e018d85fd80636094e018d825180636052e018d8077806361306018d80108063600ba018d826180636086e018d821d80636182a018d83f6806360ba6018d814d806360532018d85c780636168e018d85688063608ae018d822880636088a018d821180636038a018d84b58063616a6018d8137806360356018d85308063604a2018d8369806360222018d80fc8063603c2018d80c68071e130201c783518071e13e601c780b78071e140601c781358071e082e01c783298071e14be01c780348071e040e01c7836f8124a031b01c500c6c0a5c031b043700c6c2d1c031b044500c6c112c031b0ba900c6c2494031b06af02214044608ae0111821b8044608a2011184b58044608760111854680446091a011180c68239201df005d0077c130c01df04370077c10ec01df05d30077c115c01df04510077c079401df0bef0077c239401df0b8d04b5400be094e002f8251800be00ba002f8261800be086e002f821d800be0ba6002f814c800be17f6002f85a3800be15a2002f822b800be08a2002f804c800be005e00ef80f2803be091e00ef85f7803be151a00ef84c0803be12d600ef8131803be031200ef812e803be090a00ef83988132a005f00a10017c026c005f04a70017c128c005f07170017c0174005f04c30017c10dc005f0c150017c1fb4005f05d30017c0a6c005f0bfb0017c2e3c005f04570017c1144005f044d0017c112c005f09830017c0084005f00ef0017c00bc022300f90088c108c022301c50088c25ac022306d30088c2d4c022305f90088c09bc022309fd0088c09ac0ca5002f85fd800be00ba002f814c800be012a002f838b800be094e002f8251800be1306002f8010800be0156002f8261800be0876002f82e9800be168e002f8530800be005e0111829e804460e32011180f0804460a06011180838123201570b8f0055c2b44015703990055c0e5c0c99002f85a3800be14c2002f812a800be0142002f804d800be094e002f8251800be0e2e002f802e800be0986002f821d800be0ba6002f860a800be17f6002f822b800be08aa002f82d3800be145a002f8343800be04de01d8800cc026c00330097000cc025400330299000cc2e3c00330ad1000cc112400330447000cc111400330795000cc193c0033064d000cc0064005f03990017c169c005f06d50017c00bc015700ab0088c0fa4022306610088c19540223078f0088c0fb4022303f30088c1c6c09c100ef838b803be17f600ef8253803be094600ef84c1803be004200ef8050803be013e00ef804d803be012a00ef802e803be098600ef821d803be0ba600ef814d803be182a00ef85c7803be168e00ef822b803be08aa00ef8223803be01de011183918044601f2011185308044604aa0111829e80446022201c780c38071e020e01c780ec8071e0b7601c781378071e145601c784c78071e0d0e05a68088c0174022304c30088c071c022304370088c10ec022305d30088c0a6402230bfb0088c2e3c02230b470088c2b440223044d0088c1234022309810088c0784022300130088c1a9c0223064d0088c2b5402230397024c4041e030e0516807cc1c5c01f30bfb007cc129c01f304a3007cc260c01f30021007cc017401f304c3007cc10ec01f305d3007cc2b4401f30457007cc115401f3040f007cc150401f301dd007cc076401f301e1007cc098c01f30491007cc1c6401f306ff007cc195401f30985007cc097c01f3016f0354403be038e00ef821b803be171e00ef85a3803be08ae00ef8228803be088a00ef8225803be084600ef84b5803be16a600ef8137803be035600ef8329803be14c200ef8135803be140600ef84fe803be02de00ef8221803be0d5e0504802ec305400bb0bfb002ec12f400bb04c1002ec171400bb0bc7002ec0f5400bb03db002ec03e400bb04af002ec12ac00bb04a7002ec1c5c00bb04a3002ec03bc00bb005d0083c260c020f07bf0083c05b4020f0b11040d4017601de005d807c80176095e005d825580176094e005d8482801760946005d838b8017600ba0107860a8041e178e0107804e8041e0982010781ed8041e097a010781ea8041e0b8a0107837d8041e17f6010785c78041e168e010780838044617ee01118535804460222022383d68088e02da022383908088e0ffe022384468088e0e46022384838088e14c20223810b8088e10e2022385a48088e0ee6022384c28088e12fe0223857c8088e15fe0bd2810bc0c84042f02c3010bc25f4042f049d053440446134e0111825380446120a011182518044609820111825f80446182a011185fd80446168e0111821880446162201118360804460f4e0111840d804460e46011184bb804460222021781908085e0586021784be8085e093a0a688088c2d1c02230a6b0088c269c02230bc70088c027c022304570088c1144022304450088c21c4022302230088c1dd4022309810088c1a8c022306950088c09a40859) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x111813780446171e0111856880446089a0111822580446151a011180888063e04c6018f80c78071e0f6e01c782f08071e04d601c7811b8071e13fa05f880d5c175c035701e102814029e00ba00a782618029e087600a782e98029e182a00a784768029e172609888017c3054005f005d0017c174c005f04c30017c1fb4005f018d0017c2e3c005f0ad10017c00bc014f00a70049406360876018d824a8063609fe018d80f0806361726018d837580636151a018d80c381232014f005d0053c130c014f043b0053c174c014f02970053c03bc014f018d0053c029c03570a8d00d5c14740357048d00d5c061c0a8100a782538029e094600a7802e8029e098600a7821d8029e182a00a783f68029e0892) (ReplayFast.packedGroup 2 0xc7c130c031f043700c7c2d1c031f0a6100c7c1b4c031f029b00c7c113c031f044900c7c1134031f044b00c7c17e4031f062d00c7c1194031f092900c7c080c031f04f50109404460846011180e280446086e011185a38044610d201118530804460da6011185518044616a6))))
def a2 : List (Nat × Nat) := [(12,0xaa81c50a083cc07c01f00c804401c00a), (23,0x6342aa03cc1760ae054813807c03c), (46,0x1c407982ec15c04e), (83,0x18d01e60bb05702a409c03f), (85,0x2200f3022804401c005), (119,0x4001e60bb05702a413e04e), (124,0x7c03cc1e00c505e02b0102041), (131,0x1820bb04e826411808b), (136,0x7c03cc18a0c105f02ec15a0a904e825407c03a017807c02c00e), (198,0x7c03cc1820bb0548104074039), (199,0x1c507f03e01e60f006782c015c0a9052023811404e), (213,0xe283cc1820bb05c02dc13c098), (267,0x5d02aa83cc1c0060)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x159839680566095e0159825580566094e0159838b805660e320159847480566094601598390805660282015984a28056611a2015982ce80566167201598092805660ebe067c8077c282401df00a70077c047c01df056b0077c171c069d00a785c78029e0cae00a7832d8029e01b200a7808580cba005f005d0017c130c005f043b0017c3054005f07ed0017c174c005f029b0017c2e3c005f0ad10017c163c005f044d0017c10dc005f018d0017c00bc014f04ab0053c12bc014f093d0053c246c014f04b30053c14d4014f07550053c131c014f00a70077c12ec01df015f0077c03bc02b3027900acc07ec02b301e100acc079402b3015900c7c2824031f056b00c7c063c038b009300e2c0444038b013b00e2c12e4038b059900e2c14e4038b04d300e2c23d4038b028702934063e02b2018f802e8063e0986018f80778063e03c2018f860a8063e03f6018f80fb8063e014e018f80178063e0956018f82578063e0966018f829a8063e0eaa018f82c78063e09ba018f821b8063e0876018f83f68063e0536018f85a38063e089a018f81f08063e07be018f825c8063e0b32018f83f58063e0a72018f84fe8063e0846018f852b8063e0d4e018f82078063a02b3005d00acc130c02b300ef00acc079402b301e100acc09e402b30c1500acc1fb402b3002f00acc12ac02b304af00acc12cc02b3053500acc1d5402b304c700acc029c02b304bb00acc057c02b3058f00acc24e402b3091b00acc24f402b30bfb00acc071402b303e100acc0f7402b304b900acc2df402b3033b00acc2ba402b3030700acc0cf402b3053f00acc1d7c02b3059700acc050402b30bf900acc05640cc901c585a380716089601c582c780716005e01c5825580716095e01c5826e8071600ba01c5814d80716088a01c582e180716098601c580778071603ca01c580f080716182a01c580fd8071603ee01c5813c807160fda01c58259807160a6a01c583aa80716098e01c5805380716097601c580af80716127201c5848d80716127a01c582e980716031a01c5821b8071617f601c585c78071615a201c5822a8071608a201c5804980716013e01c5805080716022201c5825c807160b3201c585be807160c7e01c582218071609a601c5814480716045201c582c0807160c0e01c5813480716051601c583c580716067601c5857480716067a01c583af82fe202230ad10088c2e3c0223015f0088c024c0223015b0088c0554022301470088c14d4022308430088c2cf4022304490088c111c0223028f0088c11140223044b0088c1024022309210088c165c0223068f0088c1d84022303090088c0c2c022307870088c14fc022301410528403be182a00ef802e803be0fda00ef8017803be095600ef8257803be096600ef829a803be0eaa00ef8263803be014e00ef825d803be02be00ef8421803be167a00ef82c7803be09ba00ef848d803be127a00ef82e9803be098600ef80c6803be086e00ef821d803be053600ef85c7803be168e00ef8568803be08ae00ef8228803be051e00ef8222803be089600ef8546803be0a3a00ef820f803be14c200ef82a0803be084600ef80e2803be12d600ef852b803be0da600ef843b803be031e00ef83eb803be16fa00ef8114803be097200ef8221803be07c200ef8357803be012600ef8246803be0d4600ef80a3803be02aa00ef80ad803be171a00ef853f803be050609208053c3054014f005d0053c1fb4014f002f0053c12ac014f04af0053c12cc014f05350053c1d54014f04c70053c163c014f04dd0053c130c014f04370053c10ec014f05d30053c0a6c014f0b470053c2b44014f044d0053c112c014f01e70053c2e24014f0c0b0053c2a34014f051d0053c179c014f0a090053c2a54014f041f0053c07fc014f02410053c2984014f05410053c12e4014f04230053c295c014f03e10053c1024014f06d30053c17e4014f027b0053c1194014f09290053c0814014f07910053c16cc014f02150053c0a0c1011002f860a800be00ba002f82e9800be0986002f83f6800be031a002f8253800be0946002f8053800be0222002f8017803be177200ef85a2803be0e3e00ef8103803be028e00ef80aa803be01de021380f38084e1712021386058084e0bce0213859c8084e042e0213814b8084e0482021381648084e08120213852d8084e10fa078e8077c305401df005d0077c174c01df04c30077c1fb401df018d0077c129c01df04a30077c029c01df01110077c00bc01df0b450077c2ee401df071f0077c081c01df072d0077c1c5c01df04370077c10ec01df0bfb0077c2d1c01df04570077c114401df04470077c111401df02130077c096401df00210077c151401df01e50077c2a8c01df0bef0077c03bc04470a8d0111c108c044701c50111c25ac044702010111c25dc044701890111c1a8c0447018f0111c05ec044704750111c05bc0447084d0111c187c14bd021380508084e0876021385c78084e03f2021385188084e0a8a021384be8084e03ca0213824e8084e0a3a021385348084e04de021385dd8084e05960213829f81942040f0b8f0103c2b44040f00930103c2644040f01690103c057c040f02170103c2ce4040f05e90103c0b2c040f03270103c29a4040f097d024e4071e15a201c785c78071e012601c7821d8071e038e020785d48081e03ce0b8880fcc2e3c03f30ad100fcc026c03f300a100fcc255403f30a3100fcc29a403f3097d024e4071e171e01c785688071e012601c784c88071e02c601c780af8071e070601c7854880b22022300a70088c129c022304a30088c1c5c0223005d0088c130c022304370088c09b402230c150088c1fb4022305d30088c0a6c02230bfb0088c2d1c022304450088c112c022303dd0088c0f7c022307230088c1594022309810088c108c022301c50088c2a8c02230acd0088c21a402230a570088c260c022309850088c0084022301ab0088c1c64022300310088c0444038f01fb00e3c079c038f056d00e3c063c038f092500e3c1abc0885) (ReplayFast.packedGroup 3 0xef8225803be088600ef80ac803be052e00ef80fd803be048200ef8127803be151a00ef828e803be0fae00ef8316803be01de018d82d98063604de018d820f806360126018d81448063614c2018d804a806360142018d82ca806360c32018d8551806360ada018d8284806360406018d83a6806360422018d813e8063604b2018d832580636016e018d81978063606b6018d82e580d3a02b3002f00acc017402b304c300acc305402b30bfb00acc115402b3045100acc18fc02b3028900acc03bc02b301e70365403be0fda00ef8263803be07b200ef85c7803be15a200ef825d803be0fae00ef80af803be012600ef804e803be014200ef809d803be028e00ef8077805660a6a01598259805661202))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18d8117806360b2a018d8140806360416018d82fa8063604d2018d80ac806360666018d84248063601ba018d8070819da02b300070401403be182a00ef802e803be0fda00ef8263803be07b200ef8017803be098600ef821d803be0ba600ef814d803be053200ef85fd803be171e00ef85a3803be15a200ef8227803be089200ef8226803be088a) (ReplayFast.packedGroup 0 0x18d82a580636171e018d85a18063615a2))))
def a3 : List (Nat × Nat) := [(23,0xf305d82b815204e), (83,0x2e00f306602a010007903881b80d8011), (119,0xed60fd07983c01980bb05b02b809c03c), (136,0x1abc1e60b605702780fe07d03c81900a804e02080f8078038), (172,0x4a00f204901800a4048011), (198,0xb004a01fa0f3078033418a0c105e02c015a0a804001e4092011), (227,0x5550a003e01e60cf06082ec13a07902080f8078038), (252,0x2e815542820f301f00bc03e00e), (259,0xba05550a003cc19e07902080f8078038)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11182758044609560111825180446095e0111849e80446127201118259804460a6a011185dc804460a7e011183af82932003b0ad1000ec2e3c003b0c15000ec0174003b07ed000ec07d4003b0495000ec1124003b0445000ec111c003b072b000ec1dfc003b0067000ec0364003b0093000ec0554003b0147000ec028c003b00a1000ec0274003b05d3000ec130c003b0001000ec2a34003b043b000ec1474003b041f000ec09bc003b0299000ec2fec003b058f000ec12d4003b04b1000ec12b4003b0b2d000ec0074022307170088c13a4022303590088c0d5c0223012b0088c12ac022304a30088c216c022304090088c2a8c022307910088c2fac022309810088c044c12ad001d85a38007614c2001d812880076171e001d8147800760b96001d82e0800760092001d800e804460ffe01118475804460ece0111826580446059201118204804460222014982798052607fe0149820181a02022303bb0088c0c9c022301410038403be0b1e00ef825a803be096200ef8256803be095200ef8252803be060609788000c019c00030c150000c0174000307ed0000c07d4000304950000c00bc000304c30000c1f6400030bfb0000c2e3c00030ad10000c1124000304470000c1114000302790000c07dc000301fb0000c079c000301e50000c04ac000301610000c0444000300490000c03bc0003000100a4c0e3c02930ac700a4c131c029304b900a4c12ec0293009300a4c05040293009d00a4c051c029308d100a4c227c0293094500a4c29f40293059d00a4c052413e9011183f680446092a011182c78044606720111819b80446066a0111839080446094e0111825580446095e0111849e80446123601118088812ca02c307ed00b0c125402c3058f00b0c1c6402c3036700b0c0d9402c3036300b0c12ac02c304af00b0c24f402c3091b00b0c04440965012b83f6804ae092a012b82c7804ae0892012b8223804ae088a012b838b804ae06b2012b81ab804ae0afe012b8294804ae0956012b8257804ae127a012b8088812ca00030b470000c112c0003056d0000c0a6c000304450000c170c000307ed0000c1254000307d90000c0a6400030b8f0000c2b440003028f0000c0124000300ef0000c0e3c000304c70000c27e4000304b90000c12ec000300930000c1024000301410000c0274000300a10000c028c000301470000c1fdc00030a1d0000c1c0c000300710000c2514000308dd0000c1ffc000307670000c0a1c000301110000c0eec000300010095c181c025709f50095c0a2c025701490095c1a1409e500ef85c7803be168600ef825b803be15a200ef8227803be089a00ef82ae803be0a6a00ef8259803be095e00ef8255803be094e00ef8251803be130600ef8010803be01de012b81c6804ae0992012b80ae804ae0126012b8050804ae0b96012b8407804ae080a012b809580586099a04d68077c2e3c01df0ad10077c112401df04450077c111c01df072b0077c1dfc01df044f0077c113401df00d90077c024c01df009d0077c028401df01470077c172c01df080f0077c2cb401df04050077c133409ad00d980b18036602be08588033c305400cf005d0033c1fb400cf01f50033c125400cf002f0033c130c00cf043b0033c1f6400cf0bfb0033c2e3c00cf04550033c114400cf00ef0033c0e3c00cf07550033c14d400cf0bbb0033c12cc00cf09010033c1c7c00cf04af0033c12ac00cf04a70033c1c5c00cf08ed0033c1c6400cf08e90033c128c00cf07210033c128400cf049f0033c080c00cf01fb0033c079c00cf01e50033c1ac400cf06210033c18fc00cf09830033c1c9400cf02890033c005400cf0b7d0033c063c00cf07230033c064400cf02550033c224400cf03bd0033c019c01b308c9006cc081c1689001580108005604b6001585c78005616860015856880056089e0015822680056099e0015828d8005601b20015853c80056105a0015800a8058602d2016185d48058602c203008101c00bc040701f50101c03bc040707550101c14d4040704b30101c12bc040704ab0101c129c040707210101c1c6404070c150101c23b4040707170101c0e3c0407005d0101c1fb4040704950101c130c0407043b0101c174c040707d90101c2fec04070b430101c2b440407044f0101c11340407051d0101c06340407026f0101c2df4040704cf0101c2e54040704830101c146c040700a103d7407d6005e01f5802e807d6098601f580f08154a01df0c150077c017401df07ed0077c131c01df03d90077c130c01df0b8f0077c2b4401df04550077c114401df00ef00fac178c03eb0b7d00fac093403eb06b300fac18fc03eb028900fac063403eb027900fac079c03eb019100fac12ec03eb015f004940646031a0191813c80646005e0191822580646168e019183528064600ba019182618064608760191860a8064603ea01918287806460ba6019185f78064617f60191822b8064608aa0191804f806460142019180c88080e03b2020381378080e038a0203810180816171e020581978081606520205800b8183a04070b8f0101c080c040b030d0102c0d3c040b002102e54080e140e020384488080e0676020385748232a038b033d00e2c0d6c038b0891019640646013e0191804c8064604ba019181408064615a20191813180646032201c583218071605d601c5817980716112202ec80c7c00bc031f044b00c7c2d1c031f06a500c7c0174031f04c300c7c10ec031f0c1500c7c0634031f01f500c7c143c031f05d300c7c2fbc031f045700c7c1154031f054100c7c0764031f019102484063600ba018d8261806360876018d82e980636151a018d828e80636083e05408077c305401df005d0077c1fb401df04c70077c0f6401df002f0077c130c01df043b0077c174c01df029b0077c2fec01df0b8f0077c2b4401df00ef00c6c1194031b06b100c6c124c031b029700c6c07ec031b01ff00c6c0904031b0a8d00c6c1474031b07d700c6c024c031b009d00c6c03f4031b018d00c7c107c0a81) (ReplayFast.packedGroup 3 0x51d000ec09bc003b0067000ec3054003b07ed000ec07d4003b0495000ec00bc003b0bfb000ec2e3c003b0ad1000ec1124003b0445000ec111c003b072b000ec1dfc003b058f000ec0364003b0093000ec0284003b001d0088c0cb4022303390088c1c840223032b0088c0c64022304a70088c222c02230b010088c12ac02230beb0088c24e40223075f03824007615a2001d85c780076182a001d802e800760fda001d80fa80076092a001d822480076088a001d8223800760e56001d83bf8007600ce001d806c800760126001d8050800760ba6001d8261800760876001d8000800760a3a001d81378007617f6001d82c780076096a001d825880076095a001d800e804460e32011181b380446069a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d824a80076005e001d85fd80076171e001d85a180076096e001d856880076003a011182638044606c6011181aa80446066a011181c6804460992011183aa8044602ba0111829a804460126011182598044612020111805080446095e01118465804460956011185a280446094e04a2800ec0174003b05d3000ec130c003b043b000ec0004003b) (ReplayFast.packedGroup 1 0x7600ba001d82e9800760986001d821d800760002001d828e8007604de001d803380076182a001d83f68007603ea))))
def a4 : List (Nat × Nat) := [(0,0x1e60bf05d82b809c03c), (10,0x3ab1c5cb000fe07c03cc1e00bc036013408203e01b80bc05202600f8048022004), (14,0x3f81e60bb057013807c03c), (51,0x1fa0f305d82b809c03c), (108,0xe7e0fe07e02040f2041), (119,0x2d383cc13c01e), (198,0x1e60be05d82b815804e), (199,0x3cc1ba0bb05702b011404e), (226,0x2580f306602d81580a803600f006c011), (250,0xf305d82dc15c04e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x717003bc1c9c00ef057f003bc0cac00ef02ef003bc0cec00ef04ab003bc2a4400ef0b7d003bc12bc00ef093d003bc0d4400ef0353003bc12cc00ef0a71003bc042c00ef0535003bc15ac14150021800e8008617f60021860a8008600ba002183ec8008609860021821d80086005e002180fa800860002002181f08008607ba0021804580086011a002181ef8008600ea002180878008609760021814c80086171e002185a18008615a200218010801de065a00778194801de05d6007780a0801de16fa00778366801de152200778424801de065e00778199801de023e00778079801de11e606648010c2fec00430021003bc007400ef0c15003bc017400ef07d9003bc130c00ef043b003bc00bc00ef01f5003bc000400ef03e1003bc0f7400ef008b003bc023400ef03df003bc01d400ef010f003bc12ec00ef03cd003bc0f2c00ef03c5003bc1fb400ef0495003bc2e3c00ef044f003bc113400ef0111003bc042c00ef0103003bc135c00ef0113003bc12ac00ef04a7003bc1c6400ef08e9003bc1c8c00ef0141003bc2df400ef0071003bc134400ef0077008ec04940cf9011385fd8044e00420113860a8044e0002011381ef8044e00ba011382618044e0116011381ee8044e03ea0113821d8044e0ba6011385c78044e15a2011382c78044e096a011382588044e095a011382548044e0892011382238044e088a011382578044e1236011385f58044e0966011381fc8044e024a011382cb8044e14fa011382f18044e16fa011380c78044e067a011382738044e05da0113829e8044e12ca011384be8044e020e05bc8088c0084022302990088c2e3c0223058f0088c0444022704ab0089c12bc0227093d0089c246c022704b30089c14d40227053f0089c044c023b0597008ec282c05e1011382598044e171e011385688044e0b1e011382248044e088e011382228044e1522011384368044e152a011385058044e067a011385be8044e0d9a0113853e8044e09a60113806e8044e0a4e011384d08044e027a04608088c1c64022308e90088c05041181010f85c78043e1686010f82278043e089a010f81c78043e0eaa010f829a8043e0966010f82578043e0956010f82538043e0e2e010f84748043e0946010f83908043e0e46010f80108043e1302010f85be8043e114a010f82678043e0e4a010f80858043e0a36082e803ac007400eb005d003ac130c00eb0c15003ac000400eb008d003ac022c00eb03e1003ac0f3400eb03cb003ac0f1400eb07ed003ac07d400eb0495003ac00bc00eb05d3003ac1f6400eb0bfb003ac2e3c00eb0449003ac111400eb0447003ac1cac00eb077f003ac113c00eb044d003ac155400eb0337003ac12e400eb0365003ac0d5c00eb02c9003ac216400eb0aa3003ac0e3c00eb0049003ac050400eb0315003ac01c400eb08c1003ac008400eb00750087c01dc021f01030087c2324021f05cb0087c135c021f005f026640076182a001d80008007607c2001d802e800760fda001d82618007603ce001d80c68007600ce001d800e80e2a00cf02410033c2df40d95001d802e800760ba6001d8261800760876001d80f3800760a3a001d813780076182a001d8000800760116001d81f0800760796001d80fa80076005e001d85fd80076171e001d85a1800760aaa001d819b800760972001d81b28007606f6001d81ab800761546001d81c7800761712001d818a80076099e001d8010800760216090c8000c07d400030c150000c0174000307ed0000c130c00030bfb0000c2e3c00030b470000c163c000304b50000c12c4000304ad0000c1154000304490000c111c000304450000c019c00030001000ec0074021f08ed0087c24b4021f092f0087c24d4021f07d70087c12ac021f04a30087c141c021f0a4b0087c16dc021f04af0087c260c021f0c0b0087c0804021f028b0087c1524021f04b30087c29fc021f05350087c2a54021f0a7d0087c2614021f07550087c0374021f04c70087c2b3c0971001d80008007600ce001d860a8007600ba001d83f68007603ea001d824a80076005e001d8261800760532001d85c78007615a2001d82c7800760892001d822380076088a001d800e8043e021e0111838b804460e0e011181ab804460a5201118195804460956011185c4804460812011180b18044606a601118605804460126011184a18044606a2011180a38044610fa07908087c0074021f005d0087c174c021f04c30087c10ec021f00010087c1474021f026f0087c019c021f0c150087c1fb4021f01f50087c1254021f002f0087c1f64021f0bfb0087c2e3c021f0b430087c2b44021f01110087c044c021f00930087c04ec021f01470087c04ac021f032d0087c0cc4021f03370087c1c84021f0b890087c1024021f04a70087c2124021f0c0b0087c1774021f04ab0087c0ccc021f0beb0087c0374021f010f008ec04740cad012b8568804ae171e012b860a804ae00ba012b83f6804ae03ea012b824a804ae00ce012b8000804ae003a012b85fd804ae0fb2012b8261804ae005e012b82e9804ae0876012b828e804ae04de012b8088804ae0226012b8049804ae028e012b807e804ae0146012b8050804ae013a012b814c804ae0b1e012b8095805260e32014981ae8052606ca01498255805261712014981b080526181601498085805261286014981af8052612560149807081e420257043b0095c14740257026f0095c2e3c02570ad10095c0124025707ff0095c172c025705c10095c232c025707670095c00840257028b0095c29a4025702c90095c156c025704770095c15cc0257049d0095c1024025702830095c0914025700ef0095c297402570aa30095c089c0257071f0095c0dd4025703770095c0bd40257058b0095c037408c10113814b8044e02c6011382f380dea022304950088c2d0c022304b70088c2b440223044f0088c1134022304c70088c0de4022303630088c0cd4022304c90088c0e3c02230b890088c0124022304cf0088c146c022307f50088c0284146d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1814c800060fb2000182e9800060986000183f6800060876000180178000603ea000180008005607c2001581ee800560116001581ef80056003a0015801080056064a0015816380056098e001581b18005606aa0015819a80056071a0015826480056068e0015817d8005612f6001581c7800560eaa001580248005616fa001584528005615460015824f80056099e001583d0800560a6a001581b78005606260015848080056002a0075805b829e20043001d0010c3054004300010010c0f7c0043005d0010c130c0043008d0010c0f34004303cb0010c07d40043002f0010c10ec004305d30010c2e3c0043058f0010c12d4004304b10010c12b4004300750010c008400ef0267003bc079400ef0aa3003bc2fbc00ef0779003bc0bfc00ef0981003bc0bc400ef0b7d003bc1eac00ef0141003bc0be400ef010b04604008600ea0021800e8008600ba0021826180086182a0021800080086011a002181ee80086079a002181e58008603ea0021801780086171e002182c780086096a0021825880086095a00218010801de060e0077818b801de0a8a00778185801de060a007785be801de0f56007780a0801de06220077808582302004300750010c007400430c150010c0004004303df0010c0174004304c30010c02340043008b0010c0f74004303e10010c0f34004301f50010c00bc0043043b0010c1f6400430bfb0010c163c004304b50010c12c4004304ad0010c043c004304bb0010c008400ef) (ReplayFast.packedGroup 1 0x1860a8000617f60001812d80006171e000185a180006096e00018568800060b1e0001825a80006096200018256800060952000182528000600ba))))
def a5 : List (Nat × Nat) := [(0,0x7982ec15c04e), (51,0x3fc1fa0f306082f815c0ad)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ad0045c115c011704550045c022c019706c10065c2984019709770065c0954019709c70065c077c0197026f0065c1bbc019704e90065c0bbc019704a30065c1d7401970bb90065c1e541309008b81468022e00ea008b83f68022e178e008b80508022e097e008b821a8022e0b8a008b82608022e171e008b85a38022e0896008b83528022e0a6e008b82878022e052e008b80458032e065600cb848480ca2011700d50045c14d401170bc70045c0274011700950045c171401170b8f0045c2b440117091f0045c2a2401170b310045c2ccc011704210045c20c405dd0075829a801d61086007583f6801d6178e00758050801d6013a0075804d801d6012a00758350801d60b420075825f801d6086a007582e2801d6171e007585a3801d615a20075822b801d608a600758224801d6088e00758222801d60d6a007581f1801d6120e00758530801d602fe007580e8801d604d600758209801d601160075803a8032e14fa00cb829b8032e01aa00cb814b8032e0eb200cb803b8032e123e00cb85448032e166600cb84188032e05de00cb824b80b5200ef06a1003bc1ad400ef03e3003bc163c00ef04b5003bc12c400ef04ad003bc12a400ef04e5003bc0cac00ef0b01003bc04841811007583f6801d6178e0075804a801d6097e0075821a801d60b8a0075812d801d6171e00758568801d608a600758228801d60bca007584dd801d604fe00758249801d611fa00758406801d605a200758175801d6032a0638802ec14d400bb0843002ec305400bb07ed002ec2f1c00bb009f002ec027400bb0095002ec026400bb0001002ec1a8400bb05a1002ec12fc00bb0435002ec008400bb03d5002ec005400bb0bfb002ec2e3c00bb0b47002ec2b4400bb0457002ec114c00bb0451002ec112400bb0447002ec111400bb0075002ec15ec00bb005d003bc0f8c00ef0907003bc298400ef017f003bc074400ef026b003bc022c00ef00770065c29f4019709bb0065c124c019700cf0065c203401970b010469401de0fda007785e3801de013a00778045801de097e0077821a801de051a0077803b8032e052e05368045c2e3c011700250045c1f4c011707ff0195401de01aa0077829a801de10860077859e801de178e0077804e801de012a007782e2801de171e007785a3801de15a2007783ac801de0c9600778004801de099600778580801de14d200778544801de093a00778599801de10620b06803ac12fc00eb0435003ac2e3c00eb0ad1003ac114c00eb0451003ac112400eb0447003ac111400eb08b7003ac004c00eb07d3003ac192c00eb06df003ac035400eb0493003ac26ec14f9005d83f680176178e005d809d801760142005d804a80176097e005d821a801760b8a005d826080176171e005d85688017608a6005d822880176051e005d8225801760676005d857480176004a005d83cb801760926005d84dd801760c7a005d81a280176052e005d806a801760242005d8408801760cb2005d84188017612da005d81fe81d2a005f00210017c0054005f00010017c3054005f0bfb0017c2e3c005f0ad10017c114c005f04510017c1094005f043d0017c10fc005f04410017c00bc00bb07ed002ec25fc00bb06a1002ec2f1c00bb09c9002ec16b400bb09af002ec241400bb0095002ec15ec00bb0ae9002ec129c00bb0ac1002ec1e5c00bb04ab002ec0d0c00bb0493002ec12bc00bb09bb002ec18f400bb0c190259400be171e002f8568800be098e002f81aa800be068e002f817d800be0716002f83aa800be004a002f803f800be0b5a002f82d7800be12b2002f8009800be0a6a002f8236800be0f1e002f804a81b7a004300150010c000400430c150010c2fec00430b8f0010c2b44004304570010c114c004304bd0010c1f64004307ed0010c131c004303550010c0d8c0043038f0010c1d54004300250010c0074004305350010c12cc0043094f0010c12bc004304ab0010c129c004304a30010c2d140043002f0010c008400bb0425002ec09dc00bb043d002ec10fc00bb0a59002ec1c8c00bb0981002ec09ac00bb05af002ec258400bb0831002ec025400bb0989002ec023c00bb06bf027f400be182a002f825e800be0fda002f8263800be0eaa002f829a800be0966002f8257800be0956002f8253800be0946002f85a2800be1202002f85fd800be0002002f84a7800be0fb2002f81aa800be071e002f800e800be004a002f81b1800be0b62002f814c800be171e002f85a3800be15a2002f813c800be03da002f80f5800be17fe002f81c6800be0626002f8553800be0d2e002f8330800be13c6002f8034800be0196002f8325800be0c9e002f83cd800be0742002f83b881e3a004304b30010c12bc004304ab0010c129c004304a30010c000400430bfb0010c0094004304bd0010c174c00430c150010c2e3c00430b470010c2b44004304570010c1154004304530010c1474004301db0010c09bc0043041f0010c298400430c030010c10cc004309850010c27dc004300690010c20640043065d0010c26240043026b0010c05fc13b10015860a8005608760015837d8005608b2001583f680056098e001583aa800560a6a0015825980056095e0015825580056002a0021838c8008603c200218217800860a5a002185c980086035600218546800860a3a0021820f81baa002b0001000ac3054002b06fb000ac1f64002b07ed000ac0d54002b04c7000ac0e3c002b001d000ac1d54002b0535000ac12cc002b04af000ac12ac002b04a7000ac128c002b0b45000ac2404002b0bfb000ac253c002b0025000ac0a6c002b0299000ac0a74002b0459000ac10ec002b00150010c0e34004301e70010c2a340043051d0010c30140043041f0010c2a94004305410010c09c40af5001d822780076089a001d809380076025a001d82668135a002b0001000ac2fec002b0025000ac3054002b06fb000ac0a6c002b0299000ac0a74002b07d9000ac1164002b043b000ac0a54002b0aa9000ac15b4002b01e5000ac30141549) (ReplayFast.packedGroup 4 0x1170bfb0045c3054011700010045c0054011700210045c0f540117005d0045c01d4011707ed0045c2f1c011700950045c12fc011704350045c17140117002f0045c096c01170b8f0045c2d1c01170ad10045c114c011704510045c1124011704470045c11140117044b0045c022c01970a7d0065c26e4019705e50065c26ec019707530065c09fc019704930065c1a94019708fd0065c20340197050f0065c2cc40197042101754022e17f6008b860a8022e0002008b800a8022e0042008b81ea8022e00ba008b803a8022e0a6a008b84218022e167a008b83f68022e178e008b80508022e013e008b804a8022e0d42008b82d08022e0982008b81ed8022e097e008b821a8022e0b8a008b80178022e171e008b85a38022e15a2008b822b8022e08aa008b82298022e051e008b81468022e01aa008b82a48022e0eb2008b83278022e0af2008b80458032e04d600cb81cd8032e03a200cb80bf8032e14c200cb84bb8032e093200cb812a8032e03be00cb85348032e15d200cb81378032e093a00cb82928032e10820b068045c3054011707ed0045c0004011706a10045c16840117028d0045c1524011705790045c2fec01170b8f0045c2b4401170bc70045c0254011700d50045c193c0117005d0045c0284011705c50045c12fc0117002f0045c0084011703d50045c005401170b470045c163c011704b50045c12c40117))
def a6 : List (Nat × Nat) := [(10,0xf306082ec15c078), (14,0xeac71707981bc09e02f), (16,0xf305d82b80f0036), (23,0xf305e82ec15c078), (46,0x1abc1f20f305d82b80f001d), (58,0x1abc1f20f306002b815a04f02080e0038011), (59,0x1c409704781e60ae05681c409e028011004401c004), (69,0x1abc1f20f305d82b80f000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67d0027c0e8c0f51004d805080136171e004d80008013617f6004d8012801361462004d804a801360532004d8055801360136004d860a801360b1e004d825a801360962004d82568013608ae004d822980136009e004d840c801360cfa004d81378013600ae004d802a8013604d6004d80268014e00a600698251801a6094e00698255801a6095e0069849e801a617d600698259801a6160600698522801a6167a00698275801a6160200698534801a60862006980e7801a6093a006983b5801a6174a00ee8029c013400a700010029c2fec00a700250029c028400a70c150029c2e3c00a70a310029c013c00a708190029c025400a70ad10029c25f400a70bb90029c07e400a7049d0029c253c00a705450029c29a400a709610029c14ac00a7043f015c401360142004d80008013617f6004d801280136171e004d851880136009e004d833e8013604d6004d860a801361032004d802a8013604de004d804a801360532004d8055801360136004d8568801360b1e004d822b8013608a6004d8457801361186004d82d3801360926004d80268014e0736005382328014e127e005384ea8014e06b6005381978014e0956005382188014e039e005382538014e0ed6005385d28014e094609828027c3054009f03dd0027c2fec009f00010027c0094009f00950027c0a64009f00ab0027c174c009f009f0027c2e3c009f0b470027c2b44009f04570027c1154009f01270027c04b4009f0beb0027c12ac009f04a70027c128c009f097d0027c1274009f004f0029c22bc00a7005f0029c14d400a70ad30029c0f0400a703fb0029c223c00a706730029c224c00a704cb0029c09bc00a709810029c061c00a7043f00ec4013e024e004f80968013e17d6004f82558013e094e004f82518013e1772004f85348013e0e5a004f856982eea004300010010c2fec004300250010c051c004300a10010c027c00430c150010c0054004303d90010c2e3c00430b470010c2b44004304550010c1144004304bd0010c12fc004304c10010c1a84004306fb0010c1714004303db0010c1684004309990010c0084009f0ae90027c2234009f09090027c014c009f0b010027c01b4009f06e90027c1944009f028b0027c049c009f05790027c1b04009f0a610027c0954009f0b030027c218c009f03c10027c0b24009f069b0027c0a24009f0bdb0027c0a5c0c7d0021800a800860002002185fd80086004a0021860a80086171e0021837d80086121600218350800860b42002182e28008609820021825f80086097a0021805080086012a002181ec80086168e002185688008608920021822380086088a002180108013e0956004f82578013e0966004f829a8013e0eaa004f825d8013e009e006982bd801a61582006981a1801a600ba00698069801a60652006983ac801a60d820069824c801a6173200698145801a602420069823b801a618360a7c802ec028400bb009d002ec2e3c00bb0049002ec218400bb0ad304564013e0b8a004f82608013e004a004f80508013e013e004f85c78013e00a6004f84678013e15a606508017c1c8c005f08b30390400860982002181ed800860b8a0021840d805b2002b0001000ac3054002b0bfb000ac2e3c002b0ad1000ac0054004300210017c0f54005f002f0027c0174009f04c70027c0d54009f07550027c0094009f007f0027c14d4009f04b30027c12bc009f04ab0027c129c009f04a30027c2d14009f004f0034c01a400eb0723003ac0f7400eb0091003ac025400eb08af003ac017c00eb081b00b64017e171e005f85688017e129e005f84fd81e3a009f03550027c01fc009f0b8f0027c2b44009f03850027c013c00bf00a1002fc252400bf046d002fc0f7c00bf0ba9017d4013e06aa004f80908013e01aa004f82638013e0eaa004f829a8013e0966004f82578013e0956004f82538013e0946004f85a28013e00fe004f80128013e071e004f85c78013e089e004f82268013e1032004f84568013e0cfa004f819a8013e009e005f80268017e0f76005f83ec8017e1202005f826b8017e0b4e005f802f8133200d304c70034c1d5400d305350034c12cc00d304af0034c12ac00d304a70034c128c00d30b450034c0d5400d3007f0034c009400d3038f0034c0f5400d30b8f0034c2d1c00d30ad10034c01d400d302990034c1f6400d3094f0034c007400d300690045c0254011700a10045c20cc0117076d0045c20640117067d0045c0e8c0f51006985c7801a616860069825b801a615a2006984a4801a608da006981f0801a6052e006982e681322000f04c70003c0e3c000f03550003c1f64000f001d0003c1d54000f05350003c253c000f05d70003c12cc000f04af0003c12ac000f04a70003c128c000f0b450003c0094000f0b8f0003c2b44000f03350003c23a4000f08ad0003c1f74000f00690003c001c0117077703c7401d60982007585e3801d61622007581ed805b200bb0c15002ec008400bb03d5002ec005400bb0001002ec2fec00bb0b8f002ec2b4400bb0453002ec114400bb07ed002ec12fc00bb04c1002ec1a8400bb05c5002ec2f1c00bb0435002ec0f6c00bb0095002ec028400bb005d003ac12cc00eb04af003ac12ac00eb04a7003ac1c5c00eb04a3003ac009400eb0999003ac25f400eb049d003ac01d4011706b50045c0f8c011707210045c05b40117080d0045c22b401170a690045c124c011701210045c26ec05890075838b801d6004a00758253801d60946007583f6801d6178e00758050801d60b8a00758260801d6171e007583d3801d60dde00758328801d60f5a00758090801d6025e0075840d801d614d20075859c801d616ba02ca802ec305400bb07ed002ec2f1c00bb009f002ec000400bb06a1002ec168400bb04c1002ec0f6c00bb002f002ec008400bb03d5002ec005400bb0bfb002ec2e3c00bb0457002ec115400bb005d003ac01d40117008b0065c0094019700230065c1f4c019702ef0065c0cec019703090065c1ba4019701850065c09bc03bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x55829a801560eaa0055825d8015600a60055825580156094e005584c480156094600558247801561302005584b08015601a60055806a80156152a0055853e801560bd20ac08029c2e3c00a70ad10029c163c00a7093b0029c27ec0f21004f82e98013e0002004f860a8013e17f6004f85c78013e0b1e004f825a8013e0962004f82568013e0952004f83918013e09ce004f81838013e094e004f82478013e0956004f84ee82602009b00210026c0004009b0bfb0026c0094009b00a10026c0254009b0c150026c2e3c009b0ad10026c163c009b004d0027c1c8c009f0ae90027c129c009f04ab0027c12bc009f093d0027c24ec009f09d50027c12cc009f064b0027c14d4009f0ad30027c2064009f) (ReplayFast.packedGroup 2 0x2ac09e400ab05d3002ac000400ab0c15002ac2fec00ab04a7002ac262400ab04a3002ac123c00ab0bb9002ac260400ab09ef002f4013e04f2004f82e98013e0002004f860a8013e17f6004f85c78013e15a2004f82248013e088e004f82228013e009e005584578015600be))))
def a7 : List (Nat × Nat) := [(3,0x38a0f807982b815007802780f806e011), (10,0x7982ec15c078), (16,0x7102820f305d82b815802f), (23,0x5f82aa07101580a801f00c005e011), (38,0x5041e60bb05702b007c02f), (39,0x155038a11007982ec15c0ac03f00fc03c00e), (41,0x65d0e284401e604f02400b402200e), (42,0xc685550e284401e60bb05700fc05a00e), (46,0xe0614107981e409e03e01b80bc052011), (47,0x6ae0e284401e604f02400b402200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5450067c0c44019f04a30067c05a4019f01210067c2e84019f04ab02534032e171e00cb81ec8032e15a200cb80488032e0d4200cb82c78032e089200cb82238032e088a00cb802b8032e019600cf81848033e0a8a00cf82518033e094e00cf82558033e095e00cf849e8033e123600cf85cd8033e17e600cf82598033e169e0a7c8065c058c01970b8f0065c0f6401970ad10065c0244019706a10065c163c019704490065c111c019704450065c008c0197099d0065c022c01970a690065c127401970b070065c07e4019704a30065c129c019704ab0065c12bc0197093d0065c246c01970b9b0065c2fcc019704b30065c2d3c14f9008b85c78022e07b2008b85688022e0122008b83508022e0532008b82248022e088e008b82228022e00ea008b80458032e129e00cb806a8032e152a00cb82f4829f2011706a10045c0a6401170b8f0045c0f6401170ad10045c0244011700750045c0254011700230045c02ac011701630045c04ec011704450045c290401170b470045c1124011704470045c20cc011709e10045c030c011700f50045c03dc0117055f0045c1c6c011704df0045c2a2c011707150045c17a401170a090045c2214011708390045c03fc0fbd0057804a8015e088a005785208015e0532005785c78015e168e005785688015e0972005781648015e062a005783aa8015e114e0057829a8015e0abe005780558015e129e005784f0820ca00ab01f3002ac0a6400ab0279002ac008400ab043d002ac005400ab0001002ac305400ab0bfb002ac2e3c00ab0ad1002ac0f8400ab0055002bc11b400af00570045c2d2c0117006d0045c0b24011703150045c0e0400eb0095003ac2e3c00eb0ad1003ac229c00eb00ab003ac2d1c00eb00d3003ac20cc00eb00f104f0401b6047a05cc802bc2b4400af0c15002bc09e400af0b8f002bc005400af0021002bc10f400af0055002bc11b400af0147002bc04ec00af03df002bc0f8400af03cd002bc07cc00af03d9002bc000400af0069002bc015c00db0acb0036c01b400eb00750045c1c5c011703530045c12ac0117087d0045c2b2417410075860a801d61382007585fd801d6000200758069801d615a20075813c801d6171e00758236801d6028e0075809d801d601fa0075804a801d6053200758010801d6087a0075800a801d607b200758147801d6004a007585d5801d6015600758325801d6057600758188801d6172e00758233801d611e20075843e801d601d600758076801d6016e07988036c305400db030f0036c2eac06a1006984c0801a605de0069817c801a60946006985cd801a6095604a6802bc305400af0357002bc2eac0629005581ef8015607c20055814880156052e005580b48015602d60055802a8015e175202f8802ac2d2c00ab05cd01c040086182a0021800a8008607b20021814880086171e00218568800860042005585e38015605360055802a8015e04f20057802b801a6098a00698048801a608da0069813b801a607ba006980b5801a602be0069807c801a60696006982f480d0a00af0055002bc305400af0021002bc2f1c00af029b002bc0a6400af0001002bc0a7400af01e7002bc07940ad90055860a801560042005585e3801560ba60055802a8015e0876005785468015e0a3a0057820f8150200ab0c15002ac008400ab0bc7002ac000400ab04c5002ac015400af0277029940156182a0055801080156178e0055800a8015607b200558148801560002005585c78015615a20055826280156011e005582998015602c600558220801560b5e03488027c0204009f003303a74008600020021860a8008617f6002185c78008615a20021804c80086012a0021804d80086013e002180108013e0e2e004f815e8013e160e004f819d8013e0956004f824e8013e07ba004f85348013e009a004f825e8013e0982004f83508013e0b8a004f82d08013e009e0055802a8015e0aee005782bc8015e0ada005782a48015e0a0e005781418015e0e9e0057832f8015e00660057803c8015e007e005783748169a00ab0099002ac027c00ab0021002ac0cec00ab0bfb002ac000400ab0095002ac1c5c00ab04ab002ac0af400ab0b07002ac127400ab0a69002ac013400ab004f002ac1a8400ab05a1002ac163c00ab04b5002ac12c400ab04ad002ac13a400ab0905002ac130400ab04bf002ac12bc00ab04b3002ac128c00ab0c15002ac2e3c00ab0b47002ac2b4400ab0455002ac015400af0981002bc1bdc00af0013002bc258400af08b7002bc132c00af059f002bc034c00af0189002bc271c00af0795002bc2a5400af0985002bc05f40c6d005585fd8015600020055804a8015600420055819d801560e2e0055825580156057a0055858380156093a0055853480156009a00558350801560b42005582c780156096a0055825880156095a0055827480156120a0055825f80156097a005585c78015615a200558457801560926005582578015609660055860a8015607ba005582518015606360055804f80156012e0055800a8015608ae0055822a80156030a0055842a8015603be0055816a8015604de005582a080156083a005583748015604aa005582d38015614f6005583ca801560d12005584b48015604ba0055837e82a52009f00010027c1a84009f05a10027c163c009f04b50027c12c4009f04ad0027c13a4009f09050027c3054009f03dd0027c128c009f0bfb0027c2e3c009f0ad10027c115c009f04550027c008c009f07d30027c0c24009f08b70027c1ba4009f09810027c09bc009f018500ef40136171e004d856880136115e004d814c80136114e00528010c0254004300010010c305400430bfb0010c163c004304b50010c12c4004304ad0010c0094004300210026c0134009f00870027c01fc009f00850027c013c00ab0ae9002ac015400af04ab002bc12bc00af093b002bc014c00af04b3002bc14d400af0b3d002bc2ee400af0c13002bc1d5400af0a69002bc128c00af04bb002bc127400af092f002bc1f8401dd) (ReplayFast.packedGroup 3 0xb8f0075c09e401d70c150075c005401d703d90075c2b4401d700550075c024401d700950075c07cc01d7013b0075c008401d7043d0075c032c01d7006d0075c033c01d700230075c02ac01d7009b0075c255401d701ed0075c035401d701690075c292401d700eb0076c1c5c01db0b070076c12ac01db049d0076c2e8401db0a690076c030c13c100eb85c7803ae15a200eb8000803ae17f600eb8011803ae04f200eb860a803ae002a00eb81ec803ae012200eb804a803ae01aa00eb8325803ae053200eb809d803ae02d200eb8478803ae015600eb8050803ae175600eb8090803ae173600eb8034803ae107600eb833e803ae107200eb8255803ae001200eb8200803ae160607188067c0c24019f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b804a800ee0136003b809d800ee0196003b8036800ee019e003b8011800ee12aa003b8055800ee01d6003b8191800ee14fa003b8504800ee108e003b82c1800ee174e003b81b0800ee129e003b82af800ee05f2003b8325800ee0cbe003b83a7800ee009e003b8004800ee007600ed801a813c201d70bfb0075c000401d706a10075c0a6401d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b8010800ee087a003b860a800ee002a003b81ec800ee17f6003b85c7800ee1686003b8568800ee0892003b8223800ee051e003b80f6800ee03e6003b802a800ee0122) (ReplayFast.packedGroup 0 0x3b8222800ee0002003b8350800ee1482003b814c800ee04f2))))))
def a8 : List (Nat × Nat) := [(16,0x7982ec15c0ac), (29,0x3fc1e60cf06002fc1760ae), (38,0x32e955038a110079813c05a011), (39,0x11e02f013c082037010007c022007), (43,0x1c50a083f01e609e03e013c07c011), (52,0x1c507983c01800ae04e010407c01c), (54,0xff07e83cc1e20ad), (58,0x5540a083cc0c204f02280f803e011), (69,0xaa80ff07e03cc19e0c003e81e409e04101f00f003e011), (103,0x38a17007983c015c09e03c813c08201e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb78010802de087a00b7822b802de08aa00b782e9802de03b600b7828e802de083e00b78530802de04de00b7860a802de053600b7814c802de053a00b7800a802de07b200b785fd802de171e00b78568802de016e00cf80478033e014200cf809d8033e019e00eb838b803ae06a600eb85d0812aa019f0b8f0067c114c019f00250067c01fc019f065d0067c09ac019f00c30067c23b4019f03610067c2e84095500c380bf82762016f0085005bc089c016f003b005bc179c016f0001005bc1a84016f05d3005bc123c016f0c15005bc0a6c016f0299005bc0a74016f0bfb005bc096c016f0b47005bc163c016f04b5005bc12c4016f04ad005bc0f7c016f0555005bc0bbc016f0981005bc08fc016f007f005bc128c016f04eb005bc1afc016f063505404021600760085801080216087a0085822b8021608aa00858000802160d42008582e98021603b600858131802160a3a0085813780216182a0085814d8021605320085814e80216002a008581ec8021617f6008585c78021615a2008582c78021608920085822380216088a0085824680216016e008582f380216052e008580618021613120085825580216095e0085849e80216127600858259802160a6a008583aa80216010a00cf80478033e07c200cf825c8033e0d9a00cf80368033e159600cf82698033e14fa00cf854a8033e166600cf85728033e174200cf809e82dd2010b09890042c12ac010b013b0042c0214019f00cf0075c2d2c01d7006d0075c2fcc06290085804d80216012a008582c7802161272008583e980216095e00858259802161236008585c78021615a20085825a8021609620085825680216010a00eb8496803ae16b600eb8274803ae0cc600eb8251803ae04be00eb85dc803ae16aa00eb850880caa018705e70061c0a5c018706a10061c0a6c018702990061c0a74018704450061c290401870b8f0061c2b440187046d0061c026c018700a10061c04ec018700eb0061c008c0187065f0061c0a0c018700c3007ac157c01eb0507007ac206401eb0a09007ac1c5c01eb0ba10255403ae15a200eb8350803ae053600eb814c803ae053a00eb85c7803ae08da00eb809d803ae014200eb8184803ae019e00eb8012803ae0ca200eb85a5803ae00da00eb805f803ae018600eb8187803ae17ea0056805bc00ec016f0021005bc10f4016f0001005bc1a84016f05d3005bc1474016f026f005bc3054016f029b005bc0a64016f029d005bc0054016f0bfb005bc2e3c016f054d005bc02dc01d700eb007ac0c5c01eb0309007ac028401eb0025007ac04bc0ca1003b8000800ee182a003b801d803d60df600f580f3803d603ca00f5814c803d6053600f5814e815b20077003b007ac13140b41003b813c800ee0042003b821e800ee002a003b8000800ee182a003b85fd800ee08ae003b822a800ee0d42003b82e9800ee007600f5805b803d601d600f58050803d602b600f58076803d601ea00f7807b8040e0206010f81378043e03b2010f80c58043e0a8a010f802b8043e0946010f85f88043e095604a68081c09e402070b8f0081c040c021f03090087c0094021f012f03284040e04f2010385c78040e155e0103807f8040e06ae010385f8826da01ff012f0328403de01ea00f7860a803de002a00f78010803de007600f78076803de04f200f78000803de0d4200f7805b803de0ba600f783ec803de087a00f781ec803de17f600f785c7803de168600f7825b803de08ae00f7822a803de06b200f7825d803de062e00f7824d803de004a00f781c7803de031600f781f0803de003a00f780ec803de04de083a807ac000401eb06a1007ac00ec01eb0279007ac02dc01eb0c15007ac005401eb0021007ac10f401eb00eb007ac028401eb013b007ac03d401ef00ed007bc174c01ef07d9007bc2fec01ef0b8f007bc115c01ef0455007bc178c01ef0b49007bc0a0401ef00f7007fc03fc020700250081c062c020701d90081c09bc020706510081c04bc0207001d0081c12ec071d00ff85c7803fe15a200ff818b803fe061e00ff855d803fe01a6069c807bc2e3c01ef0ad1007bc0d6401ef0351007bc2aec01ef00d3034e403d6182a00f5800a803d6004200f58076803d60ba600f5813c803d6087a00f58000803d617f600f585c7803d608ae00f5822a803d6153200f58067803d6155e00f580c5803d603b200f58137803d60ca200f584db803d6174203528076c112401db04450076c111c01db072b0076c1dfc01db02970076c05a401db015f0076c036401db05cd01c4403ae07b200eb85c7803ae15a200eb8224803ae088a00eb8223803ae0e5600eb83bf803ae012200eb8236803ae07be00eb814b803ae02d600eb80af803ae01b200eb817f803ae15260382805bc0084016f0015005bc0004016f0c15005bc2fec016f0b8f005bc2b44016f0449005bc1114016f0447005bc1cac016f077f005bc02dc01d700eb0076c11b401db02970076c173401b100eb8000803ae088a00eb8520803ae16fe00eb85fd803ae004600eb82e9803ae0fb200eb8010803ae087a00eb860a803ae15a200eb822b803ae08aa00eb804d803ae014200eb832f803ae04c600eb80ec803ae04de00eb8065803ae103200eb8097803ae003a00eb825d80e3a01970ad10065c008c0197009b0065c2554019702990065c0254019700ab0065c2e3c0197058f0065c1c5c01970b070065c12ac0197049d0065c24ec01970a690065c27840c9d00b78222802de148200b785bf802de004600b7814c802de171e00b78568802de153200b7802a802de01aa00b780b4802de08da00b78524802de012a00b7804d802de027600b7846b802de072e00b784f0802de0c9600b784aa802de174200b7832b802de092600b78534802de095600b7805b8032e08ca00cb824e8032e094e00cb818f8032e0946097c802ac2e3c00ab0ad1002ac112400ab0447002ac111400ab0a7d002ac282400ab0389002ac1cb400ab015f002ac11b400ab0a1f002ac056c00ab013f002ac2f9c0b39) (ReplayFast.packedGroup 3 0x46d0075c028401d706510075c03fc01d7001d0075c12ec071d00cf85c78033e0b1e00cf838b8033e057a00cf85838033e05de00cf82558033e093a00cf85348284a016f003b005bc0004016f06a1005bc174c016f0085005bc123c016f0021005bc10f4016f0457005bc1154016f01db005bc098c016f051d005bc09bc016f0c15005bc0a6c016f0299005bc0a74016f0015005bc2fec016f0b8f005bc2b44016f05e7005bc2fdc016f0297005bc2e74016f00b70067c11b4019f00690067c0264019f00a10067c04ec019f03df0067c1b94019f07d30067c2064019f07170067c0d4c019f0ba10255402de000200b78042802de0d4200b785fb802de173a00b7801d802de0bce00b7814b802de168e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f814c801fe0536007f83ec801fe0ba6007f814e801fe0a3a007f80ed801fe04de007f820f801fe14c2007f8042801fe091e007f805b801fe01da007f8067801fe004a007f8075801fe00fe00878043803d60fae00f5825d803d605fe00f58061803d6071e00f581ef803d604d600f5800e803d6011e00f580508197201d70b8f0075c2b4401d7) (ReplayFast.packedGroup 1 0x1fe0076007f8010801fe087a007f860a801fe002a007f81ec801fe0002007f85fd801fe171e007f85a3801fe15a2007f822b801fe08aa007f8229801fe0d42))))
def a9 : List (Nat × Nat) := [(29,0x7982fc1760ae), (42,0xe283f81e60f006002b80f2070037017808203e), (63,0x79833c1760ae), (97,0x3d817c0b7053027c10e036), (101,0x38a14107982b80bc04f01f00b803e011), (118,0x1fc0f305682040f2041), (127,0x9701fc09e03e01800bc05400e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49800080126168e004985688012608a60049823e801260a3a0049813180126035a004983318012614c20049812f80126034e09d8801dc0d7c00770365001dc034c17e9001582e9800560002001580f88005610e6001581ec800560fda0015814d80056171e0015822a8005608a60015826280056087600158546800560d5a0015828e8005604c60015807c80056035a0015800a800ee0df2003b85c3800ee048e003b80d8800ee0fa2003b8301800ee0902003b8141800ee044a003b8355800ee0a9e003b82bb800ee0af6003b83f8800ee0046003b821b800ee004a003b8040800ee06c2003b816b800ee065a003b806a800ee077a003b80858267a004b0b8f0012c2b44004b00930012c026c0cbd00158000800560ba6001580f880056098a0015821d800560a3a001580d6800560536001583f68005610e6001583568005601f20015812d800560532001585c780056168e001585688005608920015822280056088e00158395800560efe0015822b8005608a60015800a800960aee002582bd80096091a002582bc8009609fa00258011800960516002580d880096036a002580fe800960402002581208009614b200258012800ee01a6003b8078800ee11f2003b8249800ee08ca003b82f6800ee0c2e003b83f2800ee0fe6003b8215800ee124e003b801d80126141a0049847b8012610960049840580d920077035b001dc0cbc007702d9001dc020412cd002585c78009615a20025854a800960702002581be8009606be002584a6800960276080a800ac096c002b0001000ac1314002b06ad000ac2814002b0b47000ac174c002b01f1000ac10ec002b051d000ac06b4002b0a61000ac0944002b044f000ac1124002b04f7000ac09bc002b029b000ac1fb4002b0873000ac03e4002b0a8d000ac098c002b0299000ac2e3c002b0ad1000ac1114002b044b000ac123c002b05ef000ac1544002b07d1000ac17ac002b04f9000ac189c002b00150012c0094007702f7001dc0e040077037d001dc0dac00770013001dc22ec007700e9046d4009605360025814c8009615a20025806980096004a003b825c800ee05fa003b81b8800ee0eaa003b8009800ee0152003b8072800ee0fc60b808012c2b44004b0025001dc282400770583001dc0db4007707e305064009608120025822580096088a002585a3800960536002582218009604f6002585c78009615a20025808c800960042002585528009605e6002585c580096113a0025845a80096018200528010c039c11b5001585c78005615a20015857480056068a001581a18005605da001581a480056067e001584f9800560aae0015807380056141e091c8000c2d1c000304570000c1154000304450000c2fec00030c150000c0004002b00150010c0084004b02710012c10f4004b003b0012c01fc004b057b0012c02dc004b0ac10012c0124004b05d30012c1314004b051d0012c076c004b048f0012c019c004b026f0012c25dc004b00250050c0174014309310050c141c0143054902db401760d8205528012c1554004b07d90012c0f64004b0b8f0012c2b44004b005d0012c0094014300770050c2064014300a10067c024c019f09910067c058c070100778227801de089a00778145801de024200778093801de025a0077823b801de09ae007781228134200bb03d9002ec2e3c00bb058f002ec1c5c00bb02bd002ec2c1c00bb0351002ec0bbc00bb04ab002ec127400bb016b002ec246400bb0939002ec29a400bb0095002ec1f4c13b9004981ec80126171e004985a38012616860049822780126089a0049822580126097a00498260801260df6004982e280126178e004981f180126120e004981ed80126013a004980a38012614c200498128801260092005d838b801760656005d81a8801760956005d80698017602d6005d825780176165a005d8488801760966005d829a8017611c6005d802e801de117a00778423801de00da007785a8801de179e0356802ec1c5c00bb0b43002ec0a2c00bb011b002ec11dc00bb0c1b042340126178e0049805080126013a0049804d80126012a004982608012607b6004982e2801260df60049825e8012607b2004985c78012615a20049814780126004a004984cc8012600ee0049802480176115a005d802e8033e10c200cf85228033e0ffe00cf840e8033e024e00cf85dd813ca00ef0025003bc130400ef04bd003bc2e3c00ef0b43003bc2b4400ef058f003bc12d400ef04b1003bc12b400ef04a9003bc1c8400ef0333003bc139400ef0b01003bc129c00ef00d3003bc1d6400ef0c09003bc01dc019f028b0067c2124019f0c1b023b402de004200b78138802de007600b7803f802de0af600b7800a802de000200b7860a802de17f600b785c7802de089e00b78076802de016e00cf825e8033e0df600cf82e28033e178e00cf81f18033e014200cf8067803ae004a00eb8485803ae097600eb819c803ae071e00eb8456803ae15b600eb809381332019f0bc70067c056c019f01470067c0274019f05c50067c1bec019f04c10067c12f4019f0b8f0067c0a3c019f044b0067c1c5c019f03590067c0cac019f04ab0067c2884019f0b2d0067c2444019f04af0067c053c019f074b0067c14d4096500b7860a802de002a00b78010802de01da00b78138802de007600b7803f802de0af600b7821e802de07b200b78148802de000200b785fd802de171e00b785a3802de15a200b782c7802de08ae00b7822a802de088e00b782e9802de098a00b7828e802de03b600b78247802de04de00b784bb802de010a00b783eb802de016e00cf838b8033e057a00cf85838033e05de00cf82558033e093a00cf81ef8033e127200cf85348033e012600cf83e98033e012a09dc805bc1f64016f00ed005bc0f64016f0b8f005bc2b44016f0025005bc021c016f00a1005bc04e4016f0093005bc0f7c016f0555005bc2a94016f02ff005bc2df4016f0c0d017c4021e171e008783288021e01fe0087800e8021e0976038e8042c10bc12e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b807e800ee00fe003b8011800ee007600a18040802860cbe00a1802b8028604c600a180458028617e600a1823e80286095600a1821f80286094e00a1825180286130200a1810b8028617720952801dc0a640077029b001dc00540077029d001dc00040077048b001dc07c400770b1b001dc179c00770297001dc08d4007705b7001dc0a0c0077007f001dc2e3c007703d9001dc2b44007705d3001dc21cc007707d1001dc023c0077009b001dc019c0075007f8187801fe062a007f806982fd200cf05d30033c000400cf0b470033c2b4400cf04570033c115400cf04530033c008c00cf00490033c109400cf0a590033c073400cf01a70033c097c00cf0a610033c198c00cf01ad0033c098c126d) (ReplayFast.packedGroup 2 0x3fc2e3c00ff0ad1003fc008c00ff0081003fc11b400ff009b032f400ee0002003b80f8800ee002a003b811a800ee0b6e003b8141800ee0bce003b814b800ee1636003b8245800ee0532003b814d800ee053a003b82e9800ee10e6003b81ec800ee171e003b8568800ee0fa2003b8047800ee0136))))
def a10 : List (Nat × Nat) := [(0,0x3cc1760ae), (10,0x1c507f83cc19c0bb03c813c082011), (16,0x10007d03a01c40c202d0100074034011), (18,0x1e608002f010407c03c01c007c03400e), (29,0x1c507f83f01e60bb03c813c082011), (36,0x4781e60be05e02ec16e05e01d00d803e00e), (46,0xe283cc1820be05b82b813e087), (51,0x71423c0f305f02ec16e05e02780d803e011), (59,0x38b83fc1e60c105f01bc09e02f), (63,0x1e60c0040017809e04101b807c034011), (66,0x38a0fe07c03581820be05d82dc13e087), (67,0x71709703f81e604f01f00bc05400e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f8252801fe00a2007f81ee801fe0126007f804c801fe012a007f804f801fe104e007f8552801fe0572007f8174801fe009a007f84bd801fe09b60a688028c0a6400a30b8f0028c2b4400a3058f0028c1c8c00a30ae90028c0bb400a304a70028c27cc00a303df0028c12ac00a300930028c24e400a3093b0028c025400a3076f03254008e00ce0023800a8008e0ba6002382228008e1482002380008008e04e6002385c78008e15a2002382c78008e096a002382588008e095a002380288008e0046007f8138801fe087a007f8439801fe08fa007f813c801fe04c6007f8236801fe012a007f809d801fe02b6007f803f80286062e00a182a280286057600a1807780286094600a1824e80286094e00a1853480286095600a186078028617e200a1850880286062200a1818a80286045a0792803fc2dfc00fd002380288008e00ce0023800a8008e07b2002382e98008e088a002385208008e0002002380508008e004600ad85bf802b600fe00ad801d802b6010200ad8131802b6012a00ad804d802b608fa00ad813b802b6087e00ad8220802b6015a00bd82b0802f6069600bd817f802f60e5200bd84f78017a00a304c50028c019c00a300150028c0f6400a305d30028c0a6400a300010028c09cc00a30b8f0028c2d1c00a30ad10028c07bc00a3048f0028c21cc00a30051005ec098c017b0977005ec0944017b00c1005ec020c017b0141005ec11b4017b0095005ec051c017b0703005ec02fc017b0a1f005ec0314017b00bd0067c151c019f04b30067c12bc019f04ab0067c129c019f04a30067c1c8c019f096104c0402fe15a200bf8063802fe025200bf8091802fe017e00cf85f58033e095600cf82538033e094600cf83918033e12c209808060c2e3c01830ad10060c12ec018302cb0060c0d2c018302ff0060c1d54018303dd0060c004c018305350060c023c0183094f0060c2404018300990060c02540183009f0060c1d6c018306450060c209c018303cf0060c1da4018304010335401460ba6005180008014603de0051843980146091e005185a380146098a005185328014600ce0051800a8014607b2005185c78014616860051825b8014615a20051822a80146051e0051823e80146126e005182128014608520051813b8014608820051813780146035a005180478014614c20051804c80146013e0051802880306015a00c1825d803060ac200c181a580306093600c1817f803060eaa00c184138030610c600c1800980306126600c1829a803060c1e00c184df8030613da00c1808a8030607e200c180a280306028607468056c2e3c015b03d90056c2b44015b008f0056c0554015b01470056c0254015b04c50056c1f64015b02990056c0504015b0b6f0056c2874015b05630056c031c015b0aa90056c02fc015b05350056c192c015b038f0056c12e4015b04090056c216c015b074103c740146171e005181ec8014615a20051804780146028e0051805180146012a00518262801460bae0051814c8014605060051806280146017a0051830a80146148e0051812f80146082e0051820880146015200518041801460282005183818014612820051852a801460a8e0051814380146015a00518028803060c5600c1802f80ca201530ad10054c0d2c01530961017f4019e002a006781ec8019e0ba6006782228019e1482006780008019e168e0067822a8019e08a6006780608019e019e00678033802a616fe00a980548034e03d200d384398034e014200d3805b8034e14c200d384bb8034e035a09368067c0004019f0b470067c1124019f04450067c111c019f072b0067c1dfc019f04530067c05a4019f016b0067c057c019f00d90067c0e24019f03830067c0d9c019f04410067c2a5c019f01e90067c11f4019f048d0067c02dc12ed00c183f6803060ba600c1814d80306053200c1800080306171e00c185a38030615a200c182c780306096a00c1825880306095a00c1822380306087600c1814e8030603c600c1823e803060a3a00c182b68030610e600c181318030612ee00c1813780306091e00c180428030605e200c18275803060e3200c1818e80306057e00c1819e80306094600c182558030612fa00c1824e8030614d200c1802680306008a00c180308209a00cf05d30033c000400cf0b470033c115400cf04530033c019c018300a90060c07a4018308730060c0284018300b70060c2984018309770060c06b4126d00b780d38030a015305d30054c000401530b8f0054c163c015304b50054c12c4015304ad0054c0c2c015304eb0054c1c640153031d0054c0afc015301ef0054c123c015304a30054c12ac015302f10054c25f401530a130054c127414d1006782e98019e0002006785688019e04ce006780118019e00760067804d8019e02b600678033802a60cbe00a98330802a604c600a9812f802a608fa00a98212802a6088200a9823f802a600ae00a981b3802a60e3200a985f8812aa00cf02790033c022400cf006701b3400ee0002003b85c7800ee15a2003b8236800ee011e003b813c800ee0112003b81ee800ee10e6034a800ac096c002b03d9000ac174c002b029b000ac0a64002b0001000ac2e3c002b0b47000ac2b44002b01f1000ac21cc002b0015001dc29940077029d001dc08d40077048b001dc179c00770b1b001dc16dc00770297001dc0a0c0077003b0054c2cfc015304410054c11f40153051d0054c098c015301ad0054c2984015300a10054c01fc015300a9005bc023c016f03dd005bc0cf4016f0b71005bc069c016f06290238402a60ba600a98000802a608fa00a98131802a610e600a98050802a600fe00a98011802a6053200a985c7802a615a200a982c7802a6012a00a9804d802a60cbe00a98024802a6131600a9819e802a606be00a98255802a607ba00a98069802a613d600a984b181e4201430b8f0050c2b44014303070050c1514014302bb0050c03bc014303dd0050c128c0143049d0050c023c014304a70050c29a4014300950050c01340955) (ReplayFast.packedGroup 3 0x1f848e8007e008a001f80318007e0176001f80548007e0eb6001f83078007e0cce001f800f8019e080e07688011c019c004705d70011c0054004703d90011c174c0047029b0011c0a64004700010011c2e3c00470b470011c2b4400470023003fc10ec00ff029d003fc078c00ff047d003fc147400ff056d003fc21cc00ff0263003fc25dc00ff026f003fc123c00ff0251003fc01fc014300830050c1fa4014304bb0050c0b2c014303270050c0bfc014307550050c004c014305350050c12cc0143094f0050c12bc014304ab0050c129c014304a30050c25f40143049d0050c29a40143076d0050c0114014300610413401fe171e007f8568801fe0b1e007f825a801fe0962007f8256801fe0952))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15822280056088e00158395800560efe0015822a8005608a20015800a8007e0046001f814b8007e02d2001f80b58007e02be001f806c8007e01da001f83588007e0c7e001f81c48007e0706001f81658007e0696001f82208007e0bc6001f81b98007e0512001f854b8007e08fa001f81408007e140e001f80668007e002e001f817f8007e04c6) (ReplayFast.packedGroup 0 0x1582e98005600020015813980056171e00158568800560892))))
def a11 : List (Nat × Nat) := [(10,0x7141e60bb03c813c082011), (29,0x2800fe079830017608002080e807001f), (40,0xe283cc15809c040013c08203e01c00b0022006), (91,0x3d817c0b7057827c10e036), (95,0x7142200f306782b013807f037813c082011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa61005dc069c14b100ad84c3802b6094600ad8253802b6000200ad85c7802b604f200ad80f1802b603de00ad854e80a8a00ff0263003fc019c00ff058f003fc005400ff0987003fc128c00ff04a7003fc12ac00ff093d003fc12bc00ff04b3003fc14d400ff0563003fc246c00ff0547003fc0f7400ff015f003fc2e3c00ff0ad1003fc01fc015b0b6f0056c1754015b00a90056c0a8c015b0089054e402a6000200a985a3802a608a600a9805b825da00ff03dd003fc01fc0153009f0054c02640153058f0054c0054015309870054c128c015304a70054c12ac015309390054c0a7c015304b50054c12c4015304ad0054c12a4015304a50054c0a940153097b0054c127c01530a670054c019c015302950054c174c0153029b0054c0a64015300010054c2d1c0153043b0054c0a740153051d0054c15b40153026f0054c06b40153048f0054c132c0153000d042b401fe00ce007f80af801fe052a007f800a801fe07b2007f83f6801fe0ba6007f814d801fe0532007f8000801fe171e007f85a3801fe15a2007f8223801fe011e007f8049801fe053a007f80f1801fe151a007f8041801fe0ada007f82ea801fe010a09768033c005400cf05d30033c0a6c00cf02990033c000400cf0b470033c163c00cf04b50033c12c400cf04ad0033c12a400cf04a50033c008c00cf0067003fc01fc015301f10054c02840153047d0054c1474015302630054c09bc015301ad0054c02a4015b05590056c0a74015b06ad0056c261c015b02a50056c0a7c015b02a90056c0abc015b04a30056c25ec015b04a70056c127c015b04ab0056c299c015b04af0056c24f4015b091b0056c24e4015b04b30056c132c015b05350056c2ccc015b0ba10056c04cc015b013b0056c04d4015b01370056c0034015b02a10056c2a7c015b05770056c2d6c0159000d85c78003615a2000d8006822e2015b0b470056c2b44015b058f0056c12d4015b04b10056c12b4015b04a90056c1294015b05690056c202c015b004902ea402a6002a00a98011802a600ce00a9803f802a6014200a98000802a603e200a981ec802a60fda00a982e9802a6171e00a985a3802a615a200a98262802a6046a00a98245802a60bce00a9858d802a60b6e00a98246802a6050600a98107802a6015200ad8056802ee095600bb8253802ee094600bb8391802ee130600bb81ee802ee011e00bb804d802ee01fa00bb805e802ee122e00bb805d80306042e00c1854a803061202050c805ec129c017b04a3005ec260c017b0001005ec11f4017b0263005ec2b44017b065f005ec0204017b004904c5402ee000200bb85a3802ee15a200bb833d802ee08c200bb8070802ee01c600bb8140802ee092600bb84c2802ee08ca00bb80ce802ee10ba00bb8543818ca015b0b8f0056c2b44015b058f0056c1124015b04470056c1114015b04af0056c24f4015b0bf30056c12cc015b05350056c2a54015b07550056c2b7c015b04b90056c08f4015b0a7d0056c2ccc015b0ba10056c294c015b013d0056c2dd40f2100a981ec802a6171e00a98568802a60b1e00a984c3802a6055a00a98154802a6094600a981ee802a6094e00a98047802a6095600a9807e802a615be00a984cb802a616ea00a9807081e42014300010050c07c4014307ed0050c10fc014304410050c10ec014304c50050c08d4014305e70050c2c6c014305b70050c18cc0143020f0050c0284015309870054c0acc015304a30054c2fcc015304ab025340286000200a180f880286098a00a1858d80286091600a1811a80286168e00a1853280286053600a1856880286038600a1823c802860a1600a180d6802860be200a185bc80286041a0b64803fc005400ff0023003fc019c00ff03d9003fc1fb400ff0001003fc2e3c00ff0b43003fc12dc00ff0ad1003fc0ad400ff04bb003fc0d2c00ff0559003fc1d5400ff03dd003fc14d400ff008f003fc026400ff009b003fc027c00ff013b003fc01fc014300a10054c11040153049b0054c252c015303390054c06fc01530b6b0054c0e2401530a9904a640286059600a1819380286097600a183aa802860a6a00a1825980286095e00a1825580286094e00a182518028612fa00a1824e8028614d200a18480802860ba600a1800080286171e00a185a38028615a200a1823e802860a3a00a181318028604de00a180d680286099600a18050802a6091e00a9817f802a6001a08b88050c174c014300010050c11f4014302630050c0b2c014303270050c12ec014307550050c14d4014304b30050c12bc014304ab0050c129c014304a30050c25f40143049d0050c29a4014309010050c111401430a410050c2d1c01430ad10050c0c5c01430b7f0050c14340143065f0050c02040143004904c5401fe0596007f8193801fe0976007f83aa801fe0a6a007f8259801fe095e007f8255801fe094e007f8251801fe12fa007f824e801fe14d2007f8480801fe0ac2007f82e9801fe088a007f8520801fe0002007f85c7801fe168e007f8568801fe051e007f813c801fe03de007f80f4801fe062e007f81b3801fe16fe007f8286801fe0cbe007f8521801fe04c6047c8033c174c00cf04450033c290400cf029b0033c000400cf0b8f0033c2d1c00cf0ad10033c159c00cf043d0033c21cc00cf04c50033c11f400cf02790033c07c400cf01ef0033c07a400cf02630033c11b400cf02b50033c0c5c00cf03670033c026c00cf01b90033c14bc00cf0b7f0033c1a6400cf0b730033c0b9400cf01730033c067400cf095d0033c14f40921002382e98008e0002002380118019e10e6006780f8803b2004701690011c0a5c004707ed0011c008c00cf0ac70033c15f407110023814b8008e00020023822a8008e08a60023800f8008e03e2002381188188a003f016b000fc0a5c003f029b000fc1124003f0445000fc111c003f072b000fc1dfc003f02b5000fc0364003f0383000fc1564003f01c3000fc2114003f04c5000fc2d7c003f07db000fc2da4003f0233000fc08240b91) (ReplayFast.packedGroup 3 0xb6e805dc057c01770ad1005dc14d401770547005dc158c16dd00ad803f802b60ab200ad8262802b6000200ad85a3802b614c600ad8033802b6052a00ad814d802b6089e00ad8224802b6088e00ad8222802b6095e00ad8607802b6096600ad853e802b610de00ad80e1802b616da00ad8209802b616ce00ad859d802b6041a0b64803fc019c00ff015f003fc005400ff05d3003fc000400ff0b47003fc2b4400ff058f003fc115c00ff0455003fc114c00ff0987003fc0aa400ff04a3003fc0f7400ff04a7003fc12ac00ff04af003fc24f400ff091b003fc12cc00ff0535003fc151c00ff0563003fc02b400ff007f005dc11f401770a8d005dc24dc01770425005dc2dbc017701ad005dc17540177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13b0062c1104018b043f0062c1094018b015f0062c1f64018b02990062c2d1c018b04550062c24dc018b026f0062c06b4018b0a610062c02b4018b04ab0062c129c018b0c030062c128c018b01410062c2604018b0a1d0062c1c0c018b00bb0062c0304018b07230062c27b4097100c180af8030615a200c181c7803060eaa00c1855480306154e) (ReplayFast.packedGroup 1 0x18b0ad10062c0f64018b0b8f0062c01fc018b05590062c019c018b05d30062c0004018b047d0062c09dc018b07510062c051c018b))))
def a12 : List (Nat × Nat) := [(6,0x9604701e602d015007403400b), (15,0x7141fc0f307882bc15808103f01e4082010), (17,0xe283cc17608103f01e4082010), (51,0x7141e60bb03f01e409e041), (63,0xe283cc1760ac04801e409e041), (80,0x1c507f83cc17a0bb056013c082010), (84,0x3cc17c0bb05b827c136036), (86,0xcba1c50b803cc1760ac04381e409e041), (93,0x1abc1e60c003f81e40c80540278104078037), (94,0x18d023c0f305f02f017609e02f010407400e), (96,0x1da8e2e0f306001fc0f20540278104078037), (98,0x1c507982f81760ac04d01e409e041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fb0048c01fc012304950048c0d8c012307510048c02640123009f0048c056c012300910054c11f40153051d0054c098c015301890054c09bc0153000d02654024601060091814a80246058e00918192802460882009182d780246107a038a803fc174c00ff0001003fc2d1c00ff0455003fc114c00ff05d7003fc02dc00ff00a9003fc298400ff01ad049b4019e0fda0067800a8019e0ba6006780008019e0076006784398019e068e006781ee8019e098e006783aa8019e0b62006785538019e0a6a006782598019e095e006782558019e094e006782518019e168a006784808019e171e006785a38019e15a2006781898019e0112006782868019e00ce007f85b8801fe0bae007f819a801fe07ae007f8048801fe0136007f8330801fe017a007f812f801fe084a047e8033c1fb400cf03130033c174c00cf00010033c21cc00cf03470033c0f7400cf04c70033c1d5400cf05350033c12cc00cf04af0033c12ac00cf04a70033c128c00cf09010033c0b1c00cf03250033c16c400cf0b8f0033c2b4400cf028f0033c125400cf03630033c024400cf0a430033c026c0179003b83f6800ee002a003b8263800ee0eaa003b82d8800ee154e003b829a800ee0966003b8257800ee0956003b8253800ee0946003b85a2800ee1202003b8163800ee064a003b82e9800ee0002003b85c7800ee168e003b8568800ee051e003b813c800ee03c6003b80f7800ee03d2003b8189800ee092a003b81b1800ee0a1a003b8521800ee08fa003b8131800ee0cbe003b804d800ee0ea2003b8236800ee07be003b855980bea002b05d3000ac1114002b0a41000ac0004002b0b8f000ac2b44002b058f000ac1124002b0447000ac005400770067001dc0a540077015f001dc00ec00ff0567003fc10f400ff0873003fc06a400ff04c5003fc11f400ff0279003fc07bc00ff01e9003fc098c00ff046d003fc04ec00ff015b003fc01fc015b04ab0056c12bc015b093d0056c246c015b0c0f0056c2fc4015b04b30056c14d4015b05470056c29f4015b07550056c158c015b04b90056c287c015b0b490056c178c015b01410056c2f340ba9007f8568801fe02be007f85c7801fe08da007f804d801fe052a007f8253801fe0e32007f8251801fe0282007f82a2801fe16fe007f832f801fe018e0a1e801dc019c0077015f001dc0a54007703d9001dc111400770a41001dc000400770b8f001dc2b440077007f001dc1564007704c5001dc030400770263001dc00ec015b04a70056c128c015b07230056c0f74015b07510056c026c015b00ad0062c09e4018b01ef0062c07a4018b05450062c1c64018b0b7f0062c197c018b00c705b7402b615a200ad81ec802b6171e00ad803f802b60ab200ad8033802b6007600ad8253802b60e4600ad81ee802b60ea200ad804d802b6018200ad85a3802b6053600ad8262802b60a5e00ad814a802b60fda00ad82e9802b6000200ad822b802b608a200ad8225802b6015a00c580628032603a600c9806680326051600c9806380326156e00c980648033e153200cf85438033e16d600cf85b08033e017a00cf80cb8033e033200cf83528033e034e00cf83188033e0a0a042c8066c02b4019b0ad10066c0f64019b0b8f0066c01fc019b05590066c019c019b003b0066c129c019b07230066c0f74019b07510066c026c019b04a30066c0304019b02630066c057c019b02950066c1114019b0a410066c0004019b04530066c0334019f05450067c2dfc019f00890067c11ac019f0b6f0067c097c019f07190067c069c13b100cd805680336007600cd8253803360e4600cd81ee8033600fe00cd82ac8033600ce00cd80af803360fda00cd80008033615a200cd822980336174600cd855d8033616de00cd805b81c62018b00ad0062c103c018b003b0062c129c018b07230062c0f74018b00c10062c01fc018b05590062c1314018b00670062c057c018b02950062c1fb4018b05d30062c0004018b0ad10062c115c018b04550062c11e4018b01dd0062c2a64018b04250062c10fc018b0c030062c1244018b0b6f0062c2e8c157500ad8568802b607b200ad85c7802b600fe00ad82ac802b600ce00ad801d802b6094e00ad8391802b607ba00ad83a8802b6013600ad8251802b6018200ad8131802b6098a00ad814a802b60ba600ad8222802b6148200ad8000802b6168e00ad822b802b608aa00ad8229802b614c200ad84bb802b6035a00ad82a2802b608f200ad80ee802b616fe00ad8044802b608d600ad854c802b6084a00ad855a802b604be07ee801dc03040077007f001dc156400770067001dc057c00770295001dc0f64007705d3001dc2e3c00770ad1001dc163c007704ab001dc24f40077091b001dc0314007700ad001dc04ec0077008f001dc11b40077003b0066c0f74019b00830066c0cf4019b00a90183402b600ce00ad803f802b60ab200ad82c7802b6095600ad849e802b6123600ad8062802b6095e00ad8259802b6098a00ad8000802b6168e00ad8224802b6088e00ad8222802b6181e00ad80568033614fa00cd853080336035a04788062c12ac018b04af0062c12cc018b05350062c158c018b05470062c057c018b00010062c2e3c018b0ad10062c09e4018b01ef0062c07a4018b0a1f0062c0504018b033d0062c0c2c018b03dd054e4030600fe00c182ac8030600ce00c180af80306052a00c181ec803060ba600c1800080306171e00c18568803060b1e00c1823e8030604ee00c18220803060ea200c180ad80306018a00c1813c8030603de00c180f480306018200cd825580336127a00cd848d8033617e200cd854e80c5201830ad10060c0f6401830b8f0060c1d440183015b0060c051c0183009b0060c13140183015f0060c0a54018307d90060c111401830a410060c0a64018304a70060c1c64018304a30060c050401830a210060c260c018307030060c2dfc018300c10066c2dbc019b04b90066c031c019b01290066c048c019b04090066c052c019b06610066c1a4417d1) (ReplayFast.packedGroup 3 0x3b8259800ee095e003b8255800ee094e003b8251800ee168a003b8480800ee0ba6003b814d800ee0532003b8000800ee171e003b8568800ee052a003b801d8019e10e6006781a38019e00ce009182ac8024608760091814e80246151a009184c3802460a3a009182b68024604c6009184a7802460ede0091813780246154a009184b0802460026009180228024600c208b88033c1fb400cf00150033c174c00cf00010033c00ec00cf08730033c0d1c00cf03dd0033c131c00cf07550033c16c400cf0aa70033c0e3c00cf07d90033c2aa400cf05350033c12cc00cf04af0033c12ac00cf04a70033c128c00cf0b450033c1cb400cf09010033c2e3c00cf0b470033c2b4400cf00670048c123c0123))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb450033c240400cf038f0033c1f6400cf029b0033c2e3c00cf0ad10033c113c00cf044d0033c156400cf06ad0033c261c00cf03850033c03e400cf094f0033c1dbc00cf000b0033c1f9c00cf075b0033c1b6c00cf01310033c02bc00cf00b10033c196400cf078f0033c133400cf0101026b400ee002a003b83f6800ee098e003b83aa800ee0a6a) (ReplayFast.packedGroup 1 0xcf07ed0033c0d1c00cf04c70033c1d5400cf05350033c12cc00cf04af0033c12ac00cf04a70033c128c00cf))))
def a13 : List (Nat × Nat) := [(10,0x38a0f305d81e409e041), (29,0x38a0f305d81fc09e041), (51,0x1c507f83cc1820bc05782b00f004f02080a803400b), (63,0x38a0f305f02ec16e09f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170047c12ec011f06ad0047c08d4011f06410047c29f4011f01ff0047c0904011f047b0047c12e4011f01a50047c0464011f08e70047c183c011f09e90047c1394011f000b05f04005e00c6001780008005e002a001782618005e03c6001785a38005e0ba60017821d8005e0a3a001780d68005e14c2001780428005e002e008f80418023e0112030a800bc00dc002f015f000bc12bc002f04b3000bc163c002f091b000bc2e3c002f03dd000bc174c002f0001000bc0054002f04c3000bc078c002f043b000bc1474002f026f000bc1ba4002f0063000bc1234002f0b47000bc06b4002f0a61000bc0214002f03d9000bc2a34002f0263000bc2b44002f04b5000bc12c4002f04ad000bc024c002f00a3000bc051c002f00170047c13ac011f030b0047c128c011f05970047c2ee4011f05df00124021608ae0085822980216085e008580d382962002f04af000bc12cc002f0535000bc1d54002f05d3000bc0004002f01e3000bc10ec002f051d000bc09bc002f0b8f000bc163c002f0449000bc111c002f0445000bc0504002f0071000bc005c010b07910042c134c010b06e10042c216c010b03d10042c1664010b04b90042c19cc010b024d0042c2a8414f9007180a0801c60bae007185c7801c60b1e00718307801c60ce2007181e3801c607a200718038802160fee008583708021607fa008583c880216022e0bea8031c0f7400c700370031c0f6400c70b470031c000400c705d30031c005400c704c30031c078c00c7043b0031c147400c701ad0031c298400c7026f0031c2a3400c702630031c21cc00c7029b0031c2e3c00c70ad10031c163c00c704b50031c12c400c704ad0031c12a400c704a50031c123c00c7007f0031c018c010b02f50042c2a94010b02b90042c0ba4010b09810042c0bc4010b048b0042c24e4010b097b0042c0bfc010b04db0042c057c010b00830042c29a4010b00930042c132c010b009f0042c051c010b000b0042c19c4010b02690042c0f44010b0a3b0042c1fdc010b04370042c06f4010b028703694018e07ba006381ec8018e171e006385688018e0b1e0063825a8018e0962006382568018e00c6008582538021609d60085825580216095e008582598021609ba0085829a802160916008583aa802160976008580af802160106008580498021601320085804f8236200c700130031c0f7400c70b470031c111400c704a30031c019c00c700630042c2794010b06950042c1c84010b02690042c10dc010b01bd0042c0694010b050f0042c17f4010b016f03514019e04ce006785688019e0c8a006783848019e04ba0067853a8019e130a006780bd8019e0872006784b78019e1562061c801bc2d1c006f0001001bc174c006f0015001bc130c006f01e3001bc10ec006f051d001bc06b4006f0a61001bc09bc006f0a8d001bc098c006f0873001bc1564006f07ed001bc0a6c006f0b8f001bc2d0c006f04b7001bc2b44006f0447001bc131c006f0379001bc0ac4006f0347001bc1d54006f03dd001bc14d4006f04b3001bc2404006f04af001bc12ac006f04a7001bc128c006f0b45001bc132c006f000b001bc00dc00cf038d0033c019c010b00850047c2a94011f04950047c0d8c011f00830047c023c012300630048c027c0123091d0048c024c012302810048c0574012300f90048c178c0991008f81a38023e07ba008f82ac8023e0562008f85c78023e168e008f85688023e104e008f84f28023e0132008f819a8023e0126008f80de8023e034a008f85b0803e2008b03dd0022c0114011f0061046c4019e0fda0067801b8019e071a006782e98019e00020067800a8019e0986006780f18019e10e6006781a38019e0ab2006781588019e098e006783aa8019e0a6a006784808019e08760067828e8019e035a006785a38019e0966006782578019e0956006782538019e0946006785a28019e0996006780058019e04de006785468019e04c60067814c8019e171e006785688019e0626006782468019e01120067800d8019e15660067801d8019e0c960067836f8019e0f1e0067805a8019e01660067836e8183a007703dd001dc2e3c00770ad1001dc025400770061001dc024c007703c90338400de0fda003782e9800de00020037800a800de0986003780f1800de10e6003781a3800de0ab200378158800de098e003783aa800de0a6a00378480800de08760037828e800de035a003785a3800de096600378257800de095600378253800de0946003785a2800de099600378005800de06f200378139800de171e00378568800de146600378356800de09160037858d800de0b6e003781c2800de0626003781bf800de05060037806e800de00360037805e800de008e064a800ac1fb4002b05d3000ac0004002b0b47000ac1154002b0015001bc131c006f0755001bc14d4006f04b3001bc2404006f04af001bc12ac006f04a7001bc128c006f0b45001bc00ec006f038d001bc07c4006f0067001bc098c006f047d001bc2a34006f0937001bc10fc006f04c5001bc06b4006f02fb001bc122c006f04cb001bc00dc0625006783f68019e002a006782e98019e00020067801d8019e071a006780f88019e10e6006781a38019e098e006783aa8019e0a6a006782598019e095e006782558019e094e006782518019e168a006784808019e15a2006780338023e087e008f82208023e0876008f80508023e05f6008f81c58023e098a008f84a78023e0ede008f84b08023e1636008f80228023e12b6037e8033c1fb400cf00150033c174c00cf00010033c00ec00cf038d0033c07c400cf08730033c0d1c00cf03dd0033c131c00cf07550033c14d400cf04b30033c12bc00cf04ab0033c129c00cf04a30033c2d1400cf09010033c2e3c00cf0b470033c2b4400cf051d0033c09bc00cf01ad0033c298400cf04cb0033c019c011f04c50047c08d4011f048b0047c179c011f05b70047c0c4c011f02970047c0a0c011f050d0047c02f4011f009b0047c13ec011f008f0048c09d41805) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa1859c80286051600a1806d80286021206588048c2d1c0123044d0048c112c012302690048c0ef4012307210048c10dc012301bd0048c0694012305fb0048c249c01230b6102fc4023e171e008f85a38023e0892008f82238023e088a008f829a8023e1772008f83aa8023e0996008f825d8023e0016008f83568023e0c1e008f853e8023e0232008f825c8023e04820538800bc0f74002f0b47000bc0004002f05d3000bc0054002f04c3000bc078c002f043b000bc1474002f01ad000bc2984002f0251000bc09bc002f0b8f000bc163c002f04b5000bc12c4002f04ad000bc12a4002f0449000bc111c002f0445000bc12bc002f04b3000bc1374002f0535000bc2cf4002f0a65000bc1d54002f) (ReplayFast.packedGroup 2 0xa1825180286171e00a181ee802860dd200a181ec8028604a200a18261802860fda00a1814d80286168e00a1838f8028614ca00a18048802860ce200a182ec80286001600a183c7802860b4e00a1810380286013a00a1809d8028602b200a1839080286037a00a180d28028616c200a182388028601f2))))
def a14 : List (Nat × Nat) := [(10,0x1c507982ec09e041), (11,0x32e87142580f305d810405a011), (27,0x1c507982ec0f0041), (29,0x8883cc10004101f00b405400c), (34,0x8882b008202d0150074034011), (49,0x7141e60bb04f810405a011), (51,0x5d008e03cc18a0c105e02b013e08701e007403400c), (56,0x32e87142f013609603cc10007f03c80f807803801b80b405400c), (66,0x7141e60c105f02dc15e087), (71,0x1abcba012c07983141820bc05782b011407e01680a8022004), (72,0x17e01f00f306783141820be057821c05a025), (80,0x6ae2fc07142580f305f02f015e0ac04381e409c04101f00b4054011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23825d8008e10ea002383aa8008e05fe0023829a8008e0966002382578008e0956002382538008e0946002384828008e12fa002383e48008e093a002381a58008e14d20023837b8008e116e002382658008e03120902800bc0a44002f0015000bc0004002f0297000bc05a4002f016b000bc057c002f00170011c00dc00470023015a400de052e003784ef800de08aa00378229800de0c4600378118800de158e0037859a80df2004700010011c2d1c00470a630011c12fc004704bd0011c15b4004703890011c0e0c004709750011c066c004701c30011c21ac14d9001784ef8005e0bce0017815a8005e0712001780e18005e04660b7a800ac0004002b0b47000ac163c002b04b5000ac12c4002b04ad000ac12a4002b04a5000ac174c002b0015000bc130c002f0559000bc10ec002f01e3000bc2a34002f051d000bc21cc002f0263000bc09bc002f01ad000bc2984002f0037000bc0214002f00170011c1754004709870011c0aac004702a50011c0a7c004702a90011c128c0047097b0011c129c0047049f0011c12ac00470a670011c24e4004704cb0011c011c004700990011c027c004700a30011c03f4004701470011c0034004702a10011c2a7c004702a30011c01840047015f0011401860102006182ac80186130e0061825180186094e0061825580186095e00618259801860b1e0061848d8018607ba006181ec8018600c20063815a8018e0b2e006380388018e073e00248030c156400c309870030c128c00c304a70030c12ac00c304af0030c12cc00c30b8f0030c2b4400c3058f0030c1ab400c302350030c190400c30b1b0030c0abc00c305b70030c090400c30a950030c2e1400c302830030c0acc00c3045f0030c118400c304090030c202400c308e705bb4011e0ba6004780008011e002a004782618011e03c6004784398011e0ab20047800b8011e0552004781ee8011e0556004785a38011e08760047828e8011e035a004785308011e010a004782ea8011e006e004781ec8011e171e004785688011e01060047815a8011e0046004782458011e01260047804080a8a002f0001000bc0054002f04c3000bc078c002f0b47000bc174c002f043b000bc1474002f01ad000bc2984002f0085000bc00dc002f0251000bc21cc002f07ed000bc0a6c002f0b8f000bc2b44002f058f000bc005c008f07230023c2ba4008f033d0023c129c008f04ab0023c12bc008f091b0023c24e4008f04b30023c018c008f03070023c1234008f00610023c0204008f05df0023c026c008f00470032c03ec00cb00650033c023400cf07d10033c2a4400cf03430033c14ec00cf09230033c1e4400cf07850033c035c0c95006581ec80196171e006585688019601060065804980196069600658356803e200c705d30031c000400c700150031c130c00c701e30031c21cc00c700170031c1c8c00c704a70031c12ac00c704af0031c12cc00c705350031c1d5400c70b470031c10ec00c7051d0031c06b400c70a610031c021400c7033d0031c2ba400c7058f0031c12d400c704b10031c12b400c704a90031c139c00c703410031c00dc00c702510031c2a3400c702630031c0a6c00c702990031c123c00c7048b0031c0bb400c704bb0031c0f7c00c709f30031c020c00c700990033401860b1e006182e98018600020061800a801860986006180f18018610e60061800b801860e46006182538018609560061849c80186168e0061821d801860a3a006180d68018614c20061804280186067a0061857480186096a0061825880186095a006182548018609ce006185468018604c60061814d8018615a20061818380186091a006180408018613ae006183808018604be00618169801860d52006183738018608420ab0800bc0004002f0015000bc130c002f01e3000bc2d1c002f05d3000bc10ec002f051d000bc06b4002f0a61000bc0214002f0037000bc0f64002f0873000bc2a34002f07ed000bc0a6c002f0b8f000bc2b44002f03dd000bc018c002f048d000bc005c00c3009f0030c019400c300610044c054c011300890050c12cc0143071f0050c2404014304af0050c12ac014304a70050c1c640143098b0050c128c014300830050c024c014309910050c071c014309d70050c1514014302970050c03e4014300310050c1454014301c10050c11d413090089826180226168e0089853080226010a0089814c8022601420089825180226177200898044802a6073200a980058132a014305350050c1d54014303dd0050c130c014307ed0050c0a6c0143058f0050c12d4014304b10050c12b4014304490050c111c014304450050c129c014304eb0050c12ac014304af0050c246c014304dd0050c020c014304bb0050c1ab4014302350050c190401430b1b0050c03e401430a7d0050c16dc014302410050c2a54014302830050c12e4014300dd0050c1024014301190050c254416b1008381ec8020e171e008385688020e02be008380418024a011305350044c1d54011303dd0044c0f64011304c30044c1fb40113029b0044c2e3c01130ad10044c151401130bb90044c0284011300a90044c1ab4011304bb0044c057c011300890049402a607ba00a983f6802a6053600a985c7802a615a200a982c7802a6089200a98223802a6088a00a9807c802a614fa00a98049802a6101600a98044802a6131600a981b3802a6095600a9858d802a6127200a9854a802a60bbe05d08050c2b44014305a50050c0d74014303770050c03e41015008f81348023e077a008f80488023e0e42008f82d28023e086e008f80de8023e034a008f84938023e091205fa800bc018c002f03dd000bc0004002f0015000bc130c002f01e3000bc2d1c002f05d3000bc10ec002f051d000bc06b4002f0a61000bc0214002f0037000bc09bc002f0873000bc1fb4002f029b000bc2e3c002f06e9000bc005c011f04ab0047c129c011f098b0047c128c011f00a10047c2ee4011f008f0054c132c015302950054c002c0153056d0054c02440ce1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x61856c8018603a20061803080196094e0065825580196095e00658259801960a6a00658598801960eaa006580318019614fa0065856280196164e0065859a812e200c701c3058640186168e006185308018613be0061825f80186034e0061856c8018604e2006185e380186013e0061804c80186097a00618260801860786006182e2801860df6006185c78018615a2006182518018613020061837b80186116e00618265801860e42006184c280186077a0061845f8018608120061816480186167e0061859a8018616520b388023c062412050023800a8008e178e0023804f8008e0132002380008008e13be002382608008e171e002385a38008e15a20023822a8008e0596002381938008e0ada) (ReplayFast.packedGroup 2 0x18600020061800a8018613be0061843a801860522006185e3801860df60061826080186097e0061825e80186171e006185a38018608ae0061822a8018608a60061822480186088e006182228018604e2006182d680186008e0061853080186034e006183608018602fe))))
def a15 : List (Nat × Nat) := [(10,0xe283cc176041), (11,0x1e60bb04081e4082010), (17,0x3f81e60ce05d82440fc041), (27,0x1c407f83e01e60af04081c00c0041), (35,0x7101f40bc05d82bc13e08b), (48,0x7f83cc17609f04881e408202d), (49,0x3880f307882e415e091), (65,0x5001e607f03c8104078037), (71,0x17e01f00f3062830417c0af04f021c05a025)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa610030c1bac00c304630030c201400c302510030c214400c3003f0030c148c00c303af05da4008e002e002381488008e002a002385e38008e01fa0023804d8008e097a002381ea8008e0b8a002380008008e13be002382608008e171e002385688008e08a60023801180186130e006183d180186056a006181558018609460061824e80186094e0061825580186095e00618259801860a6a006183aa8018600c20065835a801960546006582d280196055e00658591801961682006584e880196055a0065812f8019601e200658068801960e7a0065859b8117a00c309870030c128c00c304a70030c12ac00c304af0030c12cc00c305350030c0a7c00c3058f0030c12d400c304b10030c12b400c304a90030c129400c302a50030c25ec00c3049f0030c299c00c300150030c2ab400c300170030c0a4400c30bc70030c055400c301470030c027c00c3009d0030c025c00c306fb0030c000400c309df0030c130400c304bf0030c12f400c30b8f0030c2d1c00c30ad10030c115400c3028f0030c112c00c300470030c298400c301a70030c1b0400c30ad90030c0a9c00c308510030c2cb400c309110030c1d2c00c300610032c219c00cb02af0032c2c5400cb010b0032c1ef41051006184c380186094600618253801860956006182578018609660061829a801860eaa006185c7801860b1e0061825a801860962006182568018609520061815480186147600618458801860ff60061825c80186167e0a088011c0054004700230030c019400c300890030c0184012700710049c019c05a50089803280226168e0089800080226002a00898040802260522008985e38022602760089804f802260982008981ed8022613be0089825f802260af60089835a8022601120093804980286086600a185a380286002a00a1825f80286000200a180408028600ca00a1835a80286098200a181ed80286178e00a1804f80286027600a181488028613be00a182bd80286011200a1804980286150600a18225802860d4a00a182bc80286051600a182d6802860aee00a1853180286013600a1804c80286097a00a181ea802860b8a00a185c78028615a200a1822b8028608a600a182878028604ba00a1805480286164600a182df80286007200a1851c802860c8a00a1812b80286015a00a180578028603a200a180d380286036600a1853080286014200b180d0802c60d7200b18412802c6092600b1813e802c6021206588057c2b44015f025f0057c060c015f01810057c11ac015f060b0057c0dd4015f021d01b4402b60aee00ad800a802b6098200ad85a3802b6097e00ad8000802b6010200ad8032802b60d6a00ad81ed802b6178e00ad804f802b6027600ad8148802b613be00ad82bd802b6011200ad8049802b6150600ad85c7802b6097a00ad81ea802b6013200ad8225802b60d4a00ad82d6802b60a1e00ad812e802b6015200ad8591802b60b7e00ad801c802b60af200ad8145802b6013600ad82e2802b615a200ad822b802b608a600ad8224802b6088e00ad8222802b6050a00ad8050802b6036600ad82c4802b6100e00ad80e8802b60e1a00ad838d802b604be00ad8270802b608d6071e8054c15dc015304c10054c2b44015306f10054c0be401530281036c40286168e00a1800080286002a00a1804080286052200a1837d8028613be00a1827e802860c6600a1853180286178e00a1804c80286098200a181ed80286097a00a181ea802860b8a00a185c78028615a200a18591802860b7e00a1801c802860db200a1832280286050200a1812b802860b4600a1828580286051200a1813e820e2012702910049c12f4012703d50049c2e3c012702df0049c2c8c0b79008984ef802260af200898145802260b5a008985a38022614c60089825f80226171e008982268022608960089821880226037e008980d1802260ade008984c6802260f7200898143802260bf2008980ba802260dd6008981378022605be0089816d80226011a008980688196200cb0b470032c000400cb00150032c020400cb0a630032c0a4400cb0bc70032c051c00cb009f0032c025c00cb04c10032c0f6c00cb09df0032c12fc00cb0ad10032c113400cb044b0032c01940113057b0044c0224012704310049c068c0127056f0049c1ee4012702870049c17e4012701750049c09bc01270af70049c06fc011b0b8f0046c17f4011b02690046c19c4011b05d90046c095c011b07370046c184c011b021b01b54022600020089800a8022613be008985a380226010200898032802260af200898145802260aee0089835a802260af6008985c780226161e00898130802260522008985e38022602aa0089809d80226013e0089804d80226097a008981ea80226098200898222802260112008d859a80236011a009385918024e0142009383718024e0a6200938049802a604c600a9841a802a606e200a9835d81a8a014306fb0050c2e3c0143071f0050c0dec014303310050c2cac0a69009385c78024e002a009385878024e178e009380aa8024e02760093804f8024e0136009382608024e097a009383718024e0a620093801c8024e106a009381b88024e0faa05be8046c15dc011b00150046c2f1c011b01550046c026c011b04c10046c0f6c011b04bd0046c0ddc011b06f10046c0e1c011b06e30046c0a04011b04090046c01f40cfd008982bb802260d6a0089814880226178e0089807e80226171e0089856880226164e008981be8022606ee008983788022601e20089807180226050206788040c298c010302310040c070c14ed0067825f8019e02fa00668038c000400e3043d03e44019e0002006785a38019e14c6006784ef8019e097e0067822b8019e08a6006780cc8019e0866006782ff8019e03a2006780d3825da00cb00610032c000400cb0b470032c298c00cb02910032c005400cb09df0032c12fc00cb0b8f0032c115400cb0b0f0032c1f2400cb00470032c0d1400cb0a610032c1b0400cb017f0032c2c9c00cb02250032c066c0c01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb1b0044c179c011302910044c1bec011300810044c18cc011304410044c2f1c011301470044c026c011300990044c1304011303db0044c12f4011303d50044c171401130b8f0044c2b44011304490044c111c011304450044c14d401130a950044c29f4011307550044c2c8c01130b270044c16f401130a830044c10cc011305bf0044c143c011309c30044c0974011308070044c1c6c01130b370044c1384011308c70044c0c1401130035056e401960002006585a38019600460065853280196002e0065800a80196178e006580a380196013a0065804d801960982006581ed80196097a006581ea801960b8a0065837d8019613be0065825f80196171e0065856880196130e006583d180196056a0065825180196093a0065824580196046a0065858d80196094e006581518019614ee006582db80196055a0065825580196050600658257801961766006585e7801960966006582d580196167e006581578019600c200658153801960c52006584638019603520065859b801960b6a0065839e8019604d6006580378234200c309870030c128c00c304a70030c12ac00c304af0030c12cc00c300150030c2ab400c3029f0030c0a9400c306a10030c000400c30b470030c299400c30bc70030c026c00c300970030c171400c309df0030c130400c304bf0030c09cc00c30ad10030c163c00c304b50030c12c400c304ad0030c12a400c304a50030c114c00c306c30030c274400c301ad0030c097c00c3) (ReplayFast.packedGroup 1 0x11300010044c0054011304bf0044c277c011302350044c173c0113044b0044c2d1c01130a650044c29dc011301b90044c1a940113))))
def a16 : List (Nat × Nat) := [(17,0x3cc19c0bb03f01e4082010), (48,0x7983b819e0bb05482400c205e02a010403e010), (50,0x3cc17609003f01e4082010), (51,0x3880f305d827c132091), (56,0x3880f305d82b413e091), (64,0x3880ff07882bc122084), (68,0xd5e0ff079833c17609e04882000f2041), (70,0x2580f306482e01600a9053024411c08803000f005a02a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6183148018610ca00608046c005c011b02b10046c0004011b00150046c277c011b05c50046c2f1c011b00970046c026c011b015b0046c2ab4011b04bf0046c10d4011b00230046c0a8c011b01a70046c2b64011b04570046c114c011b01d10046c097c011b005b0046c0ad4011b07c10046c0abc011b0a190046c0acc011b01650046c163c011b04b50046c12c4011b04ad0046c12a4011b04a50046c2144011b01550046c027c011b04c10046c12f4011b0b8f0046c15ec011b02ab0046c20d40dc5005b82c78016e096a005b82588016e095a005b82548016e094a005b84288016e130e005b82518016e094e005b82558016e095e005b82598016e097e005b821a8016e155a005b82608016e097a005b85688016e0892005b82238016e088a005b814a8016e0e5e005b85f18016e0e36005b802d802360b2e008d8270802360e76008d8387802360542008d814b80236152606c6802dc2b4400b70453002dc1c2c00b70865002dc09fc00b7073301564008e0002002384ef8008e097e002385a38008e08ae0023822a8008e08a6002380238008e14c2002380d38008e02fe01d0800bc0054002f0bc7000bc056c002f0147000bc0274002f04c1000bc0f6c002f04bd000bc0f54002f05c5000bc1bec002f0001000bc277c002f04bf000bc2e3c002f0b47000bc163c002f04b5000bc12c4002f04ad000bc12a4002f04a5000bc1154002f028f000bc112c002f00170011c008c00b70141002dc016c011b09870046c2ab4011b04a30046c129c011b04ab0046c12bc011b04b30046c14d4011b008d0056c214c015b0a6f0056c011c015b0a610056c069c015b06c10056c05fc015b02a70056c2cb4015b09110056c1d2c015b014f0056c207c015b045d0056c0a2c015b02830056c16d4015b01d704e740236130e008d825180236094e008d825580236095e008d825980236155a008d825e802360282008d80ad80236028e008d804d80236012e008d804c802360982008d81e180236097e008d8568802360b1e008d825a802360962008d8256802360952008d8252802360892008d822380236088a008d83c6802360e1e008d838d8023609c2008d848980236135a008d8206802360d16008d81f58023610a2008d836c8023609da008d81508023604d2059a802dc005400b704bd002dc050400b70ad1002dc1ed400b70295002dc0a4400b70bc7002dc056c00b70147002dc04ec00b7009b002dc025c00b703d5002dc171400b706fb002dc130400b704bf002dc000400b70b8f002dc2d1c00b7005b0046c15b4011b008d0056c018c015b00a10056c0a24015b00a90056c14d4015b00930056c12cc015b0a830056c12bc015b04ab0056c129c015b04a30056c1514015b09810056c1e34015b070f0056c00e4015b07430056c0ecc015b068b0415402a6171e00a9854782822014304410050c1154014304510050c16340143062f031f4024e097a009385688024e0a6a009382598024e095e009382558024e094e009382518024e0a8a009384c28024e0f1a009383878024e122607428044c1154011304510044c18fc011306b102a14018e15a2006383da8018e052a006382608018e07b6006382e28018e0df60063825e8018e171e006386038018e062a0063854d80e1a00b70001002dc2d1c00b70a63002dc005400b709df002dc130400b704bf002dc115c00b70455002dc114c00b7044f002dc112400b70447002dc113400b70071002dc019400b70047002dc298400b701a7002dc05fc00b7005b0031c074400c700630044c11bc011305b50044c075c011306370044c1644139d00658220801960b5a0348802dc000400b70015002dc023400b70067002dc277c00b70875002dc0a4400b706fb002dc12fc00b70b8f002dc1b0400b7017f002dc1cd400b7062f002dc1af400b70afb002dc0b8c00b70387002dc0b2416490023800b8008e002a002385e38008e013e0023804c8008e0df6002380008008e13be002385c78008e15a2002380118016e00ca005b802d8022609160089843a8022600e20089803380226064e0089817f8022606960089817280226116e00898585802260706008980cd82af200b70291002dc005400b704c1002dc0f6c00b705c5002dc1bec00b70001002dc277c00b704bf002dc2e3c00b70b47002dc016c0113008d0044c02240127034b0049c06a4012701b90049c2f24012705850049c0ce40127026b0049c069c01270afd0049c235401270a610049c09a40d9d008d80e18023604660b7a8044c12ec0113038f0044c2f1c011301470044c027c011300970044c1304011303db0044c2e3c0113044f0044c0e24011300890046c0ce4011b0adb0046c0ef4011b07fb0266402260976008983aa802260a6a0089825980226095e0089825580226094e0089848280226168e00898532802260522008984ef80226097e0089856880226089a00898225802260862008980df802260b52008980d1802260ade008984c68022604de00898143802260bf2008980ba802260dd6008980468022615ee02e4802dc000400b70b47002dc299400b70291002dc005400b70bc7002dc051c00b700a5002dc027400b704c1002dc0f6c00b704bd002dc0f0c00b703d5002dc171400b706fb002dc277c00b704bf002dc2e3c00b70ad1002dc08d400b705e7002dc2c6c00b70081002dc29dc00b705b7002dc173c00b70633002dc06e400b70283002dc022400b704b3002dc12bc00b704ab002dc129c00b704a3002dc1c8c00b70721002dc151400b703bd002dc244400b7005b0049c01bc0127006b0049c00d4012708d10049c1d2406f9005b82598016e095e005b82558016e094e005b82518016e002a005b85e38016e013e005b804d8016e0982005b81ed8016e0b8a005b85c78016e15a2005b82318016e0e76005b803c8016e1302005b83398016e0bb2005b81448016e0e4a005b81108168a006b0b8f001ac2cb4006b006f001ac00d400b7006b002dc234400b70a09002dc167400b70743002dc016c1789) (ReplayFast.packedGroup 3 0x71b0056c1264015b03b1040340236097e008d83e5802360ae2008d812182f8a00c30ad10030c0a3c00c303ad0030c279c00c3085f0030c1a6400c309f10030c0fbc00c303e70030c11a400c30ae103bd4016e002a005b85568016e097e005b800b8016e0562005b821a8016e0046005b81518016e178e005b80ad8016e0136005b804b8016e0b8a005b837d8016e0002005b84ef8016e097a005b85a38016e0b1e005b825a8016e0962005b82568016e0952005b82528016e08ae005b822a8016e08a6005b80d38016e15b2005b80e88016e10a2005b812f8016e082a005b802d80186056a006183e080186011a0061811a8018616360061853b80186149e006182da80186055a0061814180186035e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b1002dc261c00b702a5002dc0a7c00b70aad002dc10d400b704a3002dc25ec00b704a7002dc127c00b704ab002dc299c00b704af002dc12cc00b70023002dc0a8c00b7005b0030c298400c30ad70030c240c00c308570030c098c00c300610046c2144011b008d0056c0ab4015b05890056c14ec015b070d0056c118c015b04e10056c00cc015b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c1002dc12fc00b704bd002dc000400b70b47002dc2b4400b7058f002dc12d400b704b1002dc12b400b704a9002dc129400b70455002dc112400b70447002dc111400b7) (ReplayFast.packedGroup 0 0x2dc005c00b70015002dc2f1c00b7009b002dc025c00b70099002dc171400b7))))))
def a17 : List (Nat × Nat) := [(11,0xf305d81e4082010), (17,0x3880f305e02ec17009f), (26,0x5e027412807983c016e08003c81900a803e01e00ec07003701680a403e017), (45,0xf305d8240082010), (49,0xe203f01e60f004f01fc0f2041), (50,0x3880f305e82ec15807c), (68,0x2000fd07983c01760ac), (73,0x38107102fc11e08c03cc13c09804001fc0f203e), (80,0x7f03f41f00f307803b01800bb), (84,0x7030bf05e02e00f307801fc0f207603600f8076038)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ad0030c12a400c304570030c115400c304510030c112c00c30abf0030c139c00c300230030c271c00c30ad70030c240c00c305770030c03bc00c305bf0030c098c00c300130030c191400c3091d0030c0f3c00c3025d0030c0a0400c308930030c10b400c302890030c1a9400c305a30030c1b0c00c3023504bf4012e002a004b825f8012e086a004b80008012e035a004b812a8012e002e004b85e38012e013a004b825e8012e07aa004b84ef8012e171e004b85a38012e0b1e004b825a8012e0962004b82568012e0952004b822a8012e08a6004b82288012e04e2004b821e8012e120e004b82bd8012e138e004b856b8012e0a8a004b83b28012e144e004b81888012e09ca004b83cf8012e009600618464801860c360061813480186050e00618086801860a1e006183128018609260061810f8141200b70017002dc005400b70bc7002dc027c00b7009d002dc025c00b704bd002dc0f5400b70001002dc277c00b704c1002dc12fc00b70b8f002dc2d1c00b70ad1002dc163c00b704b5002dc12c400b704ad002dc12a400b704a5002dc115c00b70453002dc111c00b70a61002dc069c00b70ad9002dc016c00c304350030c074400c3025f0030c05fc00c309930030c105400c300ef0030c151400c302bb0030c213c00c3049d0030c1f3c00c30a690030c132c00c300610033c06a400cf0a270033c139400cf07110033c001400cf027f0033c20a400cf0287024340186171e00618568801860b1e0061825a8018609620061825680186095200618273801860ffa0061813480186079e0061851d801860f66006183498124a00b70b47002dc298400b70001002dc005400b709df002dc12fc00b701a7002dc2b6400b70017002dc2f1c00b7009f002dc027400b70097002dc026400b704c1002dc12f400b70b8f002dc2b4400b70455002dc131c00b70313002dc0b8400b70755002dc1b0400b70535002dc0cd400b704b3002dc274c00b704af002dc12ac00b704a7002dc128c00b70b45002dc132c00b70887002dc0bec00b70185002dc289400b70723002dc0ef40ff90017800a8005e178e0017804f8005e0132001780008005e13be001782608005e171e001785a38005e15a20017822a8005e002e005b802d801860f9a00618263801860eaa0061829a80186096600618257801860956006182538018609460061848280186168a006180308019e06260067843a8019e00e2006780238019e05f6006783918019e116e0067837b8132a00c300170030c005400c3005b0030c1f3400c300670030c0b8400c304c70030c1d5400c305350030c12cc00c304af0030c12ac00c304a70030c128c00c30b450030c241400c30bc70030c027c00c3009b0030c025c00c304c10030c0f6c00c304bd0030c0f5400c305c50030c12fc00c300010030c2e3c00c30b470030c2b4400c304550030c00c400c300ad0030c1b8c00c306990030c220c00c3008d0030c1c7c00c300610057c109c015f04310057c072c015f0ad70057c0cd4015f0a610057c28a4015f04cb0057c0e94015f08010057c02bc016303cf0058c19c4016303470058c05dc0f6100af8018802be15a200af84f8802be0c8e00af8249802be04a608968056c0054015b04bd0056c005c015b005b0056c1f34015b00670056c0b84015b00310056c131c015b07550056c14d4015b04b30056c12bc015b04ab0056c129c015b04a30056c2d14015b09050056c2f1c015b009f0056c025c015b04c10056c0f6c015b03d50056c0004015b09df0056c2e3c015b0b470056c2b44015b04550056c098c015b00790056c00fc015b09030056c2894015b04cb0056c1c8c015b0bb70056c1f140c8d008d8133802360f9a008d817080236098e008d83aa802360a6a008d825980236095e008d825580236094e008d848280236168e008d853180236178e008d804d80236012e008d82e28023613be008d825f80236097a008d85688023608ae008d822a8023608a6008d822380236088a008d8371802360d32008d838f802360506008d80308023615ae008d853080236034e008d80e8802361326008d820c80236011a00ad81bf802b6128e00ad828081c72011b044f0046c1124011b02190046c067c011b060b0046c0854011b0179027a40186097a006183e68018605c2006180188018604ce00618263801860eaa0061829a8018609660061825780186095600618253801860946006185a280186058e006185e38018601360061804b801860132006182e28018613be006182608018615a2006181478018605f60061851f80186075a0061842f8018600c2008d8046802b607ce00ad84f8802b61156077a8033c005c00cf00150033c016c00cf07cd0033c131c00cf07550033c14d400cf04b30033c12bc00cf04ab0033c129c00cf04a30033c2d1400cf09050033c000400cf0b470033c298c00cf0bc70033c027400cf009b0033c026400cf04c10033c0f6c00cf04bd0033c0f5400cf05c50033c277c00cf04bf0033c2b4400cf04550033c2a0c00cf04330033c019c015b02fb0056c0c4c015b00390056c0184015b037f0056c0684015b00ad0057c1cec015f046b0057c0a0c015f071f0057c0864015f0ac30057c240c015f0a610057c069c15b100ad8260802b6007200ad8263802b60eaa00ad829a802b6096600ad8257802b6095600ad8253802b6094600ad85a2802b613be00ad825f802b6097a00ad85c7802b615a200ad8229802b604be00ad8035802b6006600ad84e8802b60f8e03348046c00e4011b04c70046c1d54011b05350046c2b44011b073b0046c11ac011b06f50046c0a0c011b071f0046c0e34011b023502db400ce13be0033825f800ce097a003385a3800ce08ae00338229800ce04be003380198023603a2008d80d38126200c304c10030c00e400c305350030c12cc00c304af0030c12ac00c304a70030c128c00c304bd0030c2b4400c305890030c1c3400c307430030c1cfc00c3073d0030c201c00c30a150030c0e7400c30bb70030c0e7c0b4d) (ReplayFast.packedGroup 3 0x650007c25fc001f03b10007c003c00cf07c10033c122c00cf06830033c0d0c00cf02250033c090c0d19004b812a8012e002e004b800a8012e178e004b804a8012e0df6004b80008012e13be004b825f8012e171e004b85688012e08aa004b82d38012e0096006780308019e1306006780238019e0852006782208019e1392006782d68019e12fe006783e08019e0916006781a28019e06820067806a8019e0f2e006783b78019e0eae006782498019e0c9e006781948019e04a607b28030c005400c304bf0030c10d400c300010030c06b400c300170030c2f1c00c3009f0030c026400c304c10030c0f6c00c306fb0030c277c00c30b8f0030c2d1c00c30ad10030c163c00c304b50030c12c400c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf800a8003e178e000f804c8003e0982000f81ed8003e0002000f85688003e08aa000f800780186087a0061851280186120e0061856b8018604c600618077801860dca05be8007c005c001f00150007c2f1c001f00990007c1bec001f00010007c277c001f0ad10007c1154001f00610007c260c001f00470007c1104001f09c90007c16b4001f) (ReplayFast.packedGroup 0 0x3e002e))))
def a18 : List (Nat × Nat) := [(7,0x3e41e60bb045810403c005), (11,0x7982ec082010), (25,0x2aa07101e60b8057807c02e004), (37,0x2aa03e41e60bb045810403c004), (45,0x1e60bb04501e008201e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58f0008c12d4002304b10008c12b4002304a90008c1294002302e10008c0b34002309850008c0b3c002302b70008c128c0023097b0008c129c002304d90008c12ac00230a690008c12bc002304b30008c2cc4002300110025c01e40097003f0025c1ba40995001182598004600020011800a80046097e001185a38004600520011853080046034e0011822b8004613be0011822980046086a001180e88004604be001180158004604a20011800780046002e001185e380046013e0011804d800460982001181ed800460b8a0011837d80046171e00118568800460b1e0011822480046088e001182228004608d600118231800460caa0011826e800460506001182ef800461822001180088012e046a004b81198012e1402004b84bf8012e15420a7c8016c00ac005b0b470016c00a4005b0a610016c0004005b00150016c277c005b04bf0016c069c005b0ad90016c003c005b02670016c005c005b0bc70016c027c005b00990016c1bec005b04c10016c2e3c005b0ad10016c163c005b04b50016c12c4005b04ad0016c12a4005b04570016c1154005b02650016c2bd4005b00390016c1244005b09850016c2894005b01df0016c139c005b026f0413400ae168e002b8014800ae14c2002b8000800ae002a002b84ef800ae097e002b80d3800ae15b2002b8007800ae002e002b837d800ae15a2002b821e800ae1392002b82d6800ae15ea02d28014c003c005300170014c005400530bc70014c026c005300990014c1304005303db0014c1714005300010014c2b44005302550014c012c005300290015c10f4005709c90015c16b400570a170015c00e4005706e50015c2ba40b4d00298000800a6035a00298207800a604aa0029800b800a6002a002985e3800a6013600298260800a607b60029825e800a607aa002982e2800a60df6002984ef800a6097e002985c7800a615a20029822a800a6138e0029856b800a6120600298131800a608360029802d800a600ce0029857a800a60052002b8534800ae0752002b859e800ae1776002b84af800ae1336002b815b800ae0eaa002b8141800ae0e3e002b856e800ae175a002b8119800ae0586002b8504800ae0f9601048014c099c005300150014c2f1c005300a50014c028c0053009b0014c1304005303db0014c12f4005303d50014c171400530ad10014c1124005304450014c111c0053072b0014c113c0053044d0014c112c0053049d0014c00a4005703b50015c0fd4005703b70015c0ee4005703f70015c0fe4005708430015c226c005704d50015c147c005704730015c135c005707430015c1334005701510015c05340057038f0015c12ec00570a1902d5400a6093a00298568800a6002a0029837d800a6002e0029857a800a6097e0029821a800a6178e0029804f800a6013200298260800a607b600298000800a613be002985c7800a6168e002982c7800a6096a00298258800a6095a00298254800a6094a0029822b800a608a200298224800a6088e00298222800a60896002984bd800a612fa0029826c800a6094600298253800a6095600298257800a6096600298014800ae15d2002b8009800ae0c8a002b8444800ae079e002b812e800ae0502002b8449800ae085a002b8144800ae0d4a002b82d1800ae0d86002b84bf800ae0b56002b8118800ae02320a7c8014c128c005304a70014c12ac005304af0014c12cc005304bf0014c10d4005302670014c2f1c0053013b0014c02740053009b0014c0264005304c10014c0f6c005305c50014c1bec005309df0014c12f400530b8f0014c2b440053058f0014c12d4005304b10014c12b4005304a90014c1124005304470014c1114005306b50014c289c005307650014c1394005305370014c29f4005302970014c01c4005300290015c00b4005708d50015c09ac0057006b0015c16d4005706550015c0a2c0057002b032c400b6171e002d8568800b604d2002d81e7800b60be6002d8322800b60512002d80168116a00e304530038c114400e302870038c043400e306250038c087c0925002981ea800a6171e00298568800a611de00298337800a604d600298035800a604d2002981e7800a60b6a0029832a800a60be600298322800a6051600298014801c6051206568033c163c00cf04b50033c12c400cf04ad0033c12a400cf04a50033c0ae400cf02e90033c29a400cf097b026d4016e15a2005b800b8016e002a005b85e38016e0136005b82e28016e097a005b82ed8016e04ce005b804e8016e012e005b804c8016e0982005b81ed8016e07aa005b80008016e13be005b825f8016e171e005b85a38016e0b1e005b825a8016e0962005b82568016e0952005b824c8016e0dca005b84c08016e00b6006782bd8019e09ce006783b28019e144e0067817c8019e09ca006785148019e0f3e006781df8019e1132006781668019e0cde006782498019e043e006781438121a00b70ad1002dc005c00b70015002dc130400b703db002dc2f1c00b70099002dc1b9400b70981002dc128c00b704a7002dc12ac00b704af002dc12cc00b70535002dc1d5400b7009b002dc171400b704bd002dc176c00b70267002dc056c00b7009f002dc1bec00b704bf002dc000400b70b8f002dc115400b70451002dc1ba400b70011002dc01ec00b70a01002dc0a2400b7005b0033c25fc00cf04bb0033c163400cf063f0033c2a5400cf02970033c03cc00cf07390033c208c08c5005b82df8016e13be005b83e08016e1432005b817c8016e023205aa8025c103c00970b470025c2b44009704550025c131c009707550025c14d4009704b30025c12bc009704ab0025c129c009704a30025c241400970b450025c2b5c009709030025c0bec009702630025c285c009706e5024c4003e002a000f80008003e08aa000f802d8003e001e004b81898012e008e004b84838012e0b5a03468007c0054001f00670007c003c0095006780008019e08aa006780308019e008e006784838019e0b5a0ae88030c03bc00c302bb0030c127414d1) (ReplayFast.packedGroup 3 0x4b82588012e095a004b82548012e0896004b829a8012e1772004b802d8012e0096008d8272802360d4a008d8002802360a1e008d812e8191a00b705ab002dc25fc00b708a1002dc1f041411004b829a8012e0eaa004b800a8012e097a004b80188012e04ce004b85e38012e02b6004b804f8012e0136004b82608012e07b6004b82e28012e171e004b82298012e0892004b82238012e088a004b850c8012e16ae004b825d8012e14fa004b80448012e0a4a004b81248012e0ad6004b841f82a520023002d0008c2d1c002300290008c2984002300010008c0054002309df0008c12fc002301a70008c2b640023000f0008c005c00230bc70008c027c002304c10008c0f6c002306fb0008c2e3c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b821a8012e15a2004b80078012e178e004b804d8012e002e004b80088012e15e2004b85a38012e0052004b85308012e04a2004b825e8012e07aa004b804b8012e0062004b83e78012e0b4e004b81d58012e14d2004b824e8012e0982004b803c8012e00fa004b80158012e02aa004b804f8012e0df6004b80008012e13be004b82c78012e096a) (ReplayFast.packedGroup 0 0x4b800a8012e097e))))
def a19 : List (Nat × Nat) := [(7,0xf305d81e008201e), (8,0x3cc1760ac03c010405a018), (20,0xf305d822c0f0041), (21,0xf305e82ec0f0041), (22,0xf305d81e008201d), (37,0x6af07c83cc1760ac03c010405a01b), (48,0x2aa83cc13c01e), (51,0x2aa83cc13801c), (56,0x3e41e60b804c81c40d2029)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb0015c130400570b8f0015c2b44005707550015c12ec00570c070015c050400570a8f0015c0a24014100298141800a6001e0029800b800a6002a002985e3800a602760029807e800a6014a00298260800a607b6002982e2800a60002002984ef800a6097a0029822a800a608a600298283800a60c06002982db800a6052e0029811a800a60af60029838f800a606ee0029829a800a6158a002983aa800a606f6002985a0800a606ea0029806e8305a0023000f0008c0a44002300170008c0054002304c10008c0f6c002304bd0008c0f5400230bc70008c0004002309df0008c2e3c002300110014c141c005305b70014c08d40053057b0014c1ad4005302c10014c0ddc005303310014c2c7c0053010b046f40046002e0011800a80046178e0011804e800460132001182608004607b60011825e8004607aa001180008004613be0011825f80046171e001185a38004615a20011822a80046002200298172800a6064e00298165800a609760029819c800a60eaa0029829a800a6096600298257800a6095600298253800a6094600298482800a612fa0029824e800a614d2002982d3800a60dca002983ff800a605fe00298135800a615ae0029856c829820023056d0008c003c002300150008c2f1c0023015b0008c028c0023009b0008c025c002304bd0008c1304002303c30008c0f54002305c50008c1bec002300010008c277c002304bf0008c2e3c00230b470008c2b440023058f0008c12d4002304b10008c12b4002304a90008c1ed40023015f0008c0504002300730008c09ac002300110014c0194005300290015c08cc00570bad0015c298400570ad90015c2614005702d10015c024c005702d30015c28ec165d00298008800a6002a0029825e800a6001e002980a0800a602be00298148800a6002e0029812d800a6178e002980ad800a6028e0029809d800a601360029804b800a607aa002982e2800a60df600298000800a613be00298260800a6097e002985a3800a60c5200298031800a60b7200298050800a614c200298144800a615b2002980548024a002300150008c12f40023000f0008c05040023015f0008c15b4002302910008c005c00230bc70008c056c0023013b0008c1714002306fb0008c0004002309df0008c130400230b430008c113c002301a90008c1d94002305b50008c018c0023028b0008c02840023081f0008c0a240023022f0008c029c002308490008c134415b5000f800b8003e002a000f85e38003e0136000f82e28003e0df6000f80008003e13be000f825f8003e168e000f85688003e08ae000f822a8003e08a6000f80078004604ce001180148004614c2001180d38004615b200118008800ae0352002b8512800ae0d6a002b82c2800ae04c6002b8532800ae036e002b80dd800ae0b6a002b811a800ae0056002d8170800b605ca002d821a800b60a6e002d84bf800b603a2002d8124800b604be002d816e800b601e604628015c00040057000f0015c099c005700150015c0044005706b50015c06a4005709df0015c12fc00570b470015c00a400570a610015c069c00570a650015c16d4005702350015c1614005701b70015c115400570a250015c098c005702510015c005c00570bc70015c026c005700970015c12f4005703d50015c1714005706fb0015c130400570ad10015c0a3c00570af10015c00c40057002b0016c2bac005b07cf0016c14d4005b05a70016c1d54005b0b010016c12ec005b00050016c21fc005b06f50016c205c0c8d001185a3800460052001185308004600020011800a8004613be0011825f80046034e0011856c80046001e0011800b80046178e0011804d80046012e0011825e8004607aa00118568800460022002d8574800b605a6002d8578800b60062002d83e78132a002300010008c0054002304bf0008c2d1c002300290008c2984002301a70008c09440023000f0008c005c00230bc70008c026c002300970008c12f4002303d50008c1714002309df0008c2b440023058f0008c115c002304530008c113c002304490008c0044005b0af10016c00c4005b07cf0016c169c005b004b0016c10d4005b002d0046c0744011b046b0046c118c011b04190046c1054011b02830046c00ac011b0bb90046c128c011b04a70046c12ac011b04af0046c1374011b008d004ac0844012b0587027a402360a6a008d83aa80236002e008d800a802360df6008d800080236046a008d81198023612fe008d825d802360112008d80798023604920a948015c0054005705c50015c2b440057000f0015c2f1c0057009b0015c12f4005700310015c118c0057046b0015c12fc005700170015c2bc400570b470015c00a400570a610015c0944005703d50015c025c005707cf0015c169c0057004b0015c10d40057002b0046c12cc011b071f0046c12bc011b04ab0046c129c011b04a30046c01f4011b097d0046c1274011b0a690046c0e9c011b07830046c1df4011b09f10046c09fc011b00050046c124c011b04870046c08ac0e41007d8141801f6002e007d800a801f6178e007d8052801f60146007d8260801f607b6007d825e801f60786007d81ea801f60b8a007d837d801f60002007d84ef801f6076e007d81dc801f615d6007d8039801f608e6007d8608801f602ae007d811a80c9a009704c70025c2d14009707550025c128c009705350025c129c009704b30025c12bc0955002d8568800b6001e002d800a800b6178e002d804d800b6002e002d8008800b615e2002d85a3800b60052002d8530800b604a2002d825e800b607aa002d804b800b60062002d83e7800b60b4e002d81d5800b614d2002d824e800b60982002d803c800b600fa002d80168012e00ce004b80aa8012e013e004b81ed8012e0df6004b80008012e13be004b85c78012e0096008d825980236095e008d825580236094e008d82518023612fa008d85f0802360d92008d82ec802360512008d818f8023600b6008d82d58023612fe008d8450802360f820322802dc08840b45) (ReplayFast.packedGroup 4 0x5b02670016c15b4005b00150016c12fc005b04310016c2b44005b00170016c2f1c005b009b0016c1714005b04bd0016c176c005b000f0016c0264005b04c10016c0f6c005b00010016c163c005b04b50016c12c4005b04ad0016c12a4005b04490016c1114005b04470016c1cac005b028b0016c08cc005b002d0031c0d2c00c70ae90031c0b4c00c704e70031c0d1400c700f30031c018c00f705a7003dc00ac00f704e3003dc022400f706e5003dc1bcc1301007384ef801ce097e007380d48289a005b000f0016c005c005b00150016c2f1c005b015b0016c027c005b00990016c1714005b00010016c277c005b04c10016c12fc005b04bd0016c2e3c005b0ad10016c1154005b05ad0016c00b400e703890039c0b7c00e701410039c286c00e706eb0039c01ec00e70ad70039c209c05f1002d800a800b60b5a002d8007800b6002e002d85e3800b6028e002d804f800b60132002d8260800b607b6002d825e800b607aa002d82e2800b60002002d84ef800b6097e002d85c7800b615a2002d822a800b6051e002d80b4800b60056002d829a800b61776002d8259800b6095e002d8255800b6094e002d8251800b6130a002d85f0800b60dd6002d856b800b61302002d8372800b61042002d8413800b61126002d81e9800b60772002d82ee814420057000f0015c0a44005700150015c2f1c0057015b0015c051c0057013b0015c12f4005703d50015c17140057))
def a20 : List (Nat × Nat) := [(7,0x7982ec0f0041), (8,0xf306f02ec15009e047013808201a00c0058014006), (20,0x3fc1e60bb04f017c09c041), (21,0x1c0c1fc0f307802ec0e2041), (22,0x7f03cc1de0bb05602a40be04100f806803000a), (37,0x2aa83e01e6078), (45,0x1fa0f3076033417609d), (57,0x3880bb05782b415208e), (62,0x3cc19e0bc05d82e00be0410118068032016)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1182608004607b60011825e8004607aa001182e2800460df6001180008004613be0011813980046171e001185688004608a6001182238004604ce001180088006e04c2001b85788006e15e6001b80188006e1392001b83e78006e003600298136800a613a2002982dd800a604a2002982d3800a600ce00298013800a60dc60029834c800a60052002d8141800b60ada002d80b8800b60466002d85d4800b60072002d8016800fe0e5e003f858c800fe0976003f8251800fe0eaa003f8253800fe0a6a003f8255800fe096604ae801cc0514007300df034f400b604ce002d800a800b6097a002d85e3800b60136002d82e2800b60022002d8568800b60002002d8139800b607aa002d804b800b60146002d80a3800b6001e002d800b800b615e2002d8018800b60f9e002d800d800b604da002d8223800b604c2002d8229800b613be002d84e8800b60b76002d8128800b6004e002d834c800b60dc6002d8014800b60ada002d8141800b60df6002d85c7800b60132002d8579800b61392002d80b8800b60466002d825f800b60862002d803e800b61226002d8147800b609e2002d83a1800b6005602c48013c2b44004f04bd0013c244c004f04c10013c0104004f00270016c0edc005b08430016c2ef40e85002782608009e0082002781d58009e15a20027825e8009e1226002781478009e09de002782788009e028a0027806f8009e177a0027843d8009e0d6e002781e98009e07fa0668800dc005c00370ad1000dc0054003704bd000dc0f5400370011000dc2f1c00370097000dc00c4003707cf000dc1bec00370b8f000dc02640037009b000dc2bcc003709c9000dc003c00370913000dc2bc40037009d000dc1714003704c1000dc000400370b47000dc11540037028f000dc2bac0037001b0013c098c004f03ab0013c0104004f09030013c2984004f04cb0013c0944004f008d0013c13c4004f00df03884006e002a001b82e28006e0982001b837d8006e002e001b80088006e15d6001b85688006e097a001b81ea8006e178e001b804b8006e0062001b83e78006e001e001b84898006e0136001b85788006e04c2001b81338006e0522001b80528006e013a001b81ed8006e0002001b84ef8006e097e001b85c78006e051e001b82ed8006e0dc6001b837f8006e0d32001b83808006e0052001b812c8006e15da001b80468006e0ada001b81198006e1396001b83888006e000a001b81358006e01be001b83be8006e1052001b82da8006e09e2001b82898006e04de0bc48008c099c0023000f0008c005c002300150008c2f1c002301470008c027c0023009d0008c12f4002303d50008c0004002309df0008c12fc00230b470008c114c0023001b0008c0044004f03a90013c097c004f006f0013c01ac004f09d10013c009c005b02550016c2984005b01a70016c2b64005b002d001cc01ec007306b5001cc08cc0ff1002782298009e002a002780008009e13be0027800d8009e00220027812f8009e13a20027825e8009e097e002780358009e00de002781d48009e15a20027800b8009e178e0027804d8009e0b8a002782ed8009e04ce002780078009e028e0027804f8009e013a0027804c8009e0982002781ed8009e07aa002785a38009e08ae0027822a8009e00720027821e8009e0d6a002785328009e0eca0027803d8009e0866002780e88009e004e003f80d3800fe15ae0a608013c006c004f00110013c097c004f04570013c0054004f04bf0013c0004004f09df0013c114c004f04bd0013c0f54004f0bc70013c0274004f01470013c003c004f006f0013c01ac004f09d10013c099c004f04c10013c0f6c004f00990013c027c004f00170013c2b44004f009b0013c1714004f05db0013c0ea4004f00390013c1ad4004f0b470013c2994004f07650013c01ec004f04330013c0744004f04550013c2894004f01a90013c10f4004f06fb0013c2e3c004f04490013c111c004f04450013c1244004f040f0013c106c004f00790013c00fc004f042b0013c23fc004f01b30013c2eb4004f02830013c197c004f00930013c1ffc004f04990013c29a4004f00670013c1274004f06450013c009c012b0789004ac186c012b097d004ac042c012b04a3004ac29f4012b04a7004ac12cc012b04af02554024e15a2009380468024e05d6009383728169a007f0433001fc096c007f0b8f001fc018c007f050f001fc094c007f0269001fc00fc0127066d0046c0c641601007b85c7801ee05a2007b816f801ee02d208d0803cc096c00f30b8f003cc163c00f304b5003cc12c400f304ad003cc12a400f304a5003cc0f3c00f3025d003cc00fc00f30a69003cc127400f30b21003cc19b400f30675003cc094c00f3010b003cc29cc00c704330031c187400c7063b0302400fe171e003f8568800fe0b4e003f8464800fe0dca02ea801cc1304007304bf001cc2d1c0073044b001cc1a940073002d001cc10cc007307a5001cc00fc007305ad001cc00e400c7025d0287400fe171e003f8194800fe15d2003f83ff8169a00730ad1001cc00e4007f0067001fc2b8c05d50039800981912005b058f0016c12d4005b04b10016c12b4005b04a90016c1294005b02cf0016c0b4c005b02d10016c25ec005b0ae70016c136414d1001b800b8006e002a001b85e38006e013e001b82608006e07b6001b80008006e13be001b825f8006e171e001b85a38006e0b1e001b825a8006e0962001b82568006e0952001b82528006e08aa001b81318006e0756001b803c8006e007e001b801c8006e144a001b84e48006e1206001b85308006e04a2001b80d38006e15b2001b81678006e05a6001b84bd8006e0dd2001b826c8006e14d205a68008c099c002300170008c005400230bc70008c026c002305c50008c0004002309df0008c1304002304bf0008c12f400230ad10008c176c0023046b0008c118c002306550008c0a0c002302590008c006c002300110016c068c005b00290016c15b4005b00730016c00b400c705b50031c075402e1) (ReplayFast.packedGroup 3 0xb8f0014c2b44005303110014c0c140053010b0014c00141051000b85a38002e08aa000b80008002e002a000b856b8002e14c2000b81288002e001e000b81488002e1752000b80088002e002e000b85e38002e028e000b804f8002e0982000b81ed8002e13be000b825f8002e097a000b85c78002e08a6000b83608002e13a2000b82a28002e0622000b820a8002e0946000b80398002e094e000b81838002e0956000b802c8002e0ffa000b8005800a6095e00298292800a607a200298500800a60966002982ee800a6154208fa800dc12fc00370b8f000dc0184003706c1057640046001e0011814880046002e0011800a80046178e001180a380046014a001180518004601360011804b800460132))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb837d8002e0002000b84ef8002e097e000b825e8002e168e000b822b8002e08aa000b856b8002e14c2000b81288002e0036000b82d38002e0086000b8005800b60052002d8537800b602fe002d8555800b6030a002d8512800b6139e002d80ef800b60c52002d8137800b6150a002d8239800b6029a002d8577800b60112002d811c818ba0053) (ReplayFast.packedGroup 1 0x2e0022000b80078002e0522000b800b8002e04b6000b800a8002e178e000b80528002e013a000b804b8002e0982000b81ed8002e0b8a))))
def a21 : List (Nat × Nat) := [(5,0xf307802f017609d02d8104032004), (8,0x7982ec08201f), (19,0xe205e026c11807981e407c03801700a003e01b00c802800c004), (20,0x9404601e60f005b82a013c07901b8078032011), (28,0x30010007902b810407c03c01b8080032016), (49,0xc005b827813809904b0250120088), (70,0x2aa83cc150028), (73,0x2380f3054027007802800d0044014006)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1b80028006e0022001b80078006e0522001b800b8006e04b6001b800a8006e178e001b80528006e013a001b82608006e07b6001b825e8006e07aa001b82e28006e0df6001b80008006e13be001b85c78006e15a2001b81478006e0896001b82bb8006e0a8a001b80308006e0622001b81828006e0946001b80b48006e13fe001b80858006e1222001b82538006e0956001b82578006e0966001b829a8006e0056001b83a58006e177e001b83898006e061e001b82d38006e0f3e001b84e28006e0dae0a228005c0044001700010005c0054001709df0005c12fc00170b470005c163c001704b50005c12c4001704ad0005c12a4001704a50005c10c4001700230005c15dc001705450005c0c440017084f0005c2994001704a30005c1bac001704a70005c06b4001704ab0005c1b0c001704af0005c08d4001704b30005c00ac0a690005800880016002a000585e380016013e0005804c800160002000584ef80016097e000585c780016168e00058568800160b1e0005825a80016096200058256800160952000582528001608aa000580028002e0862000b80118002e0aee000b80778002e0a8a000b84278002e14ca000b83758002e00e6000b856b8002e09ce000b845b816fa000b03930002c0044000b000f0002c005c000b00150002c2f1c000b009d0002c12f4000b03d50002c12fc000b0b8f0002c0014001704330005c008c001700610005c0c44001703050005c042c0017079f0005c0efc0cdd000582c780016096a0005825880016095a0005825480016094a000581ca8001612f6000581c980016171e0005816f8001609b20005816880016021600058534800160f3e000581df819ba000700110001c003c000700170001c005400070bc70001c0274000700970001c0264000704c10001c0f6c000704bd0001c0f54000700010001c277c000704bf0001c2e3c00070b470001c2b44000704550001c114c0007000b0001c0014000703910001c0e4c000707cf0001c274c00070003000dc0ebc0037025f000dc1924003709d1000dc038c00370029000dc0ccc00370a6f000dc2aac00370637000dc098c0125000b800a8002e178e000b804c8002e0982000b85688002e087a000b84e48002e0f0200648002c0984000b00110002c003c000b00170002c0054000b0bc70002c0274000b00970002c0264000b00010002c277c000b04c10002c12fc000b04bd0002c114c000b04470002c002c000b0005000dc006c005b04310016c2744005b00230016c16ec005b00610016c09440b4d001b80088006e001e001b81488006e002e001b800a8006e178e001b804e8006e012e001b82e28006e0df6001b825f8006e097a001b80008006e171e001b85a38006e08aa001b85768006e0052001b80238132a000b0b8f0002c2d1c000b0ad10002c163c000b04b50002c12c4000b04ad0002c12a4000b02550002c221c000b0a610002c0b9c000b09810002c0be4000b06c10002c1394000b010b0002c00141051) (ReplayFast.packedGroup 4 0x23000dc07240c21001380008004e03760013800a8004e16220013837d8004e13be0013859f8004e16c60b4c8004c2b44001300170004c0054001304c10004c0f6c00130bc70004c02640013003d0004c1b94001300050004c000c001300110004c000400130b470004c11540013001b0004c178c001302810004c2474001300130004c0024005303070014c2ba40053004702654006e0022001b800a8006e178e001b82608006e0002001b85c78006e168e001b85688006e08aa001b81a48006e062a001b81648006e0dee001b80238132a000b000f0002c0054000b0bc70002c0554000b00990002c1304000b0ad10002c10f4000b09c90002c0194000b016304514000e001e000381488000e002a000385e38000e02aa0003804c8000e0982000385688000e00060005821e800160882000584e48001600ca000585638228a000700030002c0f94000b000f0002c0054000b0bc70002c0294000b04c10002c0f6c000b05c50002c1bec000b04bf0002c12f4000b00010002c2e3c000b0b470002c163c000b04b50002c12c4000b04ad0002c12a4000b04a50002c1154000b044f0002c1134000b044b0002c00140037000b000dc006c005300470014c008c005304330014c2614005302cf0014c0b7c005302d10014c128c0053097b0014c05a4005309ff0014c2444005304a70014c1364005304ab0014c29a4005304af0014c132c005304b30014c1c4c005308e3029a4006e0006001b80058006e07ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1380018004e0022001380078004e002a001385e38004e02aa001382608004e07b6001380008004e08aa001380d48004e144a001380dd8004e0026002b8014800ae0812002b84a8800ae029a002b833f800ae0512002b805c800ae0ec6002b82fb800ae084e002b8011800ae0aea030c8009c000c002700010009c06ec002704550009c005400270a250009c06a4002700050009c178c0027022d0009c004c0057019302fb400a6062a002980c280bf200370005000dc000c00370011000dc005400370bc7000dc055400370099000dc0004003709df000dc1304003704bf000dc12f400370b47000dc2b4400370265000dc228c00370009000dc06a4003701bb000dc004c00370315000dc29bc0037) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d8239800b604de002d80ef800b60056002d8537800b60046002d80c2800b60392002d857c800b6046205b48015c15dc005703170015c2c6c061d0013800d8004e000a) (ReplayFast.packedGroup 0 0xb60cfe002d843c800b607e2))))))
def a22 : List (Nat × Nat) := [(1,0xf307802ec0b6041), (2,0xf305e82ec0b6041), (4,0x3cc1760ac03e016c08201d), (5,0x3cc1e00bc05d82a4082018), (9,0x1e60bb05682000b6041), (13,0x1e60bb040016c08201d), (20,0x3f01e60bb04d81f003c01c), (21,0x3cc17c0af04f01f80c001e), (22,0x38817c09d03f01f40f307882f81780bb05b82c815e08404001f80fa07a03a016c07c03c01d80dc03c01c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1554 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1554 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1554 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1554 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1554 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1554 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1554 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1554 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1554 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1554 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1554 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1554 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1554 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1554 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1554 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1554 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1554 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1554 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1554 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1554 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1554 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1554 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1554 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1554 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1554 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1554 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1554 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1554 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1554 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1554 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1554 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1554 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1554 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1554 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1554 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1554 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1554 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1554 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1554 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1554 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1554 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1554 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1554 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1554 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1554 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1554 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1554 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1554 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1554 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1554 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1554 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1554 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1554 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1554 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1554 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1554 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1554 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1554 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1554 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1554 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1554 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1554 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1554 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1554 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1554 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1554 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1554 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1554 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1554 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1554 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1554 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1554 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1554 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1554 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1554 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1554 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1554 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1554 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1554 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1554 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1554 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1554 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1554 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1554 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1554 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1554 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1554 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1554 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1554 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1554 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1554 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1554 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1554 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1554 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1554 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1554 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1554 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1554 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1554 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1554 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1554 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1554 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1554 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1554 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1554 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1554 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1554 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1554 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1554 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1554 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1554 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1554 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1554 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1554 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1554 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1554 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1554 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1554 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1554 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1554 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1554 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1554 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1554 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1554 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1554 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1554 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1554 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1554 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1554 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1554 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1554 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1554 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1554 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1554 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1554 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1554 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1554 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1554 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1554 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1554 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1554 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 15, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1554 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9039) : outRef i%2≠0 → outRef i/2<1554 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
  · by_cases he0_35 : i<2240
    · by_cases he0_17 : i<1088
      · by_cases he0_8 : i<512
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
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
        · by_cases he8_12 : i<768
          · by_cases he8_10 : i<640
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
          · by_cases he12_14 : i<896
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · by_cases he15_16 : i<1024
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
      · by_cases he17_26 : i<1664
        · by_cases he17_21 : i<1344
          · by_cases he17_19 : i<1216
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
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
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
        · by_cases he26_30 : i<1920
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
    · by_cases he35_53 : i<3392
      · by_cases he35_44 : i<2816
        · by_cases he35_39 : i<2496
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
        · by_cases he44_48 : i<3072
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
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
      · by_cases he53_62 : i<3968
        · by_cases he53_57 : i<3648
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
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
          · by_cases he57_59 : i<3776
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
        · by_cases he62_66 : i<4224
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
              · by_cases he69_70 : i<4480
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
  · by_cases he71_106 : i<6784
    · by_cases he71_88 : i<5632
      · by_cases he71_79 : i<5056
        · by_cases he71_75 : i<4800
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
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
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
        · by_cases he79_83 : i<5312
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
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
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
      · by_cases he88_97 : i<6208
        · by_cases he88_92 : i<5888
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
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
    · by_cases he106_124 : i<7936
      · by_cases he106_115 : i<7360
        · by_cases he106_110 : i<7040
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
        · by_cases he115_119 : i<7616
          · by_cases he115_117 : i<7488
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
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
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
      · by_cases he124_133 : i<8512
        · by_cases he124_128 : i<8192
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
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · by_cases he131_132 : i<8448
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
        · by_cases he133_137 : i<8768
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9039 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9039 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9039 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9039 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9039 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9039 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9039 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9039 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9039 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9039 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9039 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9039 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9039 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9039 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9039 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9039 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9039 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9039 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9039 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9039 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9039 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9039 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9039 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9039 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 18, newAt (1536+i.val)<9039 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1554) : newAt i<9039 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
